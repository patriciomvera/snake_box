import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s23821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996725959720976) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 1080987063388209176) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947140) (lf 8117414143935113560072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990771) (lf 8117504239017405317170) (lf 1990771) (lf 1990771))) (node (node (lf 92368641532038) (lf 1008906383028650038) (lf 92368641532038) (lf 92368641532038)) (node (lf 11215908654132681310224) (lf 927837185985052718) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5704933397) (lf 7453367388276404027404) (lf 5704933397) (lf 5704933397)) (node (lf 1056879) (lf 8707773038774536716358) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 864770297587499024) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 981886979388571706) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890978005) (lf 909808495569223700) (lf 123709890978005) (lf 123709890978005)) (lf 3195173)) (node (node (lf 12684796045) (lf 8855401004873196158992) (lf 12684796045) (lf 12684796045)) (node (lf 125358554259650) (lf 5460866824533992112136) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798631) (lf 882808885621522480) (lf 7986798631) (lf 7986798631)) (lf 3408225))) (node (node (node (lf 1335435) (lf 138549404860440) (lf 1335435) (lf 1335435)) (node (lf 11342758024) (lf 1134999473396023336) (lf 11342758024) (lf 11342758024)) (node (lf 1712209) (lf 936823496263729160) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 7674728341350577111096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42332338626571) (lf 963875884313002048) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412501) (lf 9298239972726016966702) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960574963860) (lf 990868890815528972) (lf 120960574963860) (lf 120960574963860)) (node (lf 1958079) (lf 1062960569982451786) (lf 1958079) (lf 1958079))) (node (node (lf 46732801155093) (lf 8855193839290336739344) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 8855365002464456196160) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 846767993437683750) (lf 1827035) (lf 1827035)) (lf 3178801)) (node (node (lf 1319067) (lf 95662612267032) (lf 1319067) (lf 1319067)) (node (lf 5436399685) (lf 7231790284410349322248) (lf 5436399685) (lf 5436399685)) (node (lf 15906726091) (lf 945864778902454320) (lf 15906726091) (lf 15906726091)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 864786796906020910) (lf 10000375941) (lf 10000375941)) (node (lf 15906201741) (lf 1080956277062467624) (lf 15906201741) (lf 15906201741)) (node (lf 62127843418129) (lf 7674512144379207122956) (lf 62127843418129) (lf 62127843418129)) (node (lf 2097336) (lf 909830485801779260) (lf 2097336) (lf 2097336))) (node (node (lf 5301985295) (lf 123158389325900) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 123151745384500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794711) (lf 1062930883168043028) (lf 794711) (lf 794711)) (node (lf 17248952545) (lf 1062964968565866578) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642887) (lf 954842291477315600) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 963886874261880908) (lf 516151) (lf 516151)) (node (lf 13060808272824844976194) (lf 882796793409601574) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3375425)) (node (node (lf 1581217) (lf 100060658843672) (lf 1581217) (lf 1581217)) (node (lf 663561) (lf 765686706665242632) (lf 663561) (lf 663561)) (node (lf 16980517101) (lf 990907372917112880) (lf 16980517101) (lf 16980517101)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 107215269134388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 95662612316206) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 1062926485121531916) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329366109) (lf 909834883848290372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907429036952849072140) (lf 1008923977362178134) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35737953558569) (lf 864791189114060854) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 8117414150532183326740) (lf 138003542139083) (lf 138003542139083)) (lf 3293453)) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 9298239990318203011150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 7674692304856976687146) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 56628003266567) (lf 117653516156952) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132458688581) (lf 6936777487219280986120) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 7305793456577180106802) (lf 1974385) (lf 1974385)) (lf 89619861766160)))) (node (node (node (node (lf 155659) (lf 13086654488) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 783718699239850024) (lf 3825606697) (lf 3825606697)) (node (lf 100948774286038799349235726) (lf 7305793433487435923464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7718199347) (lf 945853785262669874) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 878307492936286266) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1080959575597350958) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820741) (lf 8707745985290935238668) (lf 6241820741) (lf 6241820741)) (node (lf 2105595) (lf 945864780378947654) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 981863889643962384) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 8855419042361449857082) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 936830093333495828) (lf 14832853205) (lf 14832853205)) (lf 3326245)) (node (node (lf 846764701211852940) (lf 9298167898639304491024) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026937276495052932) (lf 7231754255613330292744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 103361072824368) (lf 16577781959) (lf 16577781959)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 819747502097350696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 8855274917277769089064) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523155985) (lf 945830696323792904) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986667575) (lf 1062950674914705464) (lf 7986667575) (lf 7986667575))) (node (node (lf 1207006482650996746) (lf 1008911880586788928) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 64325255864341) (lf 1080963973643681844) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151175) (lf 76973599424524) (lf 5839151175) (lf 5839151175)) (node (lf 8658067553) (lf 945870277937086544) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981059645083369476) (lf 6862972500923845558288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311925) (lf 8855392024062220468288) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 91267250126886) (lf 6510321745) (lf 6510321745)) (lf 3424565)) (node (node (lf 1269911) (lf 1080959575597105176) (lf 1269911) (lf 1269911)) (node (lf 663623) (lf 666607518621007880) (lf 663623) (lf 663623)) (node (lf 16846250187) (lf 108859436351536) (lf 16846250187) (lf 16846250187)) (lf 3408241))) (node (node (node (lf 1105927) (lf 954858789453594670) (lf 1105927) (lf 1105927)) (node (lf 15839084684) (lf 7896161319033439420456) (lf 15839084684) (lf 15839084684)) (node (lf 62128917192721) (lf 666609718449569804) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255135803) (lf 936852084371357756) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 954876383787122766) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 1080977167783411764) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 7305712375291212873748) (lf 6510256153) (lf 6510256153)) (node (lf 3195139) (lf 129750157590632) (lf 3195139) (lf 3195139))) (node (node (lf 1677893641) (lf 1080943082922737680) (lf 1677893641) (lf 1677893641)) (node (lf 1564855) (lf 1135023662652096588) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 936839988938145830) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 15101075617) (lf 102259682131992) (lf 15101075617) (lf 15101075617)) (node (lf 50033081294923) (lf 765686711228645384) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 1062970465587003440) (lf 7584211023) (lf 7584211023)) (lf 3506557))) (node (node (node (lf 1140924421) (lf 117660831105076) (lf 1140924421) (lf 1140924421)) (node (lf 1071961176664227982) (lf 1135002771930906670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 7674647252368028483596) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672658419772) (lf 936856481612562500) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114908697059469) (lf 1135024766928781398) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542169) (lf 954863182198439990) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 7305793440084505690132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490065)) (node (node (lf 10403094669) (lf 954842291477512208) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 891806191687614506) (lf 7852630117) (lf 7852630117)) (lf 3490127)) (node (node (lf 96218610196615) (lf 138546787221528) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688525) (lf 7674647250169005228040) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454063665) (lf 882803391284674610) (lf 62129454063665) (lf 62129454063665)) (lf 878307490117713936)))) (node (node (node (node (lf 1204357) (lf 5100822552) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 819747494782468136) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300559) (lf 7674737322161552801800) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 990889782341763122) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 1008908582051905594) (lf 11476770955) (lf 11476770955)) (node (lf 837769598262853778) (lf 7896161322331974303790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 8117477196528920117260) (lf 5704818709) (lf 5704818709)) (node (lf 2105535) (lf 1062958371496099910) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 6420223621556246741008) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 927847081589702720) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 990873288862040084) (lf 16980386013) (lf 16980386013)) (lf 3424553)) (node (node (lf 990895282450497676) (lf 864783491727163416) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5302181895) (lf 8707493781512778776584) (lf 5302181895) (lf 5302181895)) (node (lf 7584161833) (lf 909834881834975280) (lf 7584161833) (lf 7584161833)) (lf 3260771))) (node (node (node (lf 73733) (lf 963877533915988008) (lf 73733) (lf 73733)) (node (lf 12550791339) (lf 8265006128515753967656) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 1062924286635638792) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023607) (lf 7748515319844572790844) (lf 2023607) (lf 2023607))) (node (node (lf 1155211) (lf 1135012670153392192) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337364) (lf 1080966172666970164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 801722100888240148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657838145) (lf 8707854109065387671632) (lf 8657838145) (lf 8657838145))) (node (node (lf 116558232961156) (lf 8264925050528321617936) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091067) (lf 8265123235300205346880) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 7674647266661679644710) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506487)) (node (node (lf 8191210140627507527822) (lf 105557411659800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012361) (lf 6567788562548890320904) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930667) (lf 111057654333488) (lf 68727060930667) (lf 68727060930667)) (lf 3539313))) (node (node (node (lf 10134560903) (lf 1008901984982138926) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 8265105207707556298792) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 801717702841729036) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980598971) (lf 103361878491196) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 1080977171206242382) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 1135023662652096564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 8707664924895688933396) (lf 51133398278219) (lf 51133398278219)) (lf 3318163)) (node (node (lf 3959644179) (lf 8855256889685120040976) (lf 3959644179) (lf 3959644179)) (node (lf 96716463925156082222497824) (lf 1080987063388209228) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 91267250585638) (lf 1892547) (lf 1892547)) (lf 3260741)) (node (node (lf 160532187643908) (lf 954868679756480536) (lf 160532187643908) (lf 160532187643908)) (node (lf 129207314800843) (lf 882780298319101960) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 129750157590576) (lf 16175194347) (lf 16175194347)) (lf 3473791))) (node (node (node (lf 2751668233) (lf 131952334995508) (lf 2751668233) (lf 2751668233)) (node (lf 62125695688745) (lf 7084387489496965791790) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605092909203) (lf 801717707270930444) (lf 133605092909203) (lf 133605092909203)) (node (lf 141304224653501) (lf 945863680867319876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 114909770817677) (lf 1135030262339436640) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115288719529) (lf 1135007169977614390) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817037) (lf 8117450179329202356244) (lf 53332555817037) (lf 53332555817037)) (lf 3326229)) (node (node (lf 14832328845) (lf 1134986279256686608) (lf 14832328845) (lf 14832328845)) (node (lf 680003) (lf 9298240000213807661152) (lf 680003) (lf 680003)) (node (lf 958565) (lf 909824986230177840) (lf 958565) (lf 958565)) (lf 3342675)) (node (node (lf 6715398561535624495238) (lf 1008922871206674456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 8707664918298619166728) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991730552880) (lf 8707755013380910923826) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 954870333050617872)))) (node (node (node (node (lf 1204359) (lf 117660831105048) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 954855485616848936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8191291231262545068174) (lf 891787500795248648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 7674692312553558081592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476885643) (lf 107215269232704) (lf 11476885643) (lf 11476885643)) (node (lf 3825639475) (lf 9298113871936450363438) (lf 3825639475) (lf 3825639475)) (node (lf 121510330785989) (lf 936825695286984716) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023663) (lf 936859780952752202) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 756683907336044560) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1008911876090331200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 1062930883705405460) (lf 778331) (lf 778331)) (lf 3326251)) (node (node (lf 221207) (lf 1008898681950502936) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 666607514862911496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 107759119401008) (lf 7315742763) (lf 7315742763)) (lf 3211625))) (node (node (node (lf 565253) (lf 1134999476013858856) (lf 565253) (lf 565253)) (node (lf 102816082649227) (lf 954855485617045544) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965261) (lf 6936642381429482881036) (lf 7583965261) (lf 7583965261)) (node (lf 2097398) (lf 7453376421863937851452) (lf 2097398) (lf 2097398))) (node (node (lf 1171471) (lf 116561319460940) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 1080969471201902644) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 891794094777827348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050817) (lf 1062963869054238800) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838921751) (lf 837748699420852240) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 9298239982621621616704) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 7305757421183091310630) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 4362346513) (lf 123151745187864) (lf 4362346513) (lf 4362346513)) (node (lf 860229) (lf 7674593206973476683784) (lf 860229) (lf 860229)) (node (lf 13429788191944845590604) (lf 990906273405468720) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342709))) (node (node (node (lf 13355835527) (lf 1135002774548742190) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 8855446054063609479208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080987069898670224) (lf 936825693676109836) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846119099) (lf 891820486144081988) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175837705) (lf 1008922877850550356) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 1080987063388209204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 7305757411287486660628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761)) (node (node (lf 1269899) (lf 9297996761853464100880) (lf 1269899) (lf 1269899)) (node (lf 96718788228421268019740704) (lf 8855392031758801862734) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 6936777505910978658346) (lf 1925283) (lf 1925283)) (lf 3244363)) (node (node (lf 160535408967684) (lf 1080969471201902616) (lf 160535408967684) (lf 160535408967684)) (node (lf 1053962173196812426) (lf 990866690986606600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 7453331380370105925682) (lf 16040943791) (lf 16040943791)) (lf 89619861536784))) (node (node (node (lf 756683911430455428) (lf 927841589735833654) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416572945) (lf 7822284274044454305838) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 7748479264659274694668) (lf 1744981) (lf 1744981)) (node (lf 1153060609606779068) (lf 990899677946413124) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 936836693155233932) (lf 783705503086870544) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105565532897448) (lf 8265006138411358617658) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555767885) (lf 7674737328758622568468) (lf 53332555767885) (lf 53332555767885)) (lf 3473695)) (node (node (lf 14832378005) (lf 8043735258429244735504) (lf 14832378005) (lf 14832378005)) (node (lf 1728707) (lf 105015306780722) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 97864319909936) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 8486322024707295297670) (lf 1080981565829988376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 7231970428395444469768) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507124990160) (lf 8117477217419641045042) (lf 132507124990160) (lf 132507124990160)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 90117) (lf 92369915805720) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 1135039055815114776) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 846751503716155400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679251) (lf 936846586007912498) (lf 7852679251) (lf 7852679251))) (node (node (lf 92368641532036) (lf 1008913531129298998) (lf 92368641532036) (lf 92368641532036)) (node (lf 11216124835161333678120) (lf 954858784151928878) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327672045651) (lf 7674728317161321299980) (lf 64327672045651) (lf 64327672045651)) (node (lf 1007735) (lf 8117504250012521594950) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 79169937670160) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 1008908577555447866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 8707773011286746021908) (lf 139103322218715) (lf 139103322218715)) (lf 3227941)) (node (node (lf 14832279693) (lf 8265123208911926280208) (lf 14832279693) (lf 14832279693)) (node (lf 116561454579844) (lf 630578717843881992) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 909830483788398640) (lf 6912794663) (lf 6912794663)) (lf 3440993))) (node (node (node (lf 1597579) (lf 138551552344088) (lf 1597579) (lf 1597579)) (node (lf 101166412513416) (lf 7084369471799921393704) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436465229) (lf 8707800026287440527368) (lf 5436465229) (lf 5436465229)) (node (lf 112434676543674628493180980) (lf 882806689014251576) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 42332338626565) (lf 963877535526600768) (lf 42332338626565) (lf 42332338626565)) (node (lf 4094107701) (lf 100060658843700) (lf 4094107701) (lf 4094107701)) (node (lf 117112082825364) (lf 8707854071681992327180) (lf 117112082825364) (lf 117112082825364)) (node (lf 9445859000902036996286) (lf 111058459885642) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 46732801122309) (lf 9297915697060171284496) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738222026805) (lf 9298086860234290741312) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 882796790993518630) (lf 1827031) (lf 1827031)) (lf 3211569)) (node (node (lf 1319063) (lf 954858784151683096) (lf 1319063) (lf 1319063)) (node (lf 581701) (lf 7305577260705321746440) (lf 581701) (lf 581701)) (node (lf 15906726059) (lf 990900775847247920) (lf 15906726059) (lf 15906726059)) (lf 3342701))) (node (node (node (lf 13221601413) (lf 878307492130979886) (lf 13221601413) (lf 13221601413)) (node (lf 15906349197) (lf 1134999473396219944) (lf 15906349197) (lf 15906349197)) (node (lf 7584096337) (lf 7748299120674179547148) (lf 7584096337) (lf 7584096337)) (node (lf 2056315) (lf 909830486607085628) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 131952334995532) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 131948912148532) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272537) (lf 81371645476884) (lf 6510272537) (lf 6510272537)) (node (lf 17248952513) (lf 1062970465587101788) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429905047) (lf 963849490866274320) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 981901273039798348) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 891803992664358950) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 1843361) (lf 1080963973643681816) (lf 1843361) (lf 1843361)) (node (lf 7047094281) (lf 7231889363602151653384) (lf 7047094281) (lf 7047094281)) (node (lf 16980484325) (lf 115455700910128) (lf 16980484325) (lf 16980484325)) (lf 3375485))) (node (node (node (lf 1122313) (lf 10939367476) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 954858784151732270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 76973598965772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329366077) (lf 8707773037675025088580) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 82209907429036952849072136) (lf 1080981569252753494) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953558553) (lf 8265006136212335362102) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 846758100785922068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221)) (node (node (lf 12550627467) (lf 8855301925681393827856) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 8265105231896812109908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 7305793452179133595690) (lf 7315726437) (lf 7315726437)) (lf 3359055)) (node (node (lf 10847144907794660253702) (lf 119852807847960) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928551710789) (lf 7231925392399170682888) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695761) (lf 7453367409167124955186) (lf 62129722695761) (lf 62129722695761)) (lf 819744752043212816)))) (node (node (node (node (lf 9518817189505810874372) (lf 105564055535640) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3288670217) (lf 7822203205952626606120) (lf 3288670217) (lf 3288670217)) (node (lf 100949364644900102929465358) (lf 7674728314962298044424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 945853786067976242) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885902347) (lf 102265520750650) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357227327506) (lf 1135002771931103278) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 7852499029) (lf 882782500563746828) (lf 7852499029) (lf 7852499029)) (node (lf 2105591) (lf 990900776652734534) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 1008885487810838544) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 8855446063959214129210) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 936830094138802196) (lf 16980353243) (lf 16980353243)) (lf 3162407)) (node (node (lf 990879889287708812) (lf 9298239956233342550032) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1630279) (lf 7305541231908302716936) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1062952873400696880) (lf 16577781927) (lf 16577781927)) (lf 3539297))) (node (node (node (lf 1089541) (lf 837761900606865448) (lf 1089541) (lf 1089541)) (node (lf 1342104577880973322) (lf 864783492532666408) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6510223439) (lf 990866691792273416) (lf 6510223439) (lf 6510223439)) (node (lf 2023667) (lf 7305793462074738245692) (lf 2023667) (lf 2023667))) (node (node (lf 1207006482449645572) (lf 1008913531800387648) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4094074901) (lf 1135007169977434164) (lf 4094074901) (lf 4094074901)) (node (lf 7986667591) (lf 1062926485658894348) (lf 7986667591) (lf 7986667591)) (node (lf 8658067521) (lf 8707809073069113884752) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981059645284720644) (lf 7084333429808762830864) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953559227) (lf 9298113881832055013440) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 6936777503711955402790) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359031)) (node (node (lf 1269903) (lf 1135002771930857496) (lf 1269903) (lf 1269903)) (node (lf 7047094343) (lf 8707529810309797806088) (lf 7047094343) (lf 7047094343)) (node (lf 16846250155) (lf 936859778536783920) (lf 16846250155) (lf 16846250155)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 954870335063883822) (lf 2617319431) (lf 2617319431)) (node (lf 129754989936780) (lf 8265096200508301541416) (lf 129754989936780) (lf 129754989936780)) (node (lf 132506252353743) (lf 6567788564747913576460) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980599027) (lf 990895279094595644) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 963883583041880142) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 963886874261880884) (lf 135802102669479) (lf 135802102669479)) (node (lf 696345) (lf 7453286327881157722132) (lf 696345) (lf 696345)) (lf 3219847)) (node (node (lf 3825410069) (lf 1134986279256490000) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 1008923970718318668) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 8707800042780114944038) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 1368227) (lf 1080966172666970136) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 801715503818473480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 120954064437296) (lf 7584210991) (lf 7584210991)) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 119857706909748) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 7084369475098456277038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 8117369110137863028748) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 8707800059272789360708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114908697059465) (lf 1080983768276009050) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638497305) (lf 981884780365316150) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 7453367392674450538516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833)) (node (node (lf 12684845205) (lf 963849490866470928) (lf 12684845205) (lf 12684845205)) (node (lf 565315) (lf 9298239993616737894484) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1062942978333311018) (lf 7315693637) (lf 7315693637)) (lf 3539279)) (node (node (lf 127005338443943) (lf 1008919572671741976) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 7748434226463977652232) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991999184976) (lf 7748524321546269409330) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 89619861962768)))) (node (node (node (node (lf 1335429) (lf 13086851096) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 837761893560385576) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967751) (lf 7748524298456525225992) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 1062947375842918450) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 1080966176089964602) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376620322978) (lf 8043735274921919152174) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433429) (lf 909804097522712588) (lf 7852433429) (lf 7852433429)) (node (lf 2056439) (lf 8117504252211544850506) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 756683905725431824) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 954868679756578880) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 990873289667346452) (lf 16980353237) (lf 16980353237)) (lf 3162411)) (node (node (lf 990895282853150860) (lf 92364077334552) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 56630687883271) (lf 630578722407284744) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960349040680) (lf 936856480001851440) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 1008898686447255592) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 8855301938875533361192) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 6124985642184786214924) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880279) (lf 8117450201319434911804) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940485) (lf 1135014321366990912) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 105558217064500) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 828743699055116308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105597) (lf 990906275016179792) (lf 2105597) (lf 2105597))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 9298140903429819285568) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005126304) (lf 8707664934791293583398) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522871)) (node (node (lf 2214797329) (lf 5100699672) (lf 2214797329) (lf 2214797329)) (node (lf 663621) (lf 6936723444023752441864) (lf 663621) (lf 663621)) (node (lf 68727060930661) (lf 1062960569982206000) (lf 68727060930661) (lf 68727060930661)) (lf 3178869))) (node (node (node (lf 11208302727) (lf 1008913530592428078) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 9298122875837170237480) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430990) (lf 882782497342357516) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315739) (lf 1062952873937961020) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 1135020366734786638) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 1080981565829988404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978123) (lf 801722105317441556) (lf 67626206978123) (lf 67626206978123)) (lf 3350935)) (node (node (lf 6107127827) (lf 7084387473004291375120) (lf 6107127827) (lf 6107127827)) (node (lf 96718788228421268288241712) (lf 1135030259721961548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 1062940779310055462) (lf 1892515) (lf 1892515)) (lf 3293509)) (node (node (lf 160535408967720) (lf 963875879145439256) (lf 160535408967720) (lf 160535408967720)) (node (lf 1053962173398212802) (lf 891787497708060680) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 6936804531906789441586) (lf 16175194343) (lf 16175194343)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 138549404860468) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416622097) (lf 8855274920576303972398) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 828739304229896204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127525053) (lf 945863681672626244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 114909770817673) (lf 1135030264486920288) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 882786897804951572) (lf 68725987057755) (lf 68725987057755)) (lf 3424537)) (node (node (lf 14832607387) (lf 7822347307946563190800) (lf 14832607387) (lf 14832607387)) (node (lf 1614019) (lf 105012756545548) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 936846584397054000) (lf 827461) (lf 827461)) (lf 3359067)) (node (node (lf 8486322024707362447522) (lf 1080980466318344216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625501773) (lf 801715508247674888) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225898279994892218925104) (lf 891810590539431986) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 963859940119330832)))) (node (node (node (node (lf 1335431) (lf 123156241842200) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 963862685005807656) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297806) (lf 909801898499457032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798484) (lf 846777891995222072) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624500363) (lf 927847087293972544) (lf 13624500363) (lf 13624500363)) (node (lf 4094074931) (lf 8265123225404600696878) (lf 4094074931) (lf 4094074931)) (node (lf 117112149942421) (lf 8707800028486463782924) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023647) (lf 945866979402203210) (lf 2023647) (lf 2023647))) (node (node (lf 29138736029715) (lf 7822176171160722800656) (lf 29138736029715) (lf 29138736029715)) (node (lf 9224227824150620029082) (lf 1080969471202000960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 765703199339659302) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 221199) (lf 1080956277062172696) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 6567707497755597504520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 1062957271447273520) (lf 7181262891) (lf 7181262891)) (lf 3260777))) (node (node (node (lf 9463472261) (lf 95668450787374) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 963862685006004264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436448785) (lf 7231790286609372577804) (lf 5436448785) (lf 5436448785)) (node (lf 17181884600) (lf 891816087292264508) (lf 17181884600) (lf 17181884600))) (node (node (lf 1140973575) (lf 117658683621452) (lf 1140973575) (lf 1140973575)) (node (lf 65424633159703) (lf 1135012667535654964) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 909808493555744788) (lf 6510272597) (lf 6510272597)) (node (lf 2105585) (lf 990907373722501202) (lf 2105585) (lf 2105585))) (node (node (lf 12282159251) (lf 864770297587728400) (lf 12282159251) (lf 12282159251)) (node (lf 2072765) (lf 954876376337989708) (lf 2072765) (lf 2072765)) (node (lf 876647) (lf 7674692302657953431590) (lf 876647) (lf 876647)) (lf 3440955)) (node (node (lf 6509830161) (lf 131948911951896) (lf 6509830161) (lf 6509830161)) (node (lf 565257) (lf 8117315064743311228936) (lf 565257) (lf 565257)) (node (lf 16175177963) (lf 114356189265968) (lf 16175177963) (lf 16175177963)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 100066497314868) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 9298167911833444024360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670224) (lf 945832893065068556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9298289549712696230074) (lf 7674755369545411149892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82208726765350394861289480) (lf 1080980471888609364) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 1135030259721961524) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 7453331363877431509012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211529)) (node (node (lf 1532059) (lf 864770298393133072) (lf 1532059) (lf 1532059)) (node (lf 106115557171361) (lf 8265123242996786741326) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 7231925411090868355114) (lf 1990851) (lf 1990851)) (lf 3293515)) (node (node (lf 1368103) (lf 1135012667535654936) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 74773770403848) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7674692309255023198258) (lf 16040911023) (lf 16040911023)) (lf 756694357259911184))) (node (node (node (lf 79174032212100) (lf 954870335600754742) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446953) (lf 8265006131814288850990) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820755) (lf 8117414146134136815628) (lf 6241820755) (lf 6241820755)) (node (lf 9445872513899808129212) (lf 1062957271447568452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 936836693155233928) (lf 79168327057424) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 891794097059708948) (lf 68725987057749) (lf 68725987057749)) (lf 3490079)) (node (node (lf 12684894349) (lf 8265096187314162008080) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 111063493050442) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 936849882931986480) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 1384489) (lf 1008926169741606936) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 7305757404690416893960) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731837136) (lf 909824988243640370) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 155653) (lf 95668450738200) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 783718697629237288) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 8707709954294892953608) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 8707800049377184710706) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 1080963977066709046) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 963865983540887598) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 8117450174931155845132) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007727) (lf 936857581124190278) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 954842291477086224) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 1080966172667117626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 909808496374530068) (lf 15101305051) (lf 15101305051)) (lf 3260709)) (node (node (lf 14832607381) (lf 9298140877041540218896) (lf 14832607381) (lf 14832607381)) (node (lf 125357547602052) (lf 6567671468958578475016) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 936852081955274800) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 1335443) (lf 783718705078321192) (lf 1335443) (lf 1335443)) (node (lf 12349415560) (lf 819747496258879528) (lf 12349415560) (lf 12349415560)) (node (lf 53331750412365) (lf 936823497069035528) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936101521842143284) (lf 891813888269008952) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1206973497100812292) (lf 981890282822516800) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825639445) (lf 954863182198259764) (lf 3825639445) (lf 3825639445)) (node (lf 120960574849172) (lf 990868891620835340) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105473) (lf 1062960570519355466) (lf 2105473) (lf 2105473))) (node (node (lf 10182981059645284720658) (lf 783705503489703952) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 68723839311931) (lf 7896161332227578953792) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 936839987327270950) (lf 1827023) (lf 1827023)) (lf 3244337)) (node (node (lf 1319055) (lf 981880382318559256) (lf 1319055) (lf 1319055)) (node (lf 7047012421) (lf 7453151213295266594824) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 108858631045168) (lf 16040943819) (lf 16040943819)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 95668450983982) (lf 13221666949) (lf 13221666949)) (node (lf 12617859212) (lf 8265069178910537269288) (lf 12617859212) (lf 12617859212)) (node (lf 6510223377) (lf 666609717644263436) (lf 6510223377) (lf 6510223377)) (node (lf 8389615707) (lf 936852083566051388) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 138549404860492) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 138546787221556) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 6936777493816350752788) (lf 712729) (lf 712729)) (node (lf 17248821441) (lf 120954064535644) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870385950048390) (lf 981863889644191760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 1008922871206674508) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 909818391173873702) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 12953329809) (lf 1135007169977434136) (lf 12953329809) (lf 12953329809)) (node (lf 860169) (lf 7305676339897124077576) (lf 860169) (lf 860169)) (node (lf 1135039063399416036) (lf 115456506216496) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391869))) (node (node (node (lf 1140924423) (lf 116561319460916) (lf 1140924423) (lf 1140924423)) (node (lf 1071961176664260774) (lf 1008901980485484590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 6936777489418304241676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329235005) (lf 909834884653596740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 82209907429036952849055752) (lf 1080981571400237142) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772715033) (lf 8855301946572114755638) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 8707709960891962720276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375377)) (node (node (lf 14698111115) (lf 9298023783451228373008) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151776) (lf 8855401042256591503444) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 7674728333653995716650) (lf 7852597349) (lf 7852597349)) (lf 3408207)) (node (node (lf 10847144912192706764806) (lf 123151745384472) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 42336231399437) (lf 7305712368694143107080) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695729) (lf 7674728338052042227762) (lf 62129722695729) (lf 62129722695729)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 107215269134360) (lf 1106053) (lf 1106053)) (node (lf 7046832169) (lf 8264925063722461151272) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929432590) (lf 882780300735184904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 990889781536456754) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 927843788759089210) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 7822347324439237607470) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820693) (lf 891789699013197836) (lf 6241820693) (lf 6241820693)) (node (lf 2105583) (lf 8707854103567829532742) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 1080943082922508304) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 9298167921729048674362) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 945837292588253204) (lf 139103322218709) (lf 139103322218709)) (lf 3211559)) (node (node (lf 990895282853200020) (lf 783718697226534936) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5839118407) (lf 7453115184498247565320) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 103361878130736) (lf 15503777959) (lf 15503777959)) (lf 3162467))) (node (node (node (lf 872488965) (lf 864783498371137576) (lf 872488965) (lf 872488965)) (node (lf 1342130966160039946) (lf 7822284270745919422504) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7583965263) (lf 1062924286098735112) (lf 7583965263) (lf 7583965263)) (node (lf 2023655) (lf 7453367414664683094076) (lf 2023655) (lf 2023655))) (node (node (lf 1207006482650996740) (lf 1080969474624847936) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7852236853) (lf 102259682132020) (lf 7852236853) (lf 7852236853)) (node (lf 118211661586583) (lf 747678905225494548) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657969249) (lf 945870278742392912) (lf 8657969249) (lf 8657969249))) (node (node (lf 14295408787) (lf 783705505100316688) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 8265105220901695832128) (lf 12953559227) (lf 12953559227)) (node (lf 141302345474257) (lf 7231925408891845099558) (lf 141302345474257) (lf 141302345474257)) (lf 3408183)) (node (node (lf 1237135) (lf 100059182432280) (lf 1237135) (lf 1237135)) (node (lf 860231) (lf 666607519426314248) (lf 860231) (lf 860231)) (node (lf 15772246187) (lf 945866977925742640) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 963877534318641198) (lf 4765048839) (lf 4765048839)) (node (lf 15839232140) (lf 8855392010868080934952) (lf 15839232140) (lf 15839232140)) (node (lf 123709085573265) (lf 747674510937079820) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980599019) (lf 990895279899902012) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 981897979403911246) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 1008922871206674484) (lf 100617327796375) (lf 100617327796375)) (node (lf 794649) (lf 7674647256766074994708) (lf 794649) (lf 794649)) (lf 3227907)) (node (node (lf 84626873552489231146975240) (lf 7084369458605781860368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581121) (lf 1080981565829988428) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 936839989743452198) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 1400995) (lf 1135009369000722456) (lf 1400995) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 828737101985349640) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960527) (lf 129749620686896) (lf 7449960527) (lf 7449960527)) (lf 3359103))) (node (node (node (lf 1677860873) (lf 123156241842228) (lf 1677860873) (lf 1677860873)) (node (lf 35737416622121) (lf 819750794793762862) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092925651) (lf 801717706465624076) (lf 133605092925651) (lf 133605092925651)) (node (lf 114852675792889672121417788) (lf 936856482417868868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88520417976457) (lf 1080987066810892384) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953443865) (lf 1008906378532192310) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 7674728321559367811092) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 14832328853) (lf 1008885487811264528) (lf 14832328853) (lf 14832328853)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 893029) (lf 846774590507466800) (lf 893029) (lf 893029)) (lf 3162451)) (node (node (lf 100616656707719) (lf 1080977167783411736) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140421) (lf 8117369107938839773192) (lf 51132727140421) (lf 51132727140421)) (node (lf 111225344864161882050265136) (lf 8117459203021131530290) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 927831143100301328)))) (node (node (node (node (lf 1597573) (lf 116561319460888) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 864783491727261736) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 891787499989942280) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126035163082014898) (lf 97864320352306) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11476787339) (lf 1135009371618508858) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177395601554) (lf 8265096203806836424750) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 8707773006888699510796) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 936859780147445834) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 6862945479326081286160) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 963875879145537600) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520916) (lf 1062930883168501780) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3244331)) (node (node (lf 270363) (lf 954855485616750616) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 6124985639985762959368) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 945863679390810160) (lf 1925227) (lf 1925227)) (lf 3342691))) (node (node (node (lf 106501) (lf 1008913530189774888) (lf 106501) (lf 106501)) (node (lf 15772016811) (lf 9298023796645367906344) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434513) (lf 666609713886167052) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 882808888037507132) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 113260637044812) (lf 1187981) (lf 1187981)) (node (lf 30239992635415) (lf 954868679756480564) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 846758097833033748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050865) (lf 1062963868517335120) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691192343) (lf 9297942718657935556624) (lf 3691192343) (lf 3691192343)) (node (lf 1581245) (lf 8855446067257749012544) (lf 1581245) (lf 1581245)) (node (lf 1153045214564843680) (lf 801732000922091558) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211577)) (node (node (lf 4362346521) (lf 116553870114840) (lf 4362346521) (lf 4362346521)) (node (lf 7047094341) (lf 7231871349203642138632) (lf 7047094341) (lf 7047094341)) (node (lf 68727060930637) (lf 111058459639856) (lf 68727060930637) (lf 68727060930637)) (lf 3277173))) (node (node (node (lf 13355786375) (lf 1080959579020197934) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 8265123222106065813544) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329751184) (lf 891789696731316236) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315707) (lf 7674737355146901635140) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 963886881576763476) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 1008926169741606964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 7674674278363839266836) (lf 51133398212635) (lf 51133398212635)) (lf 3482023)) (node (node (lf 6107389979) (lf 837748700628860944) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 1135039055815114828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 846770192460939306) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 160535408869380) (lf 981890277923356696) (lf 160535408869380) (lf 160535408869380)) (node (lf 981897982089117834) (lf 909801896485978120) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 828760195756130354) (lf 16175194319) (lf 16175194319)) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 837769597188259894) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446959) (lf 864786791067549742) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206032956583854226) (lf 828739305035202572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153060609606910172) (lf 990899677141106756) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 720655664502898824) (lf 1135039058432458864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416639145) (lf 8855446061760190873654) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605909) (lf 8707745989688981749780) (lf 68725718605909) (lf 68725718605909)) (lf 3490073)) (node (node (lf 10805747853) (lf 8265069165716397735952) (lf 10805747853) (lf 10805747853)) (node (lf 1630403) (lf 105013293416468) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 97863514603568) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 8486285992611741450374) (lf 1135023662652096536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 828737105206640648) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303419347153) (lf 7674755359649806499890) (lf 141303419347153) (lf 141303419347153)) (lf 963877532305375248)))) (node (node (node (node (lf 1597575) (lf 123158389325848) (lf 1597575) (lf 1597575)) (node (lf 101166412513416) (lf 1008898681950601256) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125265038) (lf 909801899304763400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798452) (lf 846777892800528440) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7453250302387237781643) (lf 927848738507571264) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 8855446057362144362542) (lf 3557187605) (lf 3557187605)) (node (lf 121510330671253) (lf 936825696092291084) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023615) (lf 990902975675990090) (lf 2023615) (lf 2023615))) (node (node (lf 46732801122323) (lf 7895963147455695224848) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150619963546) (lf 1135012667535753280) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 801731996492890150) (lf 778319) (lf 778319)) (lf 3457327)) (node (node (lf 188431) (lf 1134999473395925016) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 6789068426640514777096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 107759924707376) (lf 16040960235) (lf 16040960235)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 819750800632234030) (lf 10000343173) (lf 10000343173)) (node (lf 12684976269) (lf 981877083783921704) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192781) (lf 7305577262904345001996) (lf 62128917192781) (lf 62128917192781)) (node (lf 2015416) (lf 7748542341442337062972) (lf 2015416) (lf 2015416))) (node (node (lf 3154255887) (lf 117660831105100) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 116553870311476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712789) (lf 936830091722620948) (lf 712789) (lf 712789)) (node (lf 2105569) (lf 990907374527807570) (lf 2105569) (lf 2105569))) (node (node (lf 14429642899) (lf 79169937899536) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 1008919572671742028) (lf 532543) (lf 532543)) (node (lf 942183) (lf 7305793449980110340134) (lf 942183) (lf 942183)) (lf 3506491)) (node (node (lf 6510092321) (lf 138546787024920) (lf 6510092321) (lf 6510092321)) (node (lf 7046995977) (lf 747672311913824264) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 1062963868517138480) (lf 16980484331) (lf 16980484331)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 102265520603188) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 9298239969427482083368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131956429430928) (lf 990868890009862156) (lf 131956429430928) (lf 131956429430928)) (node (lf 2072701) (lf 7748542345840383574084) (lf 2072701) (lf 2072701))) (node (node (lf 82209907356971112272592904) (lf 1135023667417153620) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737953558581) (lf 1135039055815114804) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 7674692292762348781588) (lf 121510733439179) (lf 121510733439179)) (lf 3178765)) (node (node (lf 1794203) (lf 7822284257551779889168) (lf 1794203) (lf 1794203)) (node (lf 141300197728441) (lf 8855446074954330406990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 7674647268860702900266) (lf 1990819) (lf 1990819)) (lf 3375437)) (node (node (lf 30239724216359) (lf 113254932774936) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 1062924286098276360) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040714415) (lf 8117414167024857743410) (lf 16040714415) (lf 16040714415)) (lf 783715955024183312))) (node (node (node (lf 756683911430455428) (lf 963870386754863158) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 8855301942174068244526) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933445) (lf 846753702739410956) (lf 5704933445) (lf 5704933445)) (node (lf 1139548160517701820) (lf 107759925002308) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 936836693155217544) (lf 819734300642705424) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33539064487979) (lf 9298023806540972556346) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 8707754996888236507156) (lf 68725987057741) (lf 68725987057741)) (lf 3522847)) (node (node (lf 14832377997) (lf 8855391997673941401616) (lf 14832377997) (lf 14832377997)) (node (lf 5704884293) (lf 115461539561554) (lf 5704884293) (lf 5704884293)) (node (lf 7047274535) (lf 101162049536048) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 3288670247) (lf 1080983764853276696) (lf 3288670247) (lf 3288670247)) (node (lf 59928551661581) (lf 7453331357280361742344) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541456) (lf 909824989048946738) (lf 140753663541456) (lf 140753663541456)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 90119) (lf 10939170840) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 7084333443002902364200) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 846751504521461768) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896947) (lf 936846586813218866) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885787659) (lf 864793393975787578) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1008901980485681198) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 882782499758440460) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138689183988937637950) (lf 936857581929496646) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659219) (lf 963849490866044944) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 1135009369000869946) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 8117504222524730900500) (lf 139103053766869) (lf 139103053766869)) (lf 3309861)) (node (node (lf 14832607373) (lf 8855446040869469945872) (lf 14832607373) (lf 14832607373)) (node (lf 1026937276495052932) (lf 6936606350433440595976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 990895278289027120) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 1597587) (lf 92369915904040) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 7084387486198430908456) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 945830695518486536) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 936849885348102200) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 981891934036115520) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852204085) (lf 1008906378532012084) (lf 7852204085) (lf 7852204085)) (node (lf 1761367) (lf 1062926485121990668) (lf 1761367) (lf 1761367)) (node (lf 8658067569) (lf 8117513262709334491216) (lf 8658067569) (lf 8658067569))) (node (node (lf 83418980840614172431630340) (lf 6715398548333900709904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860085) (lf 8265096213702441074752) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 91266444820518) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 1564833) (lf 1008901980485435416) (lf 1564833) (lf 1564833)) (node (lf 4765294601) (lf 7674512142180183867400) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 1062958370958917680) (lf 16040943787) (lf 16040943787)) (lf 3375473))) (node (node (node (lf 882786900221427845) (lf 927837191689322542) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15839232170) (lf 8855364989270316662824) (lf 15839232170) (lf 15839232170)) (node (lf 7583965201) (lf 8707529812508821061644) (lf 7583965201) (lf 7583965201)) (node (lf 8389615675) (lf 8707800054874742849596) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 954876381639639118) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 1008919572671742004) (lf 135802102669491) (lf 135802102669491)) (node (lf 794709) (lf 7231925398996240449556) (lf 794709) (lf 794709)) (node (lf 3162371) (lf 1062970466124005468) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 1008885487811067920) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 1080980466318344268) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 8117504232420335550502) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 15100813457) (lf 864793387331960856) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 765686710423339016) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 120953259130928) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 117658683621428) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664260750) (lf 1080959575597154350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 7305712370893166362636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672658419804) (lf 8117504248913009967172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 79724190736521) (lf 1135024764781297750) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 9298023804341949300790) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 846758101591228436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297)) (node (node (lf 14698373275) (lf 927820693310636048) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 8855419056655101018196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 860261) (lf 882798992432857130) (lf 860261) (lf 860261)) (lf 3457359)) (node (node (lf 100617059377319) (lf 131948912148504) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 7453286321284087955464) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722499121) (lf 882803390479368242) (lf 62129722499121) (lf 62129722499121)) (lf 864780748316999696)))) (node (node (node (node (lf 1138821) (lf 10939367448) (lf 1138821) (lf 1138821)) (node (lf 3825541129) (lf 8855220874082240544808) (lf 3825541129) (lf 3825541129)) (node (lf 114912858300615) (lf 882780301540491272) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 8707854092572713254962) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 954870335869190202) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 8855364992568851546158) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852433477) (lf 7674755338759085572108) (lf 7852433477) (lf 7852433477)) (node (lf 2105567) (lf 108859436630086) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 1134986279256260624) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 9298239979323086733370) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305045) (lf 945837293393559572) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 990895282853200012) (lf 92362466721816) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 6912860231) (lf 630578721601978376) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720617126) (lf 891820483057057840) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 92369916100648) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965346314) (lf 7896071247040891846696) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5436465169) (lf 74774576168968) (lf 5436465169) (lf 5436465169)) (node (lf 2023639) (lf 7674728343549600366652) (lf 2023639) (lf 2023639))) (node (node (lf 9731940491) (lf 1080971125838446656) (lf 9731940491) (lf 9731940491)) (node (lf 7852171285) (lf 1008908577555300404) (lf 7852171285) (lf 7852171285)) (node (lf 135804116164759) (lf 747678908983590932) (lf 135804116164759) (lf 135804116164759)) (node (lf 8657969217) (lf 990906274210873424) (lf 8657969217) (lf 8657969217))) (node (node (lf 14295408773) (lf 7822203192758487072784) (lf 14295408773) (lf 14295408773)) (node (lf 1548475) (lf 8855401031261475225664) (lf 1548475) (lf 1548475)) (node (lf 1013431976714698912) (lf 7453286337776762372134) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424567)) (node (node (lf 1564815) (lf 102258474123288) (lf 1564815) (lf 1564815)) (node (lf 581641) (lf 747672308155727880) (lf 581641) (lf 581641)) (node (lf 1941613) (lf 990902974870536240) (lf 1941613) (lf 1941613)) (lf 3506545))) (node (node (node (lf 9597689991) (lf 981880387217866798) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 9298113868637915480104) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 747674511742386188) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980599003) (lf 1062952873401057340) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 1008919577168183374) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 1080980466318344244) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 801722104512135188) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 1269787) (lf 819734302119346192) (lf 1269787) (lf 1269787)) (node (lf 35738222010417) (lf 1008926169741606988) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 990883184466690086) (lf 1990887) (lf 1990887)) (lf 3227973)) (node (node (lf 1466531) (lf 105558217064472) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 846751500763267080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 7785480240) (lf 7449731119) (lf 7449731119)) (lf 3383707))) (node (node (node (lf 2751602697) (lf 123158389325876) (lf 2751602697) (lf 2751602697)) (node (lf 26941189333009) (lf 8855256906177794457646) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361361107) (lf 8707664920497642422284) (lf 133605361361107) (lf 133605361361107)) (node (lf 139105067180221) (lf 8117513256112264724548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 114908697043081) (lf 1080987068958376032) (lf 114908697043081) (lf 114908697043081)) (node (lf 11511056563710483300376) (lf 1080963973643862070) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 53332555817045) (lf 7748515297854340235284) (lf 53332555817045) (lf 53332555817045)) (lf 3293461)) (node (node (lf 12684845197) (lf 1080943082922934288) (lf 12684845197) (lf 12684845197)) (node (lf 614467) (lf 8855446081551400173658) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 882803388063301680) (lf 7852564549) (lf 7852564549)) (lf 3293523)) (node (node (lf 100617059360903) (lf 1135020364117164056) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 801715507442368520) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991998988336) (lf 891810589734125618) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 954852740864573456)))) (node (node (node (node (lf 1138823) (lf 117658683621400) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 92364077432872) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 8707754990291166740488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329415221) (lf 1062947376379822130) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624270987) (lf 105564055633984) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376418857106) (lf 8855392014166615818286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 8117504218126684389388) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056383) (lf 8707800062571324244042) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 7084306408210998558736) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 981890277923455040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 81371645935636) (lf 794719) (lf 794719)) (lf 3309867)) (node (node (lf 270351) (lf 963862685005709336) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 6272559592575707807752) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 990899676335603760) (lf 7315742795) (lf 7315742795)) (lf 3178857))) (node (node (node (lf 172037) (lf 1080956280485314600) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 927833887450169384) (lf 12550758539) (lf 12550758539)) (node (lf 6510223437) (lf 6567707499954620760076) (lf 6510223437) (lf 6510223437)) (node (lf 16577650871) (lf 882808888842813500) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155205) (lf 116559171977292) (lf 1155205) (lf 1155205)) (node (lf 65424633258023) (lf 1008911876090232884) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 882786895388868628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050849) (lf 114356994768976) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838675991) (lf 819734300642934800) (lf 5838675991) (lf 5838675991)) (node (lf 16980123837) (lf 9298167925027583557696) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 828753597881057318) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 6509830169) (lf 119852807651352) (lf 6509830169) (lf 6509830169)) (node (lf 5436383241) (lf 7305658325498614562824) (lf 5436383241) (lf 5436383241)) (node (lf 13429734148749317144652) (lf 945870276460675120) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 1080971124630487086) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 9298140890235679752232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131955422773392) (lf 909804095509233676) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846250171) (lf 891820485338775620) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 981901280086278228) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1135026961187029044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 7231970434992514236436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3383707)) (node (node (lf 1269907) (lf 8855274904083629555728) (lf 1269907) (lf 1269907)) (node (lf 96718788228421268288176160) (lf 8265096221399022469198) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 936842186350526506) (lf 1925315) (lf 1925315)) (lf 3162443)) (node (node (lf 1315106070263562244) (lf 1008911876090232856) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1053955576127045770) (lf 936823494652854280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 7231970451485188653106) (lf 16175194287) (lf 16175194287)) (lf 92369916026920))) (node (node (node (lf 92918464454789) (lf 864791194952532022) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688721) (lf 7600923345159537033262) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 7305757406889440149516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153060609606910140) (lf 8707854102468317904964) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 936828446616682632) (lf 756683904919994384) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 864793388137316410) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605901) (lf 882786898610257940) (lf 68725718605901) (lf 68725718605901)) (lf 3359007)) (node (node (lf 12684894357) (lf 9298086833846011674640) (lf 12684894357) (lf 12684894357)) (node (lf 1663171) (lf 103360468844592) (lf 1663171) (lf 1663171)) (node (lf 15839568068) (lf 1062947375842476080) (lf 15839568068) (lf 15839568068)) (lf 3473755)) (node (node (lf 8486322021408760414342) (lf 1008923970718318616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 828737106011947016) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753663541484) (lf 7748542335944778924082) (lf 140753663541484) (lf 140753663541484)) (lf 981874338628845584)))) (node (node (node (node (lf 1204363) (lf 131952334995480) (lf 1204363) (lf 1204363)) (node (lf 12349415590) (lf 1080956277062271016) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092016033906830) (lf 8117504215927661133832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781667380) (lf 7305793459875714990136) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 9298167915131978907694) (lf 7852171315) (lf 7852171315)) (node (lf 120960574963908) (lf 945832894541742092) (lf 120960574963908) (lf 120960574963908)) (node (lf 1958111) (lf 8707854105766852788298) (lf 1958111) (lf 1958111))) (node (node (lf 29138736029701) (lf 8264898028930557345808) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227823600260169882) (lf 8265069192104676802624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 828753594659766310) (lf 1843423) (lf 1843423)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 864786790262095896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 6936642379230459625480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 936857579513495600) (lf 16846266603) (lf 16846266603)) (lf 3178861))) (node (node (node (lf 13221568645) (lf 837765199141748782) (lf 13221568645) (lf 13221568645)) (node (lf 15906349227) (lf 1008898681950797864) (lf 15906349227) (lf 15906349227)) (node (lf 53331750395921) (lf 7453151215494289850380) (lf 53331750395921) (lf 53331750395921)) (node (lf 17181884600) (lf 8117477222917199183932) (lf 17181884600) (lf 17181884600))) (node (node (lf 5301739535) (lf 123156241842252) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 119852807847988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167513) (lf 81370840170516) (lf 5839167513) (lf 5839167513)) (node (lf 2105537) (lf 115456506396754) (lf 2105537) (lf 2105537))) (node (node (lf 12282159239) (lf 927820693310439440) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1080977167783411788) (lf 516155) (lf 516155)) (node (lf 942187) (lf 7674728331454972461094) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 1319057) (lf 864791188308672536) (lf 1319057) (lf 1319057)) (node (lf 860241) (lf 747672312719130632) (lf 860241) (lf 860241)) (node (lf 16175177957) (lf 114356994572336) (lf 16175177957) (lf 16175177957)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 105564055535668) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 864786790262145070) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 76972793659404) (lf 1728595) (lf 1728595)) (node (lf 68727732019293) (lf 8117477227315245695044) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 82209907429028706310520840) (lf 1008923975214694486) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772813337) (lf 837769591349788726) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439131) (lf 7748479269057321205780) (lf 121510733439131) (lf 121510733439131)) (lf 3244301)) (node (node (lf 12550627475) (lf 7896071233846752313360) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 9298167932724164952142) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 801734199945347114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)) (node (node (lf 56627600613383) (lf 116553870311448) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535388921869) (lf 74774575710216) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855513644349823500462) (lf 846774594265645106) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878297594512916496))) (node (node (node (lf 92368171745412) (lf 963877534855512118) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446929) (lf 9298023799943902789678) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433491) (lf 846753703544717324) (lf 7852433491) (lf 7852433491)) (node (lf 1153060608667254972) (lf 1062957271984472132) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1204243) (lf 837748699420622864) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 954865381221695546) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 891794097865015316) (lf 68725718556749) (lf 68725718556749)) (lf 3178789)) (node (node (lf 14832607393) (lf 9298113855443775946768) (lf 14832607393) (lf 14832607393)) (node (lf 97926681115943859833552900) (lf 12818743400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 101162854842416) (lf 7449927751) (lf 7449927751)) (lf 3375457)) (node (node (lf 3825541159) (lf 1135026961187029016) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468941) (lf 7674692286165279014920) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663525072) (lf 7748569357542543196210) (lf 140753663525072) (lf 140753663525072)) (lf 1080971122617221136))))))
set_option maxRecDepth 524288 in
private def p23821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c927c7c0551e25195e19f86569e5f0ddc797438586e60e1277ac3731de911be290846e81070d2c0414ee18a163b82132c34b04c909ae1a5826a883f149420f44e38a42138a1c1c37307050e261b9838887030dcc1c043d586ee0f521e9c37707a53b6e0e78eda8833149420c44178a4a105a20ec52508390b4e1a482d285af0d2416b42d986920b6218fc347063d0c661a38318862f0d1c18b41f7839607da0f9c1cb03e507e60e581f88523073c1484295839e0a5223bc37908ed07c60e581f0873b0dd41ce44b98a4612e225bc523096d12d629184b485a30d2416842d586920b52149c1cf05250a5e0e782968477073411d439f86ea0e7a1cdc37507350e5e1ba839687330dd41cc43d786ee0f5a1ecc37707b111d61bc84748963148c25844b38a4612ca1b0c34506c10d8e1a283628a63147c29844eb8a4213aa273c52109cd139629084e489d314842744e1d86ee3872297c51f0a5d14ce28f85328673070419c4efd8a463bf2791c1cf1e453c261a48f089f1b175c2fe46f38f7a1bca7c5c263019e031c03c47118f7a1c42397c7bd0e5d3e2602b81b08f6f1edc3104f878bae17da7c2c15b03111ede3a987b69f071bbc3db4f818aea0e227bfc0cf019600a27bec50d0a613ce621e8f3899df11fc249848f19dd3dee0aa864908c213627bcc65106310e1e01f83869eef02d40c84f7599ee12047394f7386f20dcc2514dc582b202c40c444859b3a330c2428dc486370d1c18d47198e7e1c627b8cf6f00a607da7b7c58b0b0e1a8a7b6c231063111ce1bc810d08e53dae328831a8da70de42394607817a096a2c0c5810c0e0adc2a081e50da61e5218ec34706393da61a3865106393d9e0df80b501f109a61a5826886bf0d140e0835e9ecb09942ecc5db0bb2157a7b1c087045d0d9e3628366992332447b18c8507c6328a7b1cc911ec60f846444f6387ce324664a8c9107f232027b0c3e907ca39da7afc08d045d3d762b5837e8ea71df43a94f5b820600dc15784871dfe3d6677c81268ddf1df437746f18e7e1bc27abc5450a8e196a76ec58d1db93d561a286c503920d8a7a9c6c503920d927a8c5cb068609dc05e82588f531a9c32285b509ee19b42f787c50f8e1ea219cc3390d731ae41b24f4f8d560d527a6c5170d5a11242954f4b838a0d9233fc0b10cfe015c0144f498ad200c47864f478e261bfa29ac6c50a693d160a48493024d3d0e046822c8e4f08cc11a83d881fb1efc39340f781fa069407b492b84e209ec49545358a3e072429a4d238402348a7a0c11708ed0afe1a082be9e7f0b0c76e4f3d81260f5279dc5231dca00a40ab81b09e73112421889669e6f1d0438dc7cf0e3519360a482011959192e326864b0abd3cd6692820117ad07d60e581f49e5f024c1eb4edd83963b7272dc3450d7e0bcc1b34c8f991e39ac7978e5a991f323c1f283e31935323e74b83fd191d3cce1a283669e63193c285867a9e5f0fac1f18c829e5b172c13885f088371494069841a8ca7024c1ec446f8ca611bc2734e679cce39ac1fd8c9a9ccf0fe41ff8c82992f325c75883fd1ccd3ca628b81bd1e5214ac795c7490f0f1e243c34f29837a0d62793c041021200a232bc64902aa0c122e8c3470cae17443514f258a3e143c2984385808a0e12791c613022e0a52790c0c70327071407a4191832206840c94f1f85da0b945704f1d8ace075a78dc7010db71f0436d464181de01f22fdc5d70bf518f6320868b0c793c663d087029e2f084c0ea4f15841a0752789c5490a860e6a788c03503b13c3e2cb85b69e1b0ab40ec479f8e161e7a3a7c5b90e9e1e863dd87a09e170ab433186229e0700ec7814f098c6e050c16a4f078bc2115a782c017001e01ea781c0ef00f53c06243810302513bfe2b882af03b13bf631b814309693bee0948ef98e0a1bb63d286ec9def02ac3abc7570f7e1b7277ac04307093bce0d281a304d21a6416b40838bae09a2040c083001a0202778c51f0a6917fe1bb8ef08bf317e434685fe9de316b404d83d68213042408381b08837177420d4eef86e6103c1c2854507ad099e1a582669da314942ee841e8cff05a40ba80b10362041c768467d8cfa1a2433f4ed1839600a40b481751da11c3e292841a8da71b4c3874eed8d0e17c43e687cf0f4d3bae3df87568ec31eb43b047138f7e1c4a3ccc5991dd51b2e36587989dd71e7c2dc46d18da21c5a386c7c10e19098e1a582628eb70dcc1c246d18da21d6a385c7bf0e151c563dd87149dd306dc28b843f00d614ac0728ee78f0a1b9e3d686e69dcb04f40a080289dc704fc09d802886cb0d141b24ee18c9e05742734edf817a09cc0714edd80be07da36bc7370f9e1f0a1abc33d06ad1b562e5843d0d5a146405e81bb0a561dfc3c286d70daa1dcc37387ab09b603841f585ee9db7042c14a4ed980ea01dc0144e1d82b205741ec4dd5877e38d2146c1cb0a9e0a340fc48578ffe215c70e4c6598ca0a7c63f4857854e0a646ef47ff854637523efc7df115e1fa413b88428fbf1f7c42b82730ffd387670e8dd5855a0a6c6ea492984ea09fc4944e1d9ba60a7c70e4d8b9b16179c2f18d889b17362c2f48e4e9dab3b5476bc439088610b459e4ed592ea2d44222896e92eb10dc21d842312e91f7e13a827f0fbd3b4e02b8ed180b606c2767c04307113b360188037006a2e02765c1bd06a9) (q (ReplayFast.packedGroup 6 0x41f62ee80d30839413609c904ca0f705dc08450798e721d0a12ccf3704b1406619990189f3306f47cc4f6b82b63daa83bc1b91ea21abc38d874106b141d677380e09ed3056c7b447278bba3d0c06982690e4e07a40f5839d083d409635681bb204907be06781ef04d11be637c80e0a0e711ac25a5063a0c60584148504f8bba413a838c23f1e86115a837c263035a0b62831cf2320c60a4a836c6c50a6141ae19a8f52a0d31914336506784ee17ba832c29f17bd418e30884e6a0c300f403d505f82760b4282ec7670f09416e0ab812d0315416614486568f2b04e43ca505782160a4282ac143096d1e5628d833f0c520a2415f87338e661e527dbc6a91f6d414e7bf8268a0a30de41bb84e4a09f034c134504d8c520afa825c6f70ed541260b081b0a08f0bc479990458d161a3481e50438466099a820c30709b61cfc39e503f83b6089c132503b83ce09941318699207540f60f38269207706b416b4ff586563fd281cc2311e87034c7a1422380c6076c1115037848217ea7f7c1c31fdd3e060218f80a00f0d1c8035035807a3c540145033835603ea818c03f070540be0ae8505031d3e560de8f94a05b042c098502b9842080c5dc50298a563b9c7fb50278eea1e02812c5c9017e3bfa7d9c6b71f65408e3608ef09feb3fd41188365034206947f850218d2a3f1a361c6c31e953e6e35b8f9a82b3055c0ac8ed89ed308c47b4501f82ae056401446b9838a1ae280ec15d031d406e16682948df31b9c37c4ef38b2201bc779501982b63da280bc157025a063280ac6e30f45404e35583251f95404662e8c5307c2315a807c3e51b35403631986a2a0170f24804c5cf0815401e32a831b0c1b183435150058382400e3618364a003173c12c4fff8d961c0270ece1d083d3fce0ad8ff29ffb015403d4ffb9ff60fec1f48d909ff7365c1f28dae9ff302f42e58efe9fef02f413980e09feb08c4344868d063a06ac7e34f2d8f0a1eac373877f0e3609f405e85cb1e5a181c10380e29fe708c47f8cfc70d2a0c727f7c6c10a653fb63558feb86ae3fa63368fe78f6a1d0a26cc7490e7e13627f2c1e705ae06b40414fe381923d9a794c6ad1e523d327f0c04307053f7e38487548dcb1c6c3724fdd8c920f2426d4fdb9dc60b5a7ecc0c108193f5e32c84ea9fab16fc2af4fd3816602bc0144fd1889209fc7ca4f938b923e4a7e7c0bf081a0ec42f84fcd84e602f47e5c3571f3e03827e4c0c71f8f08c41334fc5848636f27e1cf750bdd3f060aa8649060d3efe0aa84da9f7b08ec1244fbb818e3d9a7dcc05303e93ede794852a9f6b15d41c04fb3838614442994fb182ba13a27d7c5c908153eb62c6839c9f57191426d4fa98cda135c7d3c73f0f913e963d785f09f47059c32c84e88be70c1c11382668bdb17cc34085ec9f431abc1ab4f9f8dd21d227cec0c704cd3e6e2888f649f331ac41ab4f978b8e107a7a2c0c71e893e5635883571e573cac2954f93817e102a7bec7ab0be13dee2e4838d08193dd63a587b09ee3071c2984f6d838e3bc237ac6f50e913d960e185309ec33c5403e4f5d8a563d3e3c387ae9e8b175c1334f438bba099a242ccef09093bce0718ef30be13ca633687b50f011c667a68ee701c50d9e1a283668dfb1c6437e4f15809e01440d84f0b833e1e4a77fc0e10bde3bce37587b09dbf02fc0714ecb8bae0992733c1170c260a5a33fc0410cfd1b5627886d49a470d2c7b24c9783963dc2495ccef1ee91f561058d22805f00bc7a247d38ae23c2a3e8c33d1e511f3e7338c968a3f147c7be47cd8a323dea3e3c3eb1ec1181e1a186068f8b0d2c7b647c184fa24aa3dfc33d1e9d0dae1b58f5c8f7b166c7a1472786ee1c9a3ddc1a71de51eb601b8efe8c8300ec32047898d6619e23bec5671e290d6619e835884b30d0c12c43cf86de0f3a3bcc1b91dbd14ae28b852a85830d04160425b8686096a1e5c36f07950af61a082bc86070cfc181425d8686097212bc34304ad1d3619e8eca86ab0cf41aa4353867a0d4a1a8c33d06a10dfe1b5837e88cb0dc4232446386e2118a234c37108d1136e28c84da8817147420544d78a32135a37bc74d0ded1d2e3a6874a8e671d3439946eb8e9a1baa0cfc789033d1da63c487688e7f1e243bc46e98f121ba237ac7890de91c2639f87088dc71cfc371400b8efa002a370c77d0dc11dbe3be876e8f571eb43d547678f5a1d9a38ec7ad0e391ca63de87288f6b1f1c3e247758f8e1dd23afc7c70ebd1ce63e387388f231f3c3c846cf8f9e1b3a3b9c7cf0ee51d8e3e787628e6f1f3c39b472b8f9e1caa3d2c7a50f691d663dd87588e4b1eec39246df8f761b7a39ac7c10e691c8e3e087228f1b1efc3c646c78f7e1b1a3b6c7bf0ed91a1e3e886868f2b1f5434347938fa61a1a3c8c7cd0d0d15063c885408f1f1e3c2a0478d8f1a150237ec7950a811bee3c98540833f1bec0cf46f98df2067a37bc6fd033d1b3e37b819e80171b3c00546cd8d9a002a364c6c900151b1e363800a9e1b15a47864f91808a12741c44305867e0c12183c33f060d136628c84d888131474204440d8a3a10321e6c36f0799119e1b884669f030dcc7c04f79868e3de21c3c373070d0d9e0e483669d9f0dcc7674f6b868e3daa79fc58d1e7d3d360dd8f4c9ebf166c7af4f3d86ee3cf27a0c6131e81194e1bb86529e2315b47884f258386) (ReplayFast.packedGroup 6 0x394c37f87131ec60bec14b82910c020b0c0f08bbea1d700fc0228bad00560044006856d225243cc1f586ff0e0643ac77587a10b6e3092894c6e10e0e43ce7298c2ea1d702242cb90eaa1cf0a5c17d8309219e2f220f0c59b0e261b1c3c681e10f79430e1ce8ba29fff0c2416182909eb312a45d14f07824e0e02271c64f09c53be686187ac9ca7159c0ec81d5053a0a940fd820317e62fdc5df82c3227638a62a781f69ad70aac8944d538b420f5a60bc5ad07b12e467ff81d4824f010c01f80450056003c2ba80ab0902049a5c6c33b049916de2cb83eb07961dbc78385b68edf02241f580a6824f049c89b4147841632fa093c12708fe2eb2093c5450ac2049c0a3847f1a0a0f5c1d88cff081e0f0c68546fd82ba1452376c5150a8305742754147828e11fc68c414787d6022410990e703a9049e23f8c48815700ac008800f024e051c1e280aa879702242cb83ca8157151c2a2837117562eb45c086030a823c4437f87070e0a1c4c3b686e10f4a1f4c5cf86c91736449c26783d9174a02241f580aa8d930a5c17d8309219e2e5a2a0c5470ac20a7c15682a717362e7c5ce8295052e0b0c17d8309172a2e5c2be85990dfa433a0a3c5450ac2150c015800f001a051c364860302060dc41578c1717221dbc2328467094e133c1ce83d917162e342bd85970a821bb47804c178ede305a63ac7090f59305e63a860302061194253839d0952305a63ac2af0c063c4438287a521bd313e30190de8e1b0b0c0fb46c9855e084c08181491df1051e2a38561005600443648b930426051c8798c70828f040c109814718ea084c14a82b30586313c2be804b03ca44b40ea46c98206151c2b0802b00220dc47ac8c310426051c71491411c2e44841558295052e394c15982c30612354c6b5857d0096021c0f2870d0d914506109802b21e53d6608185470ac200ac00883c51eb244fe77d8f109eb30a741558bf3180e44ec14b8bbf05f60c241018f59179144ee152829505862fda1e5c3eb07951bc61618294824f151c2a1802b002200340938d151a2e2ea462286f1094e0e742548cfa8de31bc41ce9139875e33ea7acc59903aa3d1c7b146f18c06117c77e8f591e221bfc3b68465020a1bc27acc29f0de30a54667412788be44ec1ce84a71dfa3d643788c2d024e3b227accca9171e049e0a481268de3040c378814922711bc608181270de21dc67ac8f108de30a7414a8e14824f040c30184650ee21bc41578126a27744ec7478c15227b05247ad513b820612a41d79139985e180c232876f8ede1eb289bc48108fe345a847c637211d44d62a28543081e0e6c899c01707ad2e2601a8031171144c62b9803903a944be0fe81d4a25b1c34380512b899a2ada894cefb03b1449e082860908cd44962d78246a02706e480951238e16078a890cefb03ad447e00f8290a23b180c24390c2a237094414151198aaa0a4a88bcf190b6d052e0a58126a22b436c0ea51138e2e1b84869511184ee16da887c27704fe267a36dc3470696443a0e8c6db0e020742887c24d048a168c11d4f5f8b361bf47af510d8a9a1712885c6cb0b25442613f827714f1441e2d08f2e85cb0b9450851058f4a186a881cfff0b2544060c38246a1ff0f8c78750fd8b5a026c11d50fb84fe09dc53a50f980220e2287bc95b125a09d44b750f18a9a0f5a150c565054243c236ac1550c921b5278dcf1b03a943d628e80c1033d43ce2b38101053a075438386ef0292049a783c40501ae3c1a878c60521bd1dbe3b78706a1df163402f81f8828f00dc15281471df143b62d08652a1d71bfc38387031dd61b843d083cb014e10d42db50e98112439e38386e10155439620785fea1c701541ce50e1811a166c1e650df8926188230ec7050f4a187286ec5a10b89436e36f80a6a1b319742e250d78ac617942db50d5957209cc53350d3810e02aa868c01f0261433e2cc8f628dbf1b7c3814f1d8e021b2c38187a10ace17948674ef9824e3be478e50cf8b6e14ec2c950cd806e049c77c81d6a19718240828464a193043409850c7936e13cc4de50c583b2430e31090c18f4a1c1285fc03f0eb542f6302862085cb42f417082e5136142f64c782e314291a761a4834505f11a46348869d0c7142ee1a4834b00a607c2833c5cb20cd42e619487bea16f0cfc3238790a16b0c9409c862905120b7415f87bf0e561d027e5c6af037209fc7e54fdf9fbe0752238c54f073611c2859c1cd03960992238c471097142c635d85f68c1b184430650af8c8e19b266accd5055e389a821c0291efe410a36ac2770da942b636081c708a214ca855c26704d208d40f5855ea047071c2289022a153168c2e25009818240220cac7870e7e14ac0ca84daa14f059c32c84e6a14b030c0628028a147143c850c6bd1ec9427e7cf8358a13b1aa4279852a9d2713c41e484251d25426e22b8ef0a1330cd41b250978c5204e41605095838a424617b90908e771cbc39d50938b6a264a848c6bf1e652fd65fa8213041635f25facbcd041a2fd2793c091039a3c9a847c143097142363228fb69cbf32443e38e5f07fa3a7a08ac115022206c2845c03f00fd422623584b0a10f107c2294b098c8e19145845083836a420a842c1c30a1e14ba841c3290d560ba41aa4feb8d56191427b8feaa1030d1c0ad81b0a0ff1414299501b82b60c72146c28d2035))) (q (ReplayFast.packedGroup 6 0x6147b25153835a03d28a8c11508ed453e34686990c7102b60f382d6815302b400180a8a29b143c22d514b818e098a8a4c2610bbd451e0d081ab01e944fe0df8188a17701541cd50ab837e03d233fc1cb0cfd3c6e0188f1a9f9f111c7e74759890e1d62821c035227d1dc601a87709ff342cc82145d98bb242aa79bc2771ff1186e0dc8f368ad315a430d4f1d841a3c72846c4f321190a3602d828ca04b10d48124fcd83723f3264bd0bb192d40460dd9010a1eb00d40ea5077868643d2805c27f20ed3fde060900a9fe70cbc7f94fdd82aa3f727e8c1b91fed3dee2168f7a83db06ec7e8413f827e07b2783c0311e0d2e2601c8b889ed30cc47b4507f838641fa817c1c3205d147e35b851e8e9b1ac43a64ee18a423b828a2c1a1035603e27c1c4871f05450e1048bf4a283021c2cc822ca27713741ec50558c6e415284cc1c1213144b6284912c88c70cbc1188462a26f14147f7505d8a564174206512d88d644a60ae84e6a24f070c29751218352068c0c54471803204f423850f98b0a0e6a59ec059036125d64ba90f912da10bc59e50f9888a10ac4b350f3a1e61114221843712dd43ce8798987087225b2879c44708762d420f6c1ed05ad43ae05f843308113cde13983511e6e181a062c1bf018a06c2873c1011ebd078e2be81e2a1bf437c14e82af1c0d437e685829f1999436686c829f053a33fa86cccc9055e37ca861d0c31c2a0abc66750c3853e0a7468b506d877a0e9c6a14f1b84023c6c03948198c1a0a5a292c525019206c240bc8171032157a825c28905613f3e2e480bf0e921d1c37487690f563f3c07150499a0e0abc75946b9866e1ae2808c277017a112483a8f4c8fa31ac43e85001817e10d42e4840c9ff707248364fe78d6618e27efc52120913eb60e3845101f11f4e2e487d28be7053c0d585f29f0700dc15787589efb12a48654f6380a601ea7afc03722413d665ac8b69086625f27a3c7ad1e8e1ef27a7c4271489052e08184810295291e52c842b148d2b2e56684c315953d062ba8ef48c03188430085928deb1bd41aa461b8cc2186a3bec0350ef93c5e2be804b040e078a783c5671e2d3c062b381d49df7412c2054ef989aa134c7854e5380a601fa6b5c10b052d1d663018b971e011b36366875907950f3677b83cc98eb151c87c4bf78a4614942334bc98aea3e425dfc55508ed2e965958b6b04ea2a624f6c4250862279a34dc9dd087a27b2340c6810a551a3e347869b0c712e7601c8fdf06fd2e5e7c18622972b030480047178e2e0d623e9c6ad08923d347a785f08f371abc1a9478f866a3d2a38bcf7d0e8d1c567f3866a8d9309440f146018f4a1e6a2d6c3791e81165615781d688cf01541cc44638cb2059c18e43939ff640421c7c1cb043d0dc602f8fac84571aec31f41e18aca437a0efc1e10ae23c1c23c81df055e180c77c404d809a078a0efc1e10ae2180c7838479007e011401581df0b3643120efc1e10ae2180c7838479007e011401581df173a0a9c86241df808a00fc0ef822b03c215c43018f0708f2049c0158011001a0dc40ea86ff0e0a1c04389876d0f4a1b2c23284a709522e8c1ce854f0af2119c5d48bab0b26186c2f090d886e307ec1c7870d06e10e3e2a7829505860dc61c98b94845700fc022802b020608ac37f8b990efa2ea2115c00f008a00fc0ef8103020a2e6c0f085710c063c1c008800d06e21c4c775876d0b2a0ab45cf822b17561b242a7846307b22e942cb83cb0f1a10141cd838f1745118e3018479007e011400684cf08c6129c1ce8f588457040c022803f03c23c1c0ef8595054e0ab45cf81050012117c1158673094108ae022803f173a1c4c5cd8571024e00ac008800d0b8a08fc11585e1172e2e642a78ba90efa083438086cb0b2614ec2be822d172a093c16181f88b2b15c4301847900564312115c23f052e0a545cb8b9905f60b0c11582511729119e3e986c9173d077e0f086031e0e11e401f8045005600442ca855503be04140818b9b0ae2119c37f87050e261e9431082ad052e2e7c17d83091ec62e5a233c5710aaa07641538295173a0b0c5ca81d5072707f45cc41df9e0e078423385550b2a180c23c803f008a00ac008800d06e216b45d2857101120e4c37f81d90b360ab41538297052a2e7c5ce82fb06120b0c5cb8b951ec607547af871703be002a1c9c54d0b2a0dc43b6878d0d8e11942538393218516b60f08f0718ea15c4157860308f21ee4310446788f215c4008802b008a00fc23386032189119e233859b853e0abc5cd44678aaa180c1b88297052a0bec2d685a10b2a0abc2b882a717562e5c5ce90cf05861c545ca878f0afa2ea20f0c03f008a00ac008800d175a166c01f802b008a2eb40818f0708f22efc618856d1ad6301c0f08c1d0022003c389876d17ee0a745f98bc907b2133c233860121cd2f262aa85ad052e2f2417d90ce97ef00fc0158045175a040c7838479177e44fc6184bbf807e078460e8045175a040c78384790056004400785a107b2133c5df87130eda119c893853f0a7218045f98d6b180e08fc5e48f6305f60a5a5dfc03f008a2eb40158011001a166e37f90f283c300fc0228bad1e0e11e40158011001a078461781031df6394a0f0c03f21d630c40448045175a040c0158011001a0dc414e82ab054a2fcc6038bf7047e2f242cd8c2f0ace) (q (ReplayFast.packedGroup 6 0x45c62c391708827104c87c4c8f8406347a640c27b04ea28221edcc8f07b60fbc1fb83dd19013b5e008801900fd325690f848f0922330a388c0ef0499086610c87110e8916962d283d287b70f6c1ef83f11cc50f6e64483db19293a167428e55075a39a2742c3b907463a12215d19d2431108e8c48ed7084610ac59f522f8026006c03f4d0f80aa43e2677c3a307720ecc742492b925633bc248847d1a1d3d767ae8b68a3133b5c2118b5096bb10e452c4a8984da2a22211ced7086e108c5ae4f4f8aea42fa523d1891b1128de5238a37087a3d3a916c26d04f62a5a90ccdbb040634928c4c2031a412a3e1368a8e9a9f031c07a4bbb9776084c1008d4e9ebb3d744f989f9897627e27aec4c923112a7690c826d04f62a72797c6ad1eba17ba5d7cf2f175d485e90b8a30a457266c4c8827513193dd67ba9212a45312fc52851498b0e4522512c99314560b8c5124a37947e10c451b52279eea3e82912c3bd074e3a3a7bacf7524212eee5dd820318553cbe1058f2e9417282c5168275149928ee51d84c31325488e2b3856d0ae639ea910c6030c0a2faa90fcd9d092632da5d7d21f175e2f6a90fc2130402349a90ec21117b52ebe1098203175d188e3018622a43709c44cf5219966a09c453d521794b209d450643b7876e2f5c6dd83bd1b250ede1db83b507862f421dbcbdb076e366278dc04b1e3540ae815821304023522350c1cf0d4147f630991fc9b1f363c6d283a31b31363e1d683b91b1d483e9078bdb07763662907c3c507722f421d0d217241e36641d08da4a42f364c6cf83a51b7548560da881aa4271abc1ac52118d5e17ba907c3ab076a363a906cb8f190e0e9c646520b8d060c1a904c233015e092218ec23102b60cbc18e4f3189ee3e9a72fc4531f75324619d8f30954313f429541998e821cdc3958199060929fe550827f14fd1f1e6488e5f0f8e0ffc1fd8e62a40f14147b24fa78d560c947ee8fa7215d48161938af6a407004c0e5801b240301ec11051ff89962ad28edc1cd048929ae19491da924f29ac4934fb18a0a3ec28f8c2ab1a15442688491f116512a8653f8273154147c61398a96925f25744be8275125d47a62ce85c4926b24d44b251db864e2bea537c5c30abd29ae535827f14dd3e268f889628d4347a4014469f8d421a7c8ed8f8903f1160e2c1852aa3fb045c23a4a6b94d62b9253fcb3904ee29fa8fdc449087e2c6a4a8c03b00f5249e4a6892712a129ae13b8a6aa0bb1aa482e51f98a1e3fba8fbc7fd04ea1f9a537c27314dd249e13a8926a3eb47d449250d5a1aa09fc13b8a5ea3eb252413a893aa3e72a241398b1a926b24d413a898aa3df29d42da8a7ea3db47bc8f651f1887a256a8f7d1ef04fe47c28f6d1ed130d47be59a82731539443e8f7910f120209d447c51f184ee29ea8f7c9d9121a09cc4d451ed926209d44b0425d818209728f5c3a521b147a6350869f021e46020afc16302bd479e0e380c9089a03e28f2c6af06a9478e14d8e06a3c3376c14f8e48857b04d415e4e479c8e17947224cf587ca33d254fc275153d477e2da908c985b16d47db4c23985a17a42f28c22985b30842f38c2ca3bb032420c4cd1853e33428edc05b1edd47668ec83b9078a2fe28ecce350776300a8ebc5a7047547560df80b501e9474e7b88452a3a316141cb51538346454a4e2c9c5139a41644ff49a79402275c13a89a6a37b068c8de51cf84920934197823a964307341244b1f96422c7c218843d16213dbe35086950d3e1a347b751cd8b4a0f5a8e5c0c908a5472602c839aa38f0a248264f6f9ede07e2819c1a1206546b68d684a2a38b06ac18f5169839a073c4529169110d46ee0d191baa38704cc16c4abf89fa13cc55f4a77886229da837c1cd0396073c83751c180360e6a8dfc1cb043942b628290ac8bbf153c2aa85dea37b06b407d51bb835a03e28dcc063029946de0e581cf05a546d67338efca367072484851b183ce0bd48be446d88da050625a84b102820e6a8d7c37906ea12c28d6c1cf06f2184c2af504785e2411c0f387baa357082c2cd51a9807601fa8d3c1cd0396452a8d2c00d03f1468e17390b8a343191c181519fa0da3502797c20d03fa2ef2732c3f707ba0fbc7328f2f1915467610681fd1a913cae35881b509fa3cac84151998a163ec2395c72b2331035600f801901a9466e29587838f061dfc39791998e6e0af41288302a32f050c16c5195841a3ada8c9d0c321b20ec42cd519180c6088284bc1e7043d1cce1a086290e66425a5f7c29f17dd463e0df8524a31b08341058c20a3171ac4795874ca313130c5b2518780720dfa8c2c10902892c7e2168b1ea30711347b65181822606c28bfc3af1cad45f60a182d6a247448c37f4ee7803201ea2c1cee701b901362c1804ca2c70ebc742515f8226458a36fc0f522be03da054c03501521b7c0ea517b9c260a7468a459b8b362eb414e8bf2a2eb45d45d451798ee63f728bbc03703a945d614e8bee98df0a7c63751738736033c1315171a2ce017c2ee90f895932b244a4843315b1057e0af8ed8a2df016c0fb516d807e01ea8b5ca59099a266a8b4c167063d459e02f81f496432c842158b34a2af016c8ab5165983230bc1d28c0ea2c70c2c14b51618bca39aa8afc1c708a5457634686990c7d456e007801700fd4566029805105b1455e16481f6a2ab) (ReplayFast.packedGroup 6 0x15345f58df5093237e47008eef227937d63b8854d07d637d49448df7254e37ac777d0431ddd4a9e1d78beaa5132fac3b885450a9a0fac944875b001a0ebc6f9839b081e37f2944cbeb0292040c05584791bf5410e006840f073537d65f580ab08f20fdc6ff81031c0e2fb60a48dfa97d702ac1ff87710a8a2fb424c90bf17d6077c3ad4beda17e2fb23b8c0ab07fe410c3b890bf1bea2fb424c8bea9beb1dc4055928909320ffc1f583f71bea37dc1eb840f075e37aa944c3ff07d60fdc3b88df51bf20f5c207913d875e37b23b8c0ab0206410c23c811907ee1d6c0ef913d21be05243b8513da0861d6c0ef83af07d644f46fe92891be5410e1fb83eb208637f47038e15226a4aa2821c0ab07ee0fac1ff90431bea4a9c24c8e0d075a4ab2953cdf71c1244d495352ad9bf244d46f65043815611e408182af20854a066fe860325014aae70a92a9875a37ca953c3ad1bd537ee1578770815702ac008838281574aac6fd92a700c604642d7809f07020e0c05583c51c1137ee95692a9254e0fac5f383c51bf54ab695383ff078a3832955d2a907d60ffc24984811c1638445f38dfca553151c1c04df59c0237d489d8dfea54f0fac1ff812697cf137423a4127870240c41c1854517da2f9c007812722762faa662c29f055a0abc66252a5a54a0a741558ddea54b339c14d8cd29f3f3e7c06f52a385c609d47ba4923a546248c13f8a34a54709ec13e8964a4e309448a0500d8512374a291c5232019477e2a385c489b709fc21a9226832f0f2432481551fba136c3bb81970ece102a4f6c1c124e10396252913b0945037e06f819701c927ae21e91de8d371a6c50089e5084e27aa34dc9ed0d35409e27883c909b714ac81384da8d071a0c18252a18b5e100a72dc1c51cb54a7e35f8364a53b1afc84c43618d7e0d82372c27d03ba02f42e586070dca038a645c2f30c6218fa1f8c3f11956322c1f78c9c9913226444b80289027204c407802887eb0fd41f98c88a537159c0e943f1a5360fc41fe8eb8a53739fc1fb8e6ca5334a641f883fd1d694a6673d83f71cd1347e1368d1ea30b273c57082df156532068c281b095132a245158a7504e22c6a544cc81151229021f6c3ef07d94a5e94a8b20998f331c6f4829d19ed4a562ac854b0b894a4e2ab85490b894a462a1839c84d7073413551818d760bd431f413b869204ec8c0928f8c620b52946d01f03114a2e2258feea22f15b488b9188a513103c1eb40a581ae02921f6c37b0f9e0fc41f68ca2a50f0424942c03d02614a0e0da81b91215347e17081dd1a3d1b1e2cc85b8810f021c3635281855e40da92fc43d24bd49fe2ba90dca247448c0ea527d866a063293dcf6b01a6359a93cc15d038614140c647cd89ea1f32799c1a31e6549de31784b0a4eb0d2c2ed86a2a4e706fc05a818e82cb2e1414f8b9282c305940b05271866a400a1b0c2f306c10c6e0b38659063549be48f844114b105860b08028a4db18bc25a81a31de13fa67f483549f5b3eb42af526b8c5e12d2934c6bd1ed93f5e85f80f68ccb059c7eb44838ae2120c33282ad0c45499e064841ca4cb01141c45263837e03e2930c6bb0ead024e35e8756811f023c049870e845f15d41c24151893a16a2045c713011608bc0a886c6a25f15cc897525f8d5a14aa92ec449086a2b1a8c5c1bd2315496e1a486310d45495631386990582076c1344fd58b763f52769c5d72431283e13c86af141d305e04d8c168107113c06380831acf017c92a463b8c5e18ea6b1ced303f1331e157829f198d2f0e6b18d6707622f0a92cc29f18d5495e489806d131d49562c6839aa4a70e8c60a525180e201bc47d524fa1860eb486c50c58c1a0a4a81bc57121892f8e5f283a317c5183e6e48daf07d63172305c60f0c161a8a7a2c0cb04cd28ce24c8fb485071df410687030e4a0a0a228cf450d82114481b8a32a49b173c0ee8606a49718b4315855ea493175c2e090b094df16f4537509f8372427a3abc62f0c710f2e3b787570795427e84f80e2a3eb09fc90951098896175436085fc8ceb1acc33a4fad80420f626e5c4ad00ba0e72693c62f096d28ce0638fac941f172c05e8d2692232444507892104e628ca647cdcb09123672497d109125d084664781ff842207fa86ac5890d45281e86a91f49223281c13f82751221281e5038277122d47461b882690bba4742923c6bd0a61491685980291efe014c1344d3783fa082469b426b839609aa921c013003601f2920c1b9244d48fe0dc8356a47b06e43578fcf06ad47062a991c081bb06e406e8f9f06a948ee2a791c8a47301f40278055083935f621a8fca991f323c6be45a9808a0e0a1e9c5a907a548de13d85c9085a17c291ac5130cf946d68da8f08a467027c12552318d121a4c31c521f9b163612778c6bd1de13f0e3578fc306a5486635d85fc83a303640e88072825700fc72941258256001409250d78b2e435a2f5c3c90b921a9c2da84f70c8a17ac3d7873f0ed2136c0cd840a8dfb1bf489f52178aea17128d8c6ad0d522ce253bc27114ed2a7654e92168bdb16442f651499b32317c1f28db09f0715c47c1428d821e0a322d3c5a72291466631891b09fb3173c7ec44718c6611c28c4c56d21e945f63279198a2cf18dc8be4f6b8b1a459a77dc3331ed53be628c8ef89de7147477d4d27888e3bca0ffc1ff1a4d)))) (q (q (ReplayFast.packedGroup 6 0x50c2c48f3f1ace01545fb927b1e8646a48f3807f007e00f4015834b09c2332c7f382a08be7430c1dc8cc685430a8438881730f8e137e51f84cd13250a8611a823f0b8a158415084df055a4a9226fca1d099a263a150cce703aa1c1c38287530f4a0a841bf83b918fa0f9472042a199ae38d471b82a11bad106e826837122e23b742c481431e12106c25a44d9a09e43e413442d59ec23b742c48fe705a9106e7e48e6685ab0b547b08edd010201548d4807f007e00f4826927b0836498c1b8858917ee13840798143069606c4840827b028612d4733824d066a05cc3e390af1565106e16a8f6106e23b740a18d67010201548d491e700fe00fc93d904d06962fdc20d84df09c203cc0d88b5109b21f1a26fc0812352498a20dcf6106e23b740a18d67209a45c493d8bf7099a106a26cc1730499106e0408f431cb626ec501834b200e27648d183290e8208c439b89cb0c8e06fc2f981b085ab3d841b88edd0286162425a845f1ace020402a91a923ce01fc01e915b209a3d0c8b8927b06962fdc2d18df525764adc276913b047e171420d81bf210244fc2a384211cce053c26f865b05aa1a8c16d86a51cb61364803852b0f161d2c95f84cd13b242e450152bf95622ae456e83252315136659a8b0b14022b645b78b712106192426c52b7a09a3d8402a91a900fe00f46b392b71e854af626689f2a5773d8476e85891fcd37d67b0827b0102359c02a807f007a3b7472d863d1e7e16448618df4a56f08fc0c850af8b22430a803c1b7037a27627b0d04d06962fdc02a904f21f209a40d581a5018e3d8401f8d4108ae401a826c0a70101401e1d9842a9f0b413453a826f12b5282650489189ed71b047b24637865e3e122c4c5890c6e438a6a8c325215d104e064844f01f10c5626689a0814f029c35f83138f1e18e2053c0a70f1e0c4c95b80ef00aa104c5fb8f6b062a092412286910d464ac43378d50862b1a4418a4f6b86261af491585ab899a2a7218ad15b039a1e3c18992b701de03cc02a841317ee1a8c2d5830f047609341b28315200e354691584cd153a11347c785c48f1f162431790e2861f16ac187823a8eab1afc3c740a79ed601543aa80a712664adc02a840f07361534657d15b07ad1d56015807e814f3dac95b8497014e350224bc0552115029e0778c4d011203ac07980d717ee0f9405386e30eaa0ee40fe85730d220dfc23c8d51092e4a1c657431393da0c4a626c1fd041a3132189c055256e104c22780ef00aa0e6c2a786bb08ce0e7c7b58bf71dae08ac34e83130d4513e627e84f9149d0c4e17c8ccd052e0c4c1868244a56f015495d92b7068a1afc0e291a9228a46ec292839f0c714aee35d85fd2573175468752b7a4d23dac54e8a89086e10ac266922aa5674acc50a52b5906e209413a882c94470ba416f8a22a567287c13a8a04a56316742cf86a2941328ac1398a08a55f13ec521498d905a1f6c139882491ef263413b88f6a00f19441ba90070d461624537510d8a864432956c5e1219e09fc48c5197a55a465a938d27104fa09ec48051979572465c4a452ada55a24ec13e8a14a55b09ec13f8912a553262c13c8b3892bb09ec4ae52a784f22cd2940d281133518fe359863ea53316742d18f9ca3e7060c89351cda09e47348f9528984f609e44b750cf92b6433c51551f38bfe09924e1c9c323e60b8c16f8ab896db13245b65281921a09e44ec527191ee264413f899aa2c304f49354e7b866a0d7a2f3c5e70bd245822f3ce690bce39ea645c6bf191548b64ed8327138d47ce4dd82dd13b1465e13c8a1e9c8f25f47238a4c99cf465c66b848f19cd465e24884931c6d460e82785fe9c8f09e45944d8b84fa09fc5164ae59b16391a554c69504c9270e55489c305d22b92678ccf7091633c289ed1f312dd0e7e2c4862f073d44ae128859903c6001c1164ca7a532329c94c913d19310fbe1f7912aa27b4a641f78c86a26b0434942512b87ba3982889c63105b1410e9168a7904e22ca26a2c089014d350610681fd1a8124ce10681fd1a891cee2aa873a8f831f048218932a19f09f458d504d84f209b4496504384de09b44b14933926609e453e4d37841a34da4e8d29d13a13bbe2e082469c133c8c6b9463b8d7a18ea6fcc6b30cee1a4c7f34df7818e09a26fac9b11bd644aa6f6c0c90baa113c38745eb884e17aa6f5c6bd2305378e26689b09ab711048334ccd8c6e465a664cd79053a330a5f5d113219d1cee11a8d2287a70c9c14490590e764132055c0ab07fa35bc6648d2d07a61df41e983fd07ee02ac6f283eb1bc61bfc38992711ab643945f54cc987a60fac1fe80ab1bc60fdc6648de4999706c40798080999313845f5c3ad1bc113862078d668823305c7a183d487a70ff40558de6812f025c20883d4824f13841e940ab87fe0fac0558cc9024e0ebc5f54127824e333c24e8e0c99930eb45f5c0ab07ee0fac1ff8beb19921dc470081511999332666481511bd92fae6fc815119951dc689a840f0eb6003400790f1073502ae1ff83eb07ee02ac3b8800f17d637ac23c803302321d6c6fa8df7226a381c86f8eee9bef11e46f990d91ddd37d601992809bd71d6c6fa84991bd637fc89a8df69beb4ab47004beb9bea02ac5f5849908f200cc15783ad1c123bbe30190369beb0eb470a4beb87fe0eb4706477181560fdc1f583ff0ee2) (q (ReplayFast.packedGroup 6 0x27c00581a1115e210c3f48027003a008c00a901109e23222165c393013e068445787e90016210c27682cb202222aa1c9c0df116610044558511001606843ef837306ee0e4c44c44018802037c459837908123b8445344098016210c0d088af0fd213b47a6877f0e363d4411380df1166226436a9019111110060d088af01be22cc1b983790146100445385af081213bc24f889e8343037c459833b0b82068491a889e8343037c459833b08a211e40d04461830a128a20bc37506ee134206fc0df0ea5102600588430b9617843f487df0376112479740df81be0b2e28782ca81bf226432e84171ed622bc94985b50802027c210884b114e13dc005884306ee3a7c1e4889d0812113445787e90fbe1a9c6ad87f101bd105e42588a7113213dc0e1865d06ea0ddc2998fef0d1a22bc94984170b6a3a3444e8eb1080e3a7a204c37506ee1754225841688071adc0e385310a1a0b2e44f84cb1019002e00582cb0806102405a840108a314443a9440980160b2c201840908333e6c45544098d86002c165889d0806170445785c911323eec21086ad10c9100e201929300160b2c20488a71166100c45786c3113a0dcc1ba8377113216d41e485eb1d020e9473144098016100c7dd86c31096114a201c00b059611443a9440186e60ddc3e38898859702d44f682ca8723331495242cb866a0ce4949824c80174a7400541f7859607da1b4c1c1253d0cfe0e0909082a7496465240a386ee0de427140a1834a4242005c00b0bae160a005c6c3113a160c00588ab014222247b5889906f20ddc33288a707920dcc1ba8fc70a1e0c740d6889f0d2612e4451846106fa3972050c0a1001622ac7b585828143002c45587e911321be4276833f0d86227421480bf0a3a0dd41bc884b114e0f247ee81550eee1dec37b87670266102425981528017160c361889d083213b43f48899085206ec05088b30d5214ac3c087b506f20ddc00588a70cca028c4444153871a228a051c6bb014616bc7c340a38c8e19b419388608143002c45385210832160c1a586b50c9e141c351889f0c5e12ec451400b883213b43f481bb0d86227444c84290b0602fc1b483c90bf616bc34084030802028405185c111661aa484e86450efe1e0481387630ee61ed40a990eb0816135c333857f0b9a180c2b786fb0722002a340c75d0ec21d8c3c28681081517ee3f481bb0a4e1b0c44e88990852160c43d84550bf5106629386c3113a115420c487b89e21b0c44e86a50d1214ac18e877f22f2222220cc89906ee3a4c20c88a68fe30dcc1ba8e8d074e39da2c1c8af0fd21b0c44e85c9086a02fc1b9837711321fc4455845903761ab443288b3252616d427e905d07b639ac04f83a70b052196361889d06f23b847b488a71112065e27881968fe33e6c44c87e9113a22bc21a837306ee22cc94985b50fe2212c43288a70792398a432c8af0b6a1a9c3f4889d086a02fc1bb884b114e19141e484f71f5e3a7c3b2914d0f6a227c24786668fe322641b983771d2e39ac1e483e10fe2229a425c50508311fc62828eb08ea722ac260865b1145037e3d786e901bd1be60d9880c8d8717741ba837701a6107a263c1a9034606320d0cf6b098e068232dc62f235d131e26384cb103913462ea84168833057482841a189a206840ad815d111e235c20c87530cb623643619003113e17045fb46c38cb6236420c8f9b25261d4a32dc41909a2057446b815b111e196c44f833911ba21ec19388648cb713440d5865b0fe210643a9815d11ae056c4478649029e1b0c37c88dc8ea70dcc1bb87c711711be62d786b103760dd41bb85c11172236c278844104fe409c7978f971191196e20c84d102ba235c0ad888f0c9206ac0a7837306ea0ddc45c84f10f8e16bc32d889f037a1ac436188dd0b82236c21e90271192107c2e385dd1e5e09d442546c3864a21ea32dc6c30d724a4a32bc1bd064a423228cc2751f291066268815d11ae056c44781ab029e146446c8419113e195c05a87f08caf1ac40de86490cae232421990271171195e1ba8377083e17742ea884b11b61b5445c4419a00a13440d5851911b2057446b837506ee195c20c88c91d2622e232bc8db09a206ac05a87f10a3223640ad888f02ba235c1ba83771172116436a86568a3302d4268809f02b6223c0d587f11ea6227c32d84210a321d4c40a465b8cb60dd41bb8fb31fde106446e88db11920c946be4519829e06e40ad888f067e06ac32d815d11ae146404f86f904fe3dac46d465b86ea0ddc05e80bf0cb52fde2d788dd11724a4c27b8fa7251623224e5c4c3139618bc46a475386ea0de409a81370ea5272e26191af11a91346268886490f70dcc1bb84f318f638cc71f83e511711d4e43d908f11a9196e46486579da2212a268c65711ba009c00a84d10652227c0e081310319134626890a111b1134632b88dd20a2235c2798e4d004e00541bb8379055e04c42684657a0a2235c2ad8027002a196c43d82951df6223c144881502620b7c0c681c10386227c46c83230e9a41e432b465b86ea0de484788d5004e005440a8131031a070c26188d889a3336c67084d119bd0a8621e85b51e5d020e150904d01021aec0418f8c8b1313344ed42a1a09a015415084d9018e0202150c2a10101106e9568a4085ab09fc51842a180aa49ec8d49263209a0b5420d83711dba) (ReplayFast.packedGroup 6 0x234a3aec27f247909ae2a881cd064209ac44691db048e027c2d790248ea714441b18551119e1bdc419871711da172428e81cf039607348d390b304c61fe436a86990d2a02e40d581a520de0c7c44088910e6a424445447358682073c0e581cd04fe1abc0dc8d731aae349415bc2ff056b0c0415a82b71e151c5e0e581cd1d951bde1b181cb039a3b2c1b18551234e1c5c37b86d50ffa10cc46846f7839e0d8c8598695039a072c13181ab063e1a6483791a703f6004c7c58f350dee09f43f287e30fc20a2426b46f7839e1ff44498885103e1bdc438471786c6469c0fd85110396073400988ed0ff209f436a8f8b1e691bee454880b0986228237cc0bf213d1bde144806b17d11b5628883630aa21bdc36a87f88def14441b18551089210d446746e583da3e5436ac4310fd9138e0da82ed0a190c660dc86af09c509ae0e781cd062e0c640d5869504d51a0e42f8873064a217233dcfb10a0a1a247b2466b8c8e13dc1e48fbe86c306e41b0464f864a48fa213c42708821fb22a8c0d30bba09aa288c363234e42cc0e5904f039a3b2c13181a50d1a426a209c5af16410d8e2a8841310a20d8c2768f6a88270d8c27685510826211427e84f110b2213c35a85c10c9e19ea209c36306761b9442c43638d8620fc2a8836310821444190833b10b220ec35586f70cd61f740df80b508262c8442385af1aa221143e58fa70e96213c3a690ad10a119ae37b864706c6210435586d50e861ed433586191092428c428844523151446361883f0aa20d8c42081cd0d021f740dc851110a21ac4422843f0a561e043da82470b5e17046a888588a23002c4228363108215742a585590aa6004c7b5850f0a221414424838910b2213c7d6832508760df47178e2d08960f24423455190aa154437d883f06762114341883b0df20d8c42083230e2e1444428843d23151c5e0e787159c9a0a7c6ee46838aa21a0c2a8833b108a13b4278884f0c9e1e2237dc1cf039a0cc47bc45518aa21be641d86f786c6210417488048aa32164361883f0c8e0d8c420832510aa1abc41d85510dee1d0c3da92970486060405a88450fba16d413f8669055e330237bc85910760d8c42090b903721f7405a92968aa30d8c42081cd0aa21bdc85c45518aa21b0c41f864706c6210419286af0e861ed4334866d0c32212485186e510a11bde0dc87dd016a0912372c4fd10891b561b1884121062012361c1cf039a0cbc20046839f362142340c0b523b519de0e68eee8aa316d442242d385e6073c0e582d305a21a2c79943638aa20d8c41f883b064e0ce442c4667a52a091a2a8c363107e073c00d801310761d543ee855105e60bdc41e880500f22094144806b066a2f822a8c83b039e0cd442b42bf8d060afa1b1c1cf039a0d8a0b3c1670aa119960e1850f0315196e17b80808cb3460c8a54609959a11244a045fb905e20dc2da88388bd718b42c7407d807e01f21a9c6ab0e2a0d4a2e6d22117e618246144583853e40da2bfc48f08fe39ba2adc48b091211ec73945578baa48622a8c1cf039a196418f45498fc61f9c3f088010fca42d43f945338f822442290cc571b220ff46d945199c8e362c4ae891a8837433c944841a8a1b1abc38b4507a4e24a02271cfcf23e9136e0dd845188923cda20cccc723d6430a20bc2f7043d102635d8f86871b2edc5de83a517690de68cf906d076234f21bbc7350e010dd61de8d6885af18c416b4373837e02d46a74363865a1002005c65b00150d862e484da8017002c2838361214223821b0c00b21421462005c65b001613041b0865b0a32002a1b0c65b09c6002e005855b0a92155c2a8881703063dcc26588d48533032420f401d8d56427a005c2990016007428c42998982002a0bcc3bf1cad028e1c68fd8804f0934124832b0475008e35782750be10076271800b8cb60dd420c800a802b0f94721400b801613b4011850f11d2238445e886908a20ca420b88cb084a0a648c5400b8812196c00a8375117a143c470802311d213b42ad85490aae0dcc2a8837910d2128c0bc881700160ca420b8f2b084a232a005c55b004e00741b9855106ee002c051884d06c21afc1b1887f052a07e417b883103ba34b469783e5189511461b480a286eb23542ad85490aae154426588168047156c2a485570aa2144c7cd8520802b138c1ba8027003a008c00a88c10986204a1bac40909c60dd428685330986143420483751012156c0138451052a0d8405183291045114615684508a6723cc43783290016028c4298361059607048489003110620743fd883511de06cc220806b0dc9143627185130a65138e28784c5097a20521bac4e30a1a0f941ba45338a6623644e588148a6712ec25f881c8a43235447084c9102d0dd61b9837506f238c42548e2a8a33131440e44178d8621341ba8377082e1fd46f691dd11ca108428c44178d86213413981ed1f2a239421084168a1b0dd41bc8c77095231e2283c4c10ab615242ab8551099a205a271c37506ee0de471c84a91c79102632d840908322354262881489af082c0fe8bb089a31914355866a88a30dd41bc8e0b095237ca20cc1851ee510261b98379030a24aa201c63105a510060ad8316872715cc5ce42cb8d7e3d2a108c63123010686349867681bf34dc10840a38ea6037c459840301be22cc20c80df11660b2c05188a70726))) (q (q (ReplayFast.packedGroup 6 0x103620692b487db10841f64511807244ba285c1b9141d13a6137924c86af18cc1ab44db837a4a0a236c1b923e911463158fe6880f1ac48d844018016093c0508f7e871f153c8d643578a9e11b219cc51b0e650c7e2c3869e856f1bdc4584253840201e45e040a7871e1a04053833904a60ad605082b504e609dc45642b5a3ee0282129c1cd048e16bc12282b7014e02840e58d551a42095412987fd0fce1fac15a9227084210f4180cfb30ff10ad605381bd1f361fe2129c0a704a606ec0dc851084a7072c15b8d21039a35542008b77013e029c12982b50d5a1abc28842b5814e22b43588f9b11d9094e0508253063e0c0412a82ff056e029c1a182b5080e22b44428fcd06ae10847d988ec880f029c05084511dfe10842208fb3117d0c7e0e68247039e07340538f7911161a043f282b7014216bc2e088930672172c13b84412482221a15bc681056d0c1e064870e860b142c93942b7871e029c19c80a71f36136c050824f056e0c8c43687e110e2281c0de84490b960c1490982db063e216c1718806856f0adc26d81cf039a029c7bc80a10fca224c42e889104e606e42e58449060a484c16e8306856f136c0e781cd014e3de4050824f0a66101c3f2889310ba22440dc85cb056e11241829212880f136c05081cd064621b43f08871080e13a226dc1cd014e02843f388ad23b6091c04f85af1f3622a435684da8a233e6c45444e9837a476c123809f0a211036050826d04e222b215cc71f0e3a067c15c8686880f1ab4438438f8cee029a1abc51701420d0c0e781cb0d623e643a48741033e0d5c3c84307880621d2182c7470f561d2437480a1039a48442068fd08453190c322864722d1036e1828229060d029e05380db071e101c43991db01421b0c05a889510020c8c13986d51b19101e2a486c3080e0ca43414407a3b613a405a86c30d560b6c0e682470b5e027c33386d50e2e191c33487cb0e96101c3df4717a3b602d436180a10fca09cc6c646d5853e1002333c0a110ba1f8443180bd04e606e48098feb084210fc435913710d919063608f24880f06e40da80b50fb1036e053854901b6101c36188868807073c0e58402880f15240e781cb080e21dc201c2f50805101e2a484010512217a200c0a1039e072c0e68d591ada094469540db8a9222c43618407110d029e2a4840101b6199c4588887014e101e193885e814f476c2a4882d078e0284127801b03961b54138826f115a1f9c6f6889b03fa082c5d980a70c8234e42038d3a8dab152441681cb148d199e34086d5080215240508343049e073c0e581cd107220ac33386ab0d0226343ed8d2116ee35546b680bd0372193c12a82ff0e921d040cf90b702660ae431382d91051104e26188e681b7100406d84130a9220b434086d5839618a2209c1cb0826199c3408629a4862eba209c5490daa07348ed82471b06441c87692950a0a4a2a1abc6272385036e200854901b6104c36a835711e20c94448435788260d5c31484fd112a0c8c4394629918a0c9444543578826073434082450d6206f4050809f06ae0c9431490290fc90d5e0508801118a02f41ab466790720c9441544138a92073441688b111521aa437b8245014202d4209826f0fcd036e2a480a101b620b445888a90dee199c13791db016a1f9a37bc4fd112d199e2a488b10d52073412284138142027c05a88970fce02f40dd8357887e41d429540db81b623c48ed809f0d62028405a88c5100210fc7e640db8a921b5405081cb0d560d5c3a487430dd21ed4333841323b6027c05a86f70ff202f40dc80db0402348237bc0a1004a006c0108013037a13f43f580bd01b601ac4094413882620ca36ac0a1049e09b4340898c86af0d5c7cc92148ccf1aac20081cd0cce4494336466781420734323882b112209b47ca82450c5302d4445843f0fc916063a48769201110060e781cd080115463e190688a9307344f686668a2316bc22844e9839a199a1afc2f706bd12de0e0901c882713f4417440d8b5e48ca205c7691fb108a6114858086c7027c20940a186c6072c0e6914b01410c7e0e781cb08050ade17383231055065e0e58bae827312ac3f940a181420d8c2a885110e2e1162050c3630ea602848d386d50ec210cc38b87fc81431d4c37b8363014215440e781cb039a469c8598ecb04c61f6c34c85c70d2a1ff405c81ab034a06b4837831f21221ab43f381bd0fca1f8c28b8139032e0cec40087e10a920b748c584f309f61fbc83987f6832f0d040e781cb039a376c6b082b71a7504e63f387e50fda0734190832523b6091c40091070fd645f40cb87f6814304e437b836321661a34050909910590bf625b887c81430d8c3a98139014209ae266880a814307340e580a104c504e63a9851706c615440e581cd04d604e417e875d2166098c34c85c7017241bc39a887885fb0d8c3a9826b027209fc0e781cd1ae60bf46ab41398d6215440e687610e2e04e4190832511ea476c12390b3220e230c2e3917d032e23aa09cc0bf0376072c0e690b304c61a642e38695035606b4837888502720b8c40f41398d620cf43a6918b0e9213b43b4840d08160e2c1e384b709d2238c475862902723be2135c3630ea609ac0e781cb039a42cc76582630d2a471444947618aa2072c0e68ecb11a109ae2a881cf04fe09ac7ca875d111a059c46684f31df6) (ReplayFast.packedGroup 6 0x22e0dd80e0805b193c27e841310410086016808d011600840714139a0ca2f2a06dcd1d053e34a2010c421004214d444d402180421084012801b002610a429a8c8881170234045802d01b602340508273005a1084053855d004a152c00980e323f244dc7f78389027211d40c28484827322dc21488c681c7038c45a8433117d038e214843f119d036e4688429118502363f0808d0396105c04680a701b60cac3f240db81b60b4c3f140db8fb602840e7801b0396004c0ee82891a3a01e426b408d8fda022c3fe802d01b61fe436087e10d861f943f3808d10021fb404587fd005a10842a58559002647e483f87ef07121fac3fb86191cca3cc206dc4250fd502363f6802d08421fac2128300811700b421387eb086a22d2016c0a7064202840468139056e09dc04582290059022e0dd80bd04ee1ab42e5876b0ec61bac3d380e3078a17c2016c08d005a0adc0b381391f26400404580a1017a09dc06d871907621f4a06dc4d309aa06ec05080bd04ee0e2c35685170142172c1a181cf03960eb42f88eed0f5e1e9c31384ab20ee1c6c099825b05760b6417e408b856e023401681671f2604e405082770d5a172c045871f0f5e3d4483385f10ac6036c1f383eb2021059e0b380a681170284053808b02cf234c19b889a811706ec05e82770dd2022c07140dba1c23bac3cc402d811a04e435685170142172c0538321068600b43f680db04ea1b947cc81bd244e13ec279865f0e921d043f787f70f221da43138fd9071612ac84487f281b720143f3402d827202340b381bb0d5a028401680bd04ee172c2f787af0dd2038c3b484e501170ebc800402d814209dc2e581bb054202f435684e5079a3e940508277017a172c0dd82a1079a1c7c12d8f510b6216cc35685170396022c3b586eb01c603840318207009600b411087d681170eb4800402d8e7a029c19080a1068600b41038beb21a6191c36e87930116036a1e6c5b103761e1c3748769213a038c070802d1f2602241e644e5814e0cd444d446b84ee06ec05e87490dd20f1407142299f321d243a386e90f561de41e280228273028404685cb014e0c8415b8277017a20141148139115108a6402866b011a0adc11480a1017a09dc2e580a70642234c45888c50d5e49047e5923f07d61602114c559011a00841eb80a7100a028415b82770b960c84012801b002608a464487a90cf62292201c0a104ee172c053832110e6217c43185b524810d8e8518130856f023405382b70676200215bc5e1100a0ad43f380a10b961f8415b87470f5648442da87ea856f420c3ec4229814202f413b85cb014e0c8409c419999860a7c6584167814e023419080a104ee02f42e58139a4820d8c7e540a38396105a046c0a7066a06642a980a70642028404687ed0ff21f9c28e85cf0d623e647ca87490e8213b43b490091fb20f1c335880109f613cc3f787f702ba059c27287e508d604e485b408d814e02340518229067623c2114c0a704520cec46942298142029c1908f990e921ba43bc8769056d028e053833b1161023611480a3011a21dc0e581cf199a1bea046c6a9014e0c840508f991f2a3f343a4874109fa13cc37487690e361de445a802d014240245ca808d1dee4382051c0a7064202840e781cb1152233c44086ab199a48fc46f87490ed2028a114c0a70642028411488a9119e1aac91f87490e821ba438d877909d2018c41982b983960882114c0a1014e0c841148f991f2a1d2427e86e90ed21de445a82b7875e3f62114c0a7113608a41978886845302842e782290d5206ec28b80bd0686073c0e581cd056e20b40ee84e91a36347417f82b8856f1aa40dd865d08060adc295440383961e1437391911dbd06662a980a7064202840e58805033209cc31488a9065e0cec0dd88871162217c32386a9080621dc144821f05b6202c09a82b72335066605380a10ff21f9c136832f06761f6c3f288010fc2191c0cc84030fc50666053832101420b7414481990e99201619a80a68cd70cec05346298142093c137898c8aa7029c2a580130cd61b042a987eb0fc21d6c8aa81cf198e0df479287ee8aa7029c19a801b0396004c2a99201039618a44164553814209cc00d854b0aa6004c3ad839b1b1d19ae2ac8021014e0cec19a83d7065e1ff446888c3112623d415a88ad0afe1d2439f867b0cd623aa3fdc0a706764a5a3fac05d16791fc627e925e8fd339041f38e4a8fbf1d740c547dd81a200a23e5c0b701621a0238cc44903761c62319c4b120aa18cc14a425d8b9e09723e0c6a70b6a41a23c0c2a303a50a8627e82a08eff0cec0c8477b808a1dde086849b026116162c290d48017002c53747738016414a39dc00b0e75058600581608ecf002c9464761801649123aec00b203d1d4e005924a8e6b002c7ed473380163f52350c00b0d41057e005815e82b3002c0ac471d80163fe238bc00b2149176600585d88e1f002c79346f7801640d236ac00b1fa51a7e0058d228cff002c33f468780163cea325c00b0c951a0e0058ee28d03002c772467780163b62014c00b0051157e005855e8b4b0c9c82c42bf8e8a1d043978737057d10462ff84110b4a3d12209c41311e1199e01b85838c0a160a327c025003600840098813098622ea2c3c1cf0396444a1c7c547071d0c6613f83188aff1aac3274549891615fa011c5cb0045)) (q (ReplayFast.packedGroup 6 0x93241ec7171ecd20ee35d914f0bf920de01a91148e6b46dc39a483584b608aa418c11303610b864e782e1138109661aa826d04b1206e061823a804b009431e4471852211c4149415f8d563fa204cc15f013100968118025106e206c262926111bd12e64eb84c51659113e2628b4a880713145b140258d6a009215cd0ef044109ae34084b4804b1aec01280a71075051603b86770d02045425c402d87d6100a012c831004a0ae441b402590620bdc16d8075106a1084227883704d64704190852723160094693802c804b009493081449077096c31c483784b620da35ac5c10d6a20e68a785f68133026411d48378d7618e237ec6fd1eed20d635d85f90bfa193495c8178906327b417c44c1898213344f0482f81e603ac0d845238a4611aa33dc1190cf5104e1f18412905b1d4c7f3482b8c1a07d2414c30d0ab9209e60183ad17f52096053818f032200f43ae482386921a0c01481b102260b62410c3c517a51ff63fe8a308dcb294c4ce84c314b5145626986e48753083c5fa41799d0a33bc1d4817888c3118428a481f868e06c240ec7d517a1206608481150945205e1ee8c92902b28ec51f48139b122f3c1de8d80901b18bc0a2480b877e3662404cc51015635da3fcc0ed0ff1201615282a71a15200e4cc84c1132d200606991d108ba41f23fec991098628ba3fcc0e7021219da3fbc48d1a251fd635e8f708cab098410e4485868e11ac24286548fe71d4c31c46d38982274a2acd1a5044106be2ac86d2834f069c0d780f48fdf0f1486141f18c1a07c23f6c1bf03151fae2a2875a8c6b005c31a47e79e4a11623f2c54f0da51f8e2618a1a8fc3097c16c47db933a133452d406b9e4601aa37bc59f0cab19542af4635801a1bda291c5230c6a157a3ecc93b11f60b8c49b44ef964a2c9c26189d0884f109c26484bf16590c0618084ef09e625fa3ebc1b712011f4e4b9843112f51ede08a86d28f5f33d468147a79876311c1f18c3e891b1244249848d1cf11e662c2839a874f1e646798ba9074e33ea3ccc799077a0e945d1479997420ec4674479382d6161a3c8c62f08d51dae9068763878a0eb45c547339e72251a38fc4e902ee05ac37246718cde19c423547198cee1c5c04e470f972e04a21bacbc30e1e0dd45e2470f874a0e9c5e346fb8bfe0f6a0fbc58b03ed1bde00c87608dd706ac0d2818c8dcf05f40b881b08c13182456744d980aa359c26c46e5828a06c232fc65f1c911b3e08580288d870eb462a46b182c2139a07cc1a7035e03e2351c59722211a3e11f809c8cff24c413689608cf70abc66445958ae200dc2ca466b806a35120a0c62f0281197e1578cdc8a2f145c14a464f84320d62201c089080516b67338fa30b590ede29e859287430e8468783b68c9b3d042ba8fd68c670b7c8064239a4ce48e20b1c23902c63fc2314c5f10416083461746278612399a306c05b00ae06c2305c1170c261bc22fdc099036117c66e7821317bd17be3ae81b08ba31a3c3fa45858d1e16122d9c68f218916c634792b08b0f1a3c64045818d1e49d22b7c68f250d04ee347813a8abb1a3c40c45598d1e182a2a9c68f1ac5146e347925a818b1a3c06245178d1e1832274c68f20f51396347908089af1a3c38741158d1e045226ac68f0ded134e3478f1489771a3c64b44ab8d1e19fa242c68f0ba10426347810888d71a3c35141b18d1e06c2107c2db041e450c90e44298d1e182c8a8442793ae12ec4e94417882e109c52584c31491109e2649228882f26544cb84bb1331104e78c8f0e88073c4401a90da879b23f416e89008147028c5ab43438ade1edc8c3430192f213ec4c242ff962e13cc58e42fd948613cc51e42d3843637da15dc9e909e6278a15bc0211589096e316862b0d321ccc858425587060e040068f1284a713f43e841cb89e2497a071c2af19a1028e219843516d1023627e918a80f309cc13c8a0c80d718cc09e84b280432afc56084f715a9006e0538335011a19ac43980210142096c13781fb014e0c840e5885f03721aac91f87490e821b0c42e801b05660be468f401b811a19ac43980210142096c13780bd03f60d0c0e7801b0396004c42d8ccd10ce146c05180e304aa42dc31382d90266067c03c880705fe01ac5e540e38042028412d826f03f6006c0e6801304a5028e0e581cf10b63334433851b014202f41a181cd1a36347417f86cf0266161a010c08d004219ac439402181c60084050825b04e60234051885e856b0adc0534021811a00843f042078e8e1eac35385cb089211ac2f84021811a218c21d8021011a006c009807b100e01b45eb40218042108412d82b508960234053832110da218c10382b7866a217a15ac08d10e2197404680a7066a100a12dc08d0fc1038e413808da406490c04686bb004217540e58baf01c508a61ff8d9a840f10fc0eec4fd1f29038636e90d281b71d5c344912c811b02343ec87fd0142073c012801b0396004c90187db00f209c407080db03ba1f8c3268ccd02621fcc85184c30ff1065e6b9829f1b7d059e628829f18c5036e0e781cb01b5023604682b50036004c03d81cb01c2065c0368221100503860e78138811b029c19b801b0026023403c80a103962ebc41b8277088e0382071c8030bfa112c266883281c31f6c05088370b96029c19085fb24820cd4416408d8036004c17b807b237d) (ReplayFast.packedGroup 6 0x57443a824481cb453c6fb402781ca0204125915b007e394c7a790bf0a8a453c6fb80268497039417283870a8e18f405c908b00a23b5c8ad922f010200fc7298f4f04960be2172c63d017203947a7808121161c44079804f00a23b5c8ad922f007e394c34e82f909a618c4125884b0c2605cc25040e585ca0fec3628345010202e476b844d01ca03cc07581430106214472d842b246218e425d862b0c5e1edc495924f074628621fdc2e50c7a0f4617c86bd10850e3e13d921a85cb0b94175c63d253a0be2172c0e50102050c04188511cb64154213420985f2082469b888905d648aa072d0a301c90826444820905c90396072863c86db05741b640e581ca1afc04080b901d6050c041885122b63b5c2298757229e0e3a1d1cd4107720e8c0fe8d4281bf037c95940e590a2050c041808105f241548ad8ed701ca22121c7c3d1083d0db628487ec85d70bac51143518f4e1ebc1f583fd19d50d0e4a388fb0986250a173cad91376130c5694143a2b6050a0b6c2e7071d050e31e814301720204079803d00fe05b41a284d3062305ac94f416d82863b5c05c808101d603cc01e807f00a21394098922f05f218c48ac83511ad6399c0b68547217e127a0a1c63d028642fc2a28ed71e9e00fc8a787610622009c17c4311828602e485f908b00a2151c76b922f007e394c7a7824b01010c3e89d855517cd050e64a830f028602e44288d8f110213bc55e8a3906da2d1a187c63d061e0be435f86390f1e363a187c631010202e44288fe70c72443435e8453061e453c64a80eb083e01541ce83431df9092e07980eb069218c4425882f22be0a5c188824a871f26cc1768ab2861f22046c7414387f63b5c0a180e509de0c3a072c4a3094a039426e8bbe861f0c3c1c78890828718f425183fb0172020407980eb0eae1afc17c90550286220427284ef1cce0c3a1fdc4790102128c2d0834383fe399c426834307724522089c113021e207c149425984b232cc1578d7e84530fec62982291b2d0fee2bc83f907f631822bccdc907fa31721e8c0e5094615541e884768a43141485044ef89de1482138cdbb075a367a06fc0df04f609c452f44bf853e380a1efc8f713350b9e17582e7139d02e605c80811136125c85f854507be32ba21fc32b21f910ae1a285170522224c14a44259482110c51f43dfa29e499a1b6c59111190d461a4886e861f32541a1428f8522437a12ed26f087e10f44904259854a0a9c66142579592497439941ff837e18da06fcab904da299a05cc08124d202043aa889d171a02e4428808111362274124824d1f7646ec24b8d2723ba2a2406f8fb90a9a3d9c197881a81f342a412240df953a0f7c21287fd0dca48ac79587e2817302043aa808111362274124824d1f760c841138b21111646ec24b8d2723ba00fc07c80d710a2205412b80df03fe10ac31882d9051e2c7c34d883f052e06d441e801f06a23d9c8eb830f0e8202e4352871b04b22e5444f4257892e21447dc857903b6222c12b8dbb18b2367c6de8dab006a0db42b18597005a1dbc36e86e30f1a1e8c2dc86171b7d095e25f8b1f0d3606d41a887410e3620f412b825d113f172c59f483d950a130c543428f85b20a3c41e489d9e9e226e405808302f122662c18d72901722644058d9291330ecc170c3b91b75037e17c82e101be28dc6bd48979ae20a7c6da43dfa33a24cc1ef8c4c912b225450f891304ee281244ac89504de09f45334895929209c449248939fea177a448c83f052d223e65e82af1b7d189e31384a2911b32fc1578dce8cf70d2431885b086870d0c0ccc67b0331222e446888f11163182447c3f707ba315a446cc591b560fac6de488b87be36ca444c8891c460e8c7124889875a0ee470f4877807221da443cc4b015634ca442c179229e03ac84348838d0a3fb2440c40f21e242ea43fc6bd0c710c6e8e6831a89df13bc8078c6090fb114400548618b8620b2277c3e309dd109654e8a37163e21842128a8e89df0fac6294427884e13ba227c4c1089e279225fc69b163e0bb451b442788f2109c20b827b097e27e450044bf897e2db2187c46b1bee0c3a436c27d10d913be7ae84ef04f6105a43dd043141521e63338e1290ef00d401b8c3a90eb114c60b904f23ae107a24accbd092a36fa1a1c34307722132439c453083e0c6e60b831b21f921be0df84d485c30b84512440d90ce1032435c86b191d21b613d896090d7123c2458d96868736646e78d750c0a0d0a0f7c1ef0e39218e2aa91de8f7b32fc14e8d748da31ef436890e08347068c0c443b78aca0eda103c27f040d21660da88628ecf029c3b341d1841607423e0c4f70f811dce85987728e77151439d469f8d5e21621c7c555071d176643385d882c7219c34f40cb8196058a434c4351f25219e8d3801a90cb137424c854507b2007c2a384748b43168407248638b964a8a0e8c03103a1218613d8a7690bf009472f46df804a1b7a42ec27f248121662c8923690ab28ac4c982e9142d214e7c28a088fef12243fb448d891a33c23fbc48f0fed21460128080909f36741578cb6909b36746b78667196d20164028cd485c33c7c170484ba2b2208a423c84713ae2adc1758a3090930b9c17589da908f211c17482e71331211e4dc82ed143921165a284cd13bd009635d8025108718c431c4841849208ec41fc2490612))))) (q (q (q (ReplayFast.packedGroup 6 0xb84886929507360e74226840f0d2200541a284a302b2372c417434581e603ac94a80ef00ee056437e868f0d0d005606f80e505ea03cc170886301d61a4429c82f700aa44341cd840f089a0e7494a80ef084201dc0fd80d70b5e15bc2f7810903521a0425680db0e3208dc24f84610b4617142b08313068a00540548c64868b177c21243138ab613344db89bd135e195c4d841f38626037c17080e504360bdc17a805500f600f4008878f0c721af4886886307360a5482785f321e6281c0f9431381be1e3c43f845c8597181414f82ca85c3453c29180df01ca086c17081790bd603bc3fd887c85c31acc18942cb8c3a074a0f9c2e11b2507c610d8026838b01544a840dfa41e037c1d9419384ea298a06fc1f301ae037c1a2834d0d72071416582f705e6090c11f9153228e3c840c9852503e22ebc88691c906ea10541bc40df83e6037c12181a7228e0e9c1a481c7108644342a983d086930e9c06f81f307be08fc121836306910f7e1ef8220882b15cc2b3917f18190f7e17a8243228e454c0d3823f06c6443406281f8874f0cec06fc1f3016a037a1c6c7e31631037e0f983a707be0e340e3844d108603d488680df239210521c6c3a7071a0d221efc245014e0f7a20ac71523b10f7e2e185a310590e9e40f81f3071a451c0d3910d037e154a1c6c37303e50de65c481d50e061c94140825106f20e321b1c0c71e861b7a039c03100e50d6e0b190ee86970eec73041f387660d2c121864b0cf21764907876b06c614cc1a2832b06b60d741798415241e14cc1798895221a07cc30f8baf053e0f7c3ab8be3098a036448e43638cf21764907864b04420bd417b8a0708ba44340fc861f001a00641578363074d176633c834b066a206c2ec4679a0e20d2a325c01b0b8616f4425845c8bb314cc907434b869622147a9920f2146443c265892e873329fc49a41639e86058a1a5c3b3110a0d2c7a983d0819f474406780d30731148e00d83648a0716f4416434b910a140c1a5886308ae3d0c2ee80d3048208c42ec902f1eae1c9c35e87908a070d2c00d85c30b7a1adc22b904f0bba07ac32586790a46140c393416382c6359c2a19172910b11741d946119256281c30842019a5208045ef4881866a49ca43ad18321f921be5d782c323560662430c40104c50986130871c85e325ec4c484f513050ae617882b890a70614850485184fe2c4a426c5a30489212e35e87f29087071c6a7483d84ce115c0d28ef09063413c6fb8456903f029c1b2481b8442205617a90ee90072adc13f8ad885df04bc17747fd81621fde05b80288fc72a1c13a8b508fbb2a7c5b841639e86359c0b1923b04c51dfe289877e8f9f06ac0c4c1a50311154e11082f50aa51ebe23d8d948f4f453c13247a3a31a36ec1098bd68f1b453c20082668ec3371c1098bd887670ecc3b083b90edf0f146054761876639a41dd8c208bbf13341f2d22d06460ca44e6401598ca177c1f28015053e3762309c613093d033606687dc8e67474c22b4715855a187a372c5cb1f85005600a8c7e8d371a6c8f043b387820ecc1df8c0c8dc70aac1568cf68d8b003c868409d813a1a02308c941156a298c56781b90d89177e6eb829f1c6d16ce82b8edb0c22406a2adcab7154e29944dc885915b10b6634182d88a9315cc2b885671cf9105614885b3052602e420a85de8867156c2a4442588661094194832316191b764d789bd064a26c2219c433156d15262a48e7908fa3af2369caf316de27ec42c8a9a8d8b172c7ba469d80422b6a32fc65f0e291a6e15691e28cbf0ab414d8e108227044c14a440d881a197a312c3e507fa3a8230fd165244a39641d88e7c8c2f28fc9578a388c1b246421b8445147d17ee04a85fa8b73009400d8834879b0f343ec4397872e0e642a691328b570094429458f94620ca452d431b81360c6a21bc43b086e247a242c58f0909168650a8a27064e28d225cc4b9099a1b4a2bcc0b701621cd21bbc3fd17a10bbe096871c83af0bbc1bb81d6895f12bc3db453981720a52275c3c518111156012845489cb200c26684c514a1135630686d48977189429c861e896706d490944b19dfa3b7425884b30b1645ba246d205163910ce557832515b510c61918329160d10ae3fb848c884f0ecc6ea442595f20c9c59b440d855a47c21face6707210fb63e783ed07ea39dc1fb8c8487f7256c21a8b1084db09b41fd8989086a2d7a1fdc431089225da1d1cc6f19550e3e736829f1bc90e1e5898b4906522af2185c2c5061606c21b2c5bd10c1068e0d481a2847305fc0b981b0804f1a4401340e58d3a009e11c8027010203b48d4805101ce039435f82e506c909c6212843716b90396013808101de49a4012803b1ca603941a44239804e02040779269004e46a402a808101de009401d914f0472108c13843498b56050a188c68d0c6905860b084ea85cb05ec0b781b085af0d2405c905e84db262c5b8843316c1050e915838f135209b44ec40b9821e20c2013c143068a009c05c8081245e456c76b80f306221352104c1090261050e01381430172214420682091e9e02048ad8ed701e61c440b5824b8d221352104c209004e00f476b83628413092c013803d1ca601fc02882d70102050c041885101ca0822125c1430106009c01e807f00a202e404080eb01e613944288e5322b60be41a4882f02d6) (q (ReplayFast.packedGroup 6 0x30e2c0864d0186160406280a701d2009400a8415048a168c2c585c481d303a407881690212135411040c5818616040c082f5047e451c8a982210cf203122c0c1bf016a160405a824d10a6030a0dbc1b7137206d455b46b9866a093207dc1c70192113407d46b7a5221d6a326c0250c9a005220ac5750029037e24c83888187037c0618025002a10542c5c5bd0aea029c4164415804a105400a41b7836e06f44d840df818608fc1108243228e454c33c82f5018b00940628f6f03f2162c06f4679a29e3e722cdc7ef0b3517ae2f583ad1041030e05a80c28aa71794142454d9572462c56c40c3a28e06fc8558373018619e42a685528d3b1f7459b41e58afa0792347cb8501562fc2344cacf15a216d455e46879f2a2aca33cc1ff1f79069618481a488f711ec2458eac8ce72b9490f45858b0a0e720c9cab503262b3a071c0e31c2e0a7468c467185564332337c3f90725195e612829f17d1192e93484228c4b18941f58e608c3f00541244581804a160407b40618586018230eca6915ba09d455d45eb97b60ebc6d245df8bbe18041d785ea8c233b2414f8e128bb31764650460197de30ba2f5ce8f053e37ba2efc3ad078a2f9414f8c188bb33b0c0168e9c8b1f3b1414f8e0c8b0f20fc88c88408b03472c07a456f875a0f1460981df1715159641383c50a2f0ebc71d44db89b6145a2afc4db0abe06cc4b0448d94b228fc2da8a5a886310c4246455f89b6145c4eb4559903a1f540fe8bb480d741540354551959626d217fc1e7209d0ade17f84fd056d152664e82af1881145e0dd87d683e707cc28b4541963225b41398a86895712ac49e402180421a7219bc5c1066d14e67ad8dc2813b02746934337866e03e2291c7530c7d140e4e789e7097309fc48144af8c8e191458042b785fe13c45994021856e00842788ad685cf163c50e412d825a0b9a255cab304e6298224aca1314420c9450a44779d06307c1d88eae840b0814895430582ba0c121c0c689070107fe05a81fe88eb219c39d4461839e1b3a1fdc01b004a230a1e3c5650c010e0634a882881473d6405187d2813b06a40d6809c81471124051418f8eba063a1abc12f025a00a20abc18d02ae057423b4349a3f63e221a1c1e722cd0cc613b895285cf1a44255429789e227fa147cac515660c945564267958624f413f8ab2834b02e4148419587f62c6a0afc575070a1dfa0a0c3bf0782300a07cc015051e050407c86bd0aea485c88690bf0eb619ec00682f903f2088207cc141002a03e411f828f1e8615d48f4883c82830054147814102be005422e8575217e43cc1ef415f8a660bd42ba910d217e15643ad4141832a03e41478141047e090c00a857523d2099c0d581a50315050607c823f1e863b5422d824f002a0a3c93f8321032a15d42d782db09da485c519910d10c61d6c1a4859f0a8200441978141052e12e422790df2316057c56d428f803600542ba85bd109600542ba875b002203e41218195217e3b3433983310cba117487982e7078e14cc50382f5051d0b9e879845d002a15d43ad800f003616f43a9838101f219bc33983310d6608fc0ca824f1e8616046a9855f06923d0c1ab84a11cce437c25c834304fe0b9a0afc46104fe06e4584815e88c3251449c8f31127d117e4b88b1d04fe2d52212cb81055e2e4a1e3c3c7197a36fc7338571111e1d646db44159e82213490b40f9802a3d0400a857501f215d400d8502878f36fc1e3889880fb014c03e43df9b760f145eb43c7892a36e21b1c037006a31021a4c4591daa355c65e8dbf1e8e36aa189c92325522972180cfb5002909860f4826085e307a438e42e186020bc215ac29f1ae90656117801481bf19c48864015802a009c06f40a98de2153c3864015815200540bc40a985ee0bd41b1832f05c202a443182928153037c1ef8363064203cc077807500ee10841a4801505c216bc16d80a9083206540ac87df10c61a4427680eb01e6108441782b50ab621fc85184af12562ad45318aa5159e21644da42b5a316378a0cac0a1056a201c42d885910e102a634880df05c200541a483df06c60c8411f832f030a05ac18980eb01e603bc03a84210a920b6c084856f0b0e20bc851862f21121d5c09992771b1e1a9494a845f00ee035c0fd85af0e320f1c054819506eb273c2668b18832b065453d8af916622b8c59b82890c8e1cac27b8550832b13341ba89c7137e275427e85a50c8e065439e40a9882a02a43f18153099a0aea20ac4150da61f7427b86451f51105604684cd06e90c4e07580f3084216bc03a86910ade161c851862f21120c4a1b1c0df07be03ac07980ef00ea01dc1a4801505c20914412876710c60d8c00f8237052e10521b1c0a706c619da20ac6c50a1e453c43943df81be196c1a480df002a0b8416d839b07be0bd420a832f052210645038d8e882b10842d7845d214649e44318475052a0e4430843df81be0e6c01e8131214611721d3c17702d6134a1a4c0df04360d2411f87a68693037c10d83a71f76453c31a906106910e9e06f821b229e20c21cdc0111dcd0de6119867686eb276c4d5827514050d8e36d81088693099413482410f9d0c36163830d08d50d1e066841c868b335c1578e3683e70d1c1484015a29e0052072c23310c1005606f80e5043607cc6fb82e1002a01548868fe30735005606f805501ca) (ReplayFast.packedGroup 6 0x1b643d6434b86960fbc73083f91d3a2dec1dd83a518350d2e1e98e9501de306c1a583ef87a63a541f78d011fc2126c74d849d1d3a3a8c2418c1b0d9f03bc328c65120c1120e01881811c823c34860848287df3f841f78e9d1d4611e433082af0f5a1c143d284ba87df12640c38ea31d3639043318f8287a70fbc21083d30d9e3f8236cc7050f4a0abc62746cf87ba0fbc1f98e9d1d46126474d8603093a340423c8697855e00dc81b43d387a60fdc40b43d387a63262324c6910ff10bf632482fc8a2315b428846518d221d9a2afc1b50d9d135e34884d681231a64048452785ea009a26dc55f0a4e136a182c33b06090e0634b8380882b16fc20a45c3804a170a15cc2b90449144e40d8224831f029c0c742cb8ae20b2a04cc1cd01310a3e218828e8667194428983330f111a8e05a85fc81870b6c8dc80c28d0f02d419d85fc8cdf05648a345fd804a09342e182448bd319b436045c5804a25d2062cb8f041603122e1c5a30b86171420a863c8b87170c2d181cd1059174e0f8904e8b6f10542e245b39e8200521e0c3c1077e2f6a1dac3b519c515ce2b385731cd116662cc86af0d562d522cccb1b0d4e2c7221ac2af1cf90b86051826d09f613d41708b5b086a2dba278c3e519ee0ee468b448981de0e92234c40f21750f9668b8489175a0f94624846909e214de077851f807e3ff21f2c3e508d3342c1df8d1687cb12245d680351a2e159c7a78d1908d2462437f87070e063bac37087a107ca33fc1d68d168a230fac386446988d2345a278c3ad19fd12261e28d1688d30834661441383f6009a1f2c7710b6e34120e4c51f039203e21e9c3eb1d290ef61f286dc874b254402780510dcd016e348805700b61b9a1d0c5fd0baa0e8215dca8b04e62c7214bc2bb09fa0a5a1cbc4890f5d0d9e77a920e86b7060c33e431ba1ee43ec89e42fd82aa4102128cb4916862bfc57483d31681090e0dc87be845b1a1c56042198432296c27b8a3e843313c417e41fd82b616cc18b41e3806a436c8c441d1865e415a048c68b058e07ca03fc86d130d01ce81087c480bf01c40da86af0b2208643674053804a006c2df85bb1095012e2e985d502f242ec1d940499e3a1df2003ce15000e0efc70340079af2014c69a80491bfa001c37f85111bd21dc49554007809237f402f804b1c2e15b40298d3503fa1c4c385876d009a37cc3b890e5081e37a46af80390b3245041168c71000e002479e9123099e0e5c29e84a708d2382c26e8e11091219ba024c05f0096385c0298d3503fa01cc638807f07c637a40218e1501221bfc381870b0e4a078c78b855300922fcc06b807a8123012c70b807f07c637a41f38e110ada014c69a81fd22ee0544669407f80be012c70b856d00a634d40fe807f03aa000470a90d70f3e078a03fc04b1c2e1c0c3d090d71c2901ce0258e170ada014c69a81fd006a462437f87070e063bac37087a10b6d017e0258e170ada014c69a81fd00be31c405591890e0e1c0c37087a100e637f4351866a80e7014c69a82511abe4394955405f80a634d41288d5f00be37f411e831a80bf012c70b8e150bca014c69a857d04a2357c2b681fd00be37a48818091039a012c70b856d00a634d40fe8b791e0e45dc5f98cd320621d9c1ab405f8ada104c288404b809637a470a83bd0efd012e7a08c7100fe017c6f4822f00a634d47a78bf3009607f466981491e360744039853707221b6438586c9047e357a03fc0d90efd017e1dc8e1480a738546bc805f0bca385c2f48e0700fe090c63880d917e63d3c6f480530bc2035c22e83a51be61634049839c848735e470a805f0bd2381c2f28e1700fe178406b824104863d0422e84571bbe00541b38f430ffe281a02fce150ed6017c70b807f1af23d3c5f980d90f21017e1ad8e1500be37cc1d88bf3007e01fc06b8f6280bf385402f83c517e5017e1ad805f00fe035c8b6435b9af2385410685671bd244c438187a121fe0e946fe8df31c2a0ed42708e0680ff35e470a87d317e601fc6f483a51be60d6c041407f9c2a35e43ea8e170fa62fcc029803f00fe1c8c3eb8f0318e11f5e2f2820d0a77159c055853a8e473854703835b075637ca1adc7d317e6086c70a8d790faa385c2f28053041a159c2c6839d1e1243bc1ad824f050a1c8c380877d03a631c411e88568fab1f4c3bfc77f17e51f4e1e28e148eff1dfc70a47919e8231c23bfcf4f0ed70ee46f4476782d205d4269453ba312445c380853b22151cee13f8f9f08d918fe291833b034218fa2dec42108463f8c87945238b82057c00a85bd0b860cec053852282bf057c19d8df88e570aac503415f82be3ed238ec31b048d068634581a08e33146426585068dc70c8c82c415f9e82057a1a2c6e306891c5603689188e1f2c4c57f83231579069e10f80268187069c061470d806a43a487a46fd806a00c45c146c7a1a6405436346c18d22030a320cf23214e418a28dc51b101914c629785310d82115a22ac4530c82115a229c45508a51bc60ed904e8dbf0f2443446db8c6240f2369c60502021c3a367c27b05da0d6235cc02701ed19e600a86b88cdb3d3c00a4467a3ce024c233416d82da2152326c0250845162e2b881d30e0a1e9431090bd0c0637fa2c0c2e305d22a8a26ac6ab0cd903c610d904e81d30ee41dd9252818b2e0c1098c5e805b37246d7802d18b9))) (q (q (ReplayFast.packedGroup 6 0x25a20a4c0c5029209d40cf8b4d01260e3426689e6833f05240628275098a279a0a7c4c91625052606e838d099a273a06ec9cf2146132c58940c594ea0374062831b134213341c686bd1342132c7b8850f150503762d58a88818b028412d80dd018a0b6c11540dd804a24b4210842f2432175454040c5804a24b40dc833d069a03142a091090d6a268454082bb00da147405f86ab042229b4255813521720ca43a2874901ba1bcc0cf84cb013e05340a78a8302321992062c0a904e60c52054c025099a240a03ec0250b7e16ec35d801b0fe5016e06491d4800b02e40fd80051b6200246e6807d1b3245241f08dc700b646a41d4841506cd01f600280091b9a01f41178cbe80fb00140048dcd1e9e2f6c6d88f41018a0fa46e38149146614e42f84005815237340ec8d99017207ec03e8203197e05442d4876107fe04b4002420383b2366405c81fb00fa02a46e682031b8e01846e1805d0be1080e08c81d91b3202e40fd807d17b600c41d480a9034237341ff80051fc211e42f8888d0cc21d643698dc30c1635d2054c1d91b323d3c2ba83a917b60e142ba80b903f61d6c006801101521ef492841d983f6009c1bd920e812f025c65f41a98bf23b52073c48f092213c205cc1fb004e2eba057cce304ee02bc1d68cd8815f080c66b80af0a3d02ce389870b040902be0578cd703b202cc5cf8711076a3372059c1a9015f338c348802503b2339405380b3052a33742f1830b173e17f405780e7004e03b433b80b907222b0a185c2950786337214ac0b303b233943888b9f07623c1c66c87030ee21e8466d90d7196902ce0ec8ce50166336c1ee83eb19ba30e407782768167076467280b318720fdc66e877119b21c4414a40b381661dc40778cd9052b0ec45cf40b3815e02cc14a87eb07ad0a5666e80c9052a337416283c3173d0b16013821b0c790a5634881d9015e029c1e18b9f004e03b433b80b90e3909de1e28b9e84070ee467141d999c607645cf8f4f0772335a0ecc3c519c506a61dd8cd6811302247d5407384620c5c0d58072834315b42b38dcc811709dc05e808a81130dbc04486cc82fb076c110417183560574214400b814e3f9c228862d00160682094c0b50cde1fb2081c06f00e2240a080c3eb1e1d037e74c8eb907d6327204bc097077232da04bc09703f6084c1018b99025632b204bc0970aea33041d683c519722e643b88cbb0a2214dc61a4097877e32f2035c05900120ffc1fb8103012e01ac06f81511d15037e3b881511d5d025e1fb83ff0012025c02e81010ee2305474580df1d1104067578ea91842037e432803f01bd025e04b83ff0012124c0a481290ee23a2c0808e8882530fdc1ff80091d5e3aa4080c4dd093247f46fd81010155040e75b87711d1d025e243810317d901ae684877119f50166004800519320fcc6508059193e018643284990712003c008830e80b332a402c805d188901660028c9907e60544650400596e600243b88059188a01146548005053e0a9c1568c6d18e631f40e7810b00d60e04094849d093605c42aa8547217e025c23786410d6206a40d58060812f073c04b83d9002e05dc38f82c50bdd05c608583811db6457c6b584e7012e05dc185412999520a7c63681258216011409840058ee232340928ca90b5215b423c849d0936328464f86610c06120c3d987b90eda1c24232800503b1049625384a9193e126c239854724c901660048771191a0164818802e80b311e465482af0f5a1c143d28059193e126465081178cc212ea02cc56d0db100be1d78b8e80130d2c1f183eb00b2321c094856d0b2e00240a88c44801332a415787ad0db21bfc3838c9f1dd61bbc24c9031171e00bc004810118da47f426783cf080a0ebc12a8c8c80b3045c015856d06960f8c0948059008233cc0b881d90e0e1bbc73e803b181a124c09241718556061c71a414781de1a441d2411786960f8c02c8e7d06960f8c02c83dd0252051c67982af022e303424981871c6a3d2438386ef0249045e679849319e61a5c30186051ce2379c08b8e6901de006c348817102fa061c2698dc50051051e0c1812880b30d2c1ee812900b23adc2b68fe1093a126468483d31d510166094856d00b205447f083e509323afc0a38c2f0292120408181470c5219c40c38e50828f2dfc2444059825201640a39031093201740778b7d074904960a48124828f04a47f0849900b20174613814909260abc1f787ac80bb15b41e940598ada04a40c18b750b5a3bd47f0854708f212646868489175201642538efd028e180c37f876d2196119466780ff0529016677a854316ea0e7402c805d0dcd16b609481830b5a2ea40778b75074916b609481832271051e018814703a904a61a583e707ba3abc1f18e7507d63284021856d02523b143678c2b03021fa47a482ad0cc61c143d284830eee3aea094c34b07c60f9c73a83eb19423f841a583e71d8a11e4250834b07ce04a468843ef8e0e1bbc0924129855e00dc1a583eb07ce32841f18e7507ba3abc3d687070dde04a40808e0d024a052461580ef0a3e01ac2d6434b8696324c1ff8e9d0b5e18941f7849d008a3e4481881851d46158460d8e410cc63d2415687050f4a120c8648e9a890711fc31143ef8b5e0d2c649862507fe3a74680856d07de3a6c24c9031183605247518493055e26d21f7cea307a7) (ReplayFast.packedGroup 6 0x1a440b842bd8d22463a104c69104110aee34883a685631a442fd42a98d221e4a147c6910b09069634881a4850f1a4418642778d2220aa0d7c691035d09ae348881884731a4411c42678d221eda121c69105c90516348814484831a44417422b8d221452108c6910f31081634885d083d71a442d841b18d2215720cfc6910a4906563488fde82bf1a4427441158d2204520a7c69109a504263488108820f1a4423540f18d2206c2072c0e50996100a072c9f7097a27c2070c3c522c503765c88592818b171421140ad8c92009a054c0c501ba038405480e5020e02b44ad80c705a64752056c0c501ba041c55980ad15c202a40a7813b15ee0a24078828f08122c6c4e782db01ca2c740af91c7057a2c540ed904f04d2099458881ad044e468439e876920020e2c693415f818a037455980ad15c202a40a7813b15ee0a240788b1d0c8e0a3c2048b1b049e1cc439687690e7216940ca8302829f037408380f10152067c2db929901f1039606e80c501e22c740548695063a2bdc32385d701ca0b6c2cc868d0b8e02b45708ab30f2a1d5c58a40f181ba02a40709249018a3e6c58c80e501e2057c00a833b246a053c281401f801e007a09dc32f026f08c412340c58d22037407080a910ce02b408382db018a04dc09d80c7037e47547dd80b501e23fcc03a807702b2086c3368f9b21460a3c10487df105e37dc90485990a0a1a042e38355036a27044d989e9139227842578794827704dc08382db018a0374054850304ce06d4841845f1f363da409d8323042209fc4aa413ba3ca1d345a84137820e0b6c06280e101ba02a40129249026e0a3c3a6813b036a1efc1158b528277240c12189e8820f02a409d80e4818b1d0439b80a9018a041c0a480dd01c202a40728503018e475405a80f113663fcc33682491f3610c44e4822713d20a248d04107818a1d14397872901c202a409a826b03d6067c0728107018e03c492a887e820f037410282670652048430c8107056107ae348826b018a07ac3a187b501ba03840548867214609dc2eb86bb1da6102412d813708d616bc14784530c8613547a1904f09da08cc11f824103d20d5c0c84277a146038405480e501e213345a8827f12d9041e05482870512041c197807284d703140f5822b099a2d4a078c0c723aa03c442f422ba146132c5a441eb8e821cdc06e80a91f360cec7b485230d66324491a81eb16062b043718b4e83d707ac2648b4283d71d0439b84c90e1e2bfc82c8abc818b02b44e080c515e23e6c19d852315da48d42648ae8818b197405680dd015207ac4a78149018907ae3a0873701ba03840548025018e475405a80e51fe619b410d828f15be13341248df70cb22bb411386951f623f0457541a3804a17742d3821e827b1d143a0872f0e6e482c1604107820e255209dc867106904de34884090b7e219c12d85d70d7611ac11886f703d63b2a083c27f160902b607080a905ea079c31887bb1fca041c05640dd81c2425407082f701ba02b2083c0c710ce40ec0f382d7046637dc33b865481cb1a4405480ad018e038443380e523aa3eec42f807702b220bc2ee81d9027a113a072d0a30152038405680e5067e031c8ea8fbb2062113426c8107111216048c24107939e27044d982dd1111039607081bf0152031c433903b03ce04ec1bc8276815b39ec0568266818b2b8413f8aee815b457434880e1015202b40f3903b208a09a411881ad043a0b441cd855c815b02b41908503015208ac062863f08be041c4b7895b129e25540da80e523c9041e31f845f018a08ac05683210a0602a412781b3020e09fc5708af7051204dc0ed82bd0e621cb43b48739234241640cac2270da23d0c4348b10826f087c070410781522c6c5778b052172039614487450e821cbc39b82bd207e4682062c32f015b04dc072850303660384054863f08be09ac083827f018a1a6434a85dd063a2c140568aef216a18cc2388b4c815b079c0568579055200f40d140c58a06041c174863f08be04dc0d990b90e8a1bcc13f826b01ca02a44338635018a02bc0908205052a13345a840c5815218d40318119007a0bbc0a6902d026604d4062410784d6039428180e10152065401e82f105760764083810b00e6374c9478af705122b82178c0e101521a6434a831d15ee0aa457090570c650aa60f3903b04661cd20cac26b026e039428180a9015e048410282f10d1a17740ca87e71c320aa472442f18152219c31a8295163247ec15d845d1c310aee07080a90db64612135c63f08be166407080a910ce0ca41478b1b04623fcc03980cb063a3d0c81d81fd0f9e3c8c34986430d2a2c441158ae1016e09942e4826b03b60ce458a413792b604dc194863f12e104de281813701ca018c4ad82e9036a25bc35780a906aa1d14379814d0232048410282bb099a25b215dc867052a0c44792413781c202a409a8137129e0d0c4b542958386143c6e290170fee064213bc21d01c108ae4e191850b0212e2072c22501c1007e00f80e4840b08145a3421186463da4582420590a225a2101c447085a259a0ecc2f10ee50386070819f253a106a0cfc0a9029301f420440e18152009c1b940dd8bc20fec17b8834818b4a3c57740a9a53a02a2043c08701c102a605489cf0292009406284cd0a81031606e80a9829200940628273015225b485189030996)) (q (ReplayFast.packedGroup 6 0x45401b83e5006a30cc6218c37188a311c2be8603053e028a08ac037012d02461018033076a21dc766802b06c60e0c08a8423224e14d435e8f6d24da14040d4863907360d5403d8f0507aa453c44580910c6a0b0208ad14f022a49a41e9878f237612d41aa411580360e6c18540a38bca0f1a019cecd10ee00ac019805500f63d3c19d8b2106cd00ce43b8ecd0066349c19d9120806721dc766914f24620ed40158033020e1af40518f4f067611740138b2100ea0d9a051c6bd07863b3443b914f076a00ac1b183cf07a6006c1a38257014609b409181708067453c1da8ecd0d1600cc0d7811506c60f5c933864a87af3b348a7868b00660e6c0d741718c320f9208ac115073500ce34588771d9a453c2938f23076a00ac1e781150cb601ec31a90bf0066493c5034033848600cc04b41158a4e03cc075811502e208aa1e7c8770932453c1b19127079e0f4e933864c879f21dc24c912706c63b348a783b50056006c1a38ed4878721dc7669231078612647a7867487873b348188876876b453c35d82030bed0c1e01b8035188a0eb461e42039d9a3d3c43b41b18362437a0f5c3ed015106a61018b3f085e25ba06ac5d70baa03520cac4ed214103d608484d70cee03d20c7c1eb0b6d023e038890e805300a404786510769023e8188029093a009c03a818e805306547a7903108f200a4388808e805300a421092690c9906568188195210a40c40148454832b00a47a7903108f206a4229808f815e19cc7248e45081a049401b80dd0a7a40da027d14f083900a685f8545229e00a41da86cf01de2544782804f07b249e4188845c807f02a46c44029a29e0ed4047803f014e42fc2a283c300aa0d5401486810a3e032418380ed032a194a1e1c0a724ce0d1e1cd8346876b3d3c12643a7815204920cbd11d0b29013e02a804e824b36fc1ef863d004e049465e82af0ae2124c0fd82f50b2a1c1436c87a51b6e42f47044125901608bc1d583a71b76159c6df81251ae6065c85e87b90e124a6a092cdbb1b7e36f440583ab074e049424d849d1b6e36e430185690f721c248c483ad18b2367c1da8bd700aa06040c7851e876b36ec6df83a71b7a202c092849d1b72126c6db86030ad21ee43848f06824b049440543ab83f6009c3d143a790160e9c6db847f1b7d0e9e1d38bd708f244d21d3cdbb042636fc245847f1b7236dc0308dab179236ec2b3818318b2222c38643a59bc62ada1cfc29f1aed0e460b5817701e1040e081871513250e362628ad28717494492b43898c3a26dc4dd89eb1371090e3618c5e8343147c06b849703f631840d0883680b30fdc02c4219843228f41218a568703185c1bcc4f914b613fc525436f85560ab42784367837e1f7a1aad0bf0a86438a0a5c47b1d4e11fc75940df9d7232748ca80a901be0fc41ff8eb300c23ab464e80351d6e3c0438386ef02a213c41aa8e27100a052a1aac3551b7e3ae42f28c9d006a0eb47438497043635341adc57d01b90d561e28c24807700ec12640dd841a159c06e434b937616d44de433d933a424c4cd433b893240c2095c1fb025602e200fc01f23990ce630c84f083230f6c054418f837e405c05386d5032204bc0c7407980f219fc48f431b8b863e7218bc10b1ffd099e23c826712550c5635e8452848713f452a405180a2090a188c6bb00fa20e2187c6930c5e0a3a017c763005e3232186c4532055013e027841e8617147c1a34287849a0924197818521fa028205bcda91b4e32e402e8da0808f02dc02341b183e60a1c0d84243809e090a182c3fd07250b3e09b8532858f0b1c167821c840b08141cf43038172105a0d4c42103510bc67a1841085df0aec83042e588b21bea005c33b00150b760c0835a8097012c90c4127881e015409342d78b6a2dba169c50502ba070c0c5426f87fe02a2108c5710db101e603c8a3104de29ea093c453024e14b410842c584160752107c1fb004e083a14ec29118ea0a4a131cb591fee2d9a128d1010491072e054920e81d303a40e583af075a30320e5c4eb1cad068e43d8519009b093c0264145828a268c04982d2828b0b5c4d140ff802a0932063c2db1cf50276026809c80bf09ec02f404d818e013401391d4809b027402682c506e502863e380a8809b0274063904f1ece114c04e80c704c602d41b981bf014219bc0d182db003e19dc07f8df700ea01dc350868701e21a040a287ed209e176c85d8699039608c42e181fb0a0a17fc818922304a20d448bb8f5f053a1bfc443870b009a319c6f883fd1bc109461288abc8347031c6fb81a304c5072e03a807710450276531809d004a072c54a82ef152e268c0da82e923ca2a0c3a187b50d7a3e6c54c87c1240e2a4a0e5c2ef013a0d3401282dd134606d454b8a6305d247943a4878715061fc40e582e517490bbe19086a285bb0b7404e868714c60ca454c42dd813a268c0da8025152e3e843a4878705ba2a5454187f103962a64172c30515250b7604e89a3036a009454b8fa10e8e1eac541843905ba48442e48a8d089a479c7e28d8485bb009454b85b50d0e2a6216bc4cd15290b4e2628a90813b1d5404e4145841200f402080f4813b028453c89d1013a1334593409da4d227442628b250c5e113435e81c7018e02d490391d50822009c26c8077028a08cc04e42d1853a001a160ca07218643641d590de82e3) (ReplayFast.packedGroup 6 0x187a072c00f2059037e06f8445088e280206fc90d0886242a06dc0df024903566e88ec901aa3b24072810d004e03cc075807700ea035c06d8cab1d921df438386e10dfe1db41dc8e7f0ee23a9433583e90eb61adc8188ec70a8e129c23c84991d823bf48658113000d043676483b9075a39fc28f8e9081b73b2406d895100aa03961d68e9081b73b2407780d5877e3ae2069c00b00f301e40ca8378816303347aa407989da01e47fd807909da08640ae81c124fa034c19a84b680f3428c03c80b1086d01e685180d509fa0b9c058821901b613f448f80e5029201e2072ca310d5648fc3a486e901ca052450640e594621de4036899881b728c448f81b904ba123452c827f05ce0d849138a450b96283406d880081ab428c3ed40cd8382057425b8041031902c606687db019a08641c084ed09fa03540ae80b081ab00941388a59091a20cc0ae81bf016a22041b6905b108e28c40b8814306e62832066c4ed0fe902c61909272815b416436b87c0814f29ac0d74041816a0104188818321421172020c181014e060c0b48175008247cc056901701a602d406a82f91076033405880f081ab06040ba8183015a405c053816901aa053c3fe40d5815a04b411040b181621a0a069c18106d102b605680d30a86009c76783b281a70604053804101a61f2c864926a81a702d40ba8169015a47cc06982770605034e8a7817502d202b406a8041205a47cc0c08183021a034c76a869b01c90436078915704d10396200810d03d502b63628181014e039405686c081cb0104864813122c2060406a902d23e6060c0f981cb0c12197c29480e4839707cc02090c9030205d410480d5205a47cc0c184331f020b7481892312252072c0698513229e03420f9c041219204c48b08181205a47cc0c1869b03d7052c2a840d582ea0104104813101aa48620e5c2e10cbe095a066c01b08020334299804e838f091c0c08248835f2ae41928ab082231704180408b8892022a02fc2ed00bd040e0888102806300c416241ad8d5e157a06ac02501a906a6054822c834321bc1d4416d808615ba0a9c51b020d050e13a86e4823b10dc3064103895a1f946e540bb9106489a051c4fd185902463548aa0810f002c4f4929d139e054c048929d139e01a44f280a9010e3e52048c06913ca002c4f484fb13be0a5c06d844e810f01a44f280a30886279a034c0a313ce002c4f486a7102202a485189df20d6273c0488903088e02ec08189a10b9626cc1948619247e3f3442e87450e921d040a187290dd21c6c16d87791ea2019417a806917d6021c4e0811d2095040e05d80a3012202a44f38903088e049422b906b139e002c4f482ff20723d0c4e089c9044e0c942bf87410e6e468414489b28177028c04880a913ce240c223812508ae41ac4e781b9001627a435389930206164428589a1209e076c0b6864e8123428c0548091089a479c7f0880a8143483c12a85ea812302a405189e713ba10b4092906b139e428c4ef80bb014201dc075903101223252050c00b13d2428c4ef906b139e277405d89b30c320ca405a80a9038e203c05081290c6e0b4c27684af06a605f616d863c814316a401e90c90142061440940bb8146279c00589e91326054c05d4171a2b6092a05dc0a90d3e1ec43a5820f0f35019603280bb213d054e19489b28287111c3a0871b0e921ba42e5860704461de2064c45d0249028e05181c10192400c05140c9866a028e05189e524c21302051c0251206028c22589dd0842050c4e781a102e226cc06481530d6a102403189e913420ca42e7817d0c350686481810302a505c601289030146112c4ee84210286273c0a980630395054e05f80a9003a3e6c4f440a3814617e20a1c2db0b71028e05186bb01520e82091c5cb036a12cc2868749075a102a068c42101a2031208ac1f32325034693390f2819303242ba86bd0eb600347a780a901a217aa064c0a308a615d408a845d01923bd47a790aa822b3d3c05485eb0aea028c3ad800d0bea03461878638814702a40928f4f078102861cb8dc108fa365a027c45b1daa049201ec045007a003c9074039922a289c13f8a2880670b2412f80f0805706b43f0400f801e01f4020800f008a0524143400f807a01140208013001e00341ab803300560dcc1438015044a068c2658142806719e473d402b8026003c00683570e32011402080330072061401581ea807300f4022804101fe0892019c03d008a01041128221006603fa015c045002a00aa019c185007a01140208225002a028427080e8805700f41124017807200d464140038c7a00cc2e98003002e19b4122802505dd005e0f881cd0b86168c830801700aa08ec33685bf0d76175412d84848007013c01981f10a4e000c01580270172092412682f7064205ac0e8800b057605dc0c2832f00f643f406b80250192113412080910552453c14c80db095a127c05180d1034200d46318c5d18a2198416540d18c1e00d40b38020814700d405184cd01520a5c0a981b70711028e054869d0146054c2ec8ca30bca2b62051c02109ee0b5c1d1404f8056013c8a291bb0579013e0518ffd009d028e068807a812306fc10440338c7a21dc7668033060e3e3c85f403380663b3404883b508ba21fc3c7830680670244101803310ee3b3429380c901e6009c81890bf03f6086c23c85470226)))) (q (q (ReplayFast.packedGroup 6 0x7141d9403b82f204940418143042e302a018c02d024a00ec0188e2f00ea02547104075806238bc01d8125005a01d43958cec80eb01d4018805580820932018c03b00ea00b409280310322092487e883f071e281a018c0751cd600c40bc8077102a08f46b28e690ac607ec0928d3f01661bfc8bb805480ef00ec092802d1c42281c1528055830233b201dc03102f20ae401d821b1cf500ee0bc803105720d3409280750bce39ac0fd8e691a7e01dc6b2803b087e08f40c8403b82f20154016803b00f501de88d80b30e4101d6008803102f2087c877837100ea01da04ac2a3140d01de0088e21005a049450382a71cd901d61af832b236900c67348179024a020c3b7402d8c7a00b401880ed002e0494734801103e2179c1ad8d3e806301d40fd80d7024a302c03b80111cd615b4734803107621c0c72a87250aa6093c2894077844a01d2016c02d237a40cc0cf8c0b00ea39a411083b11ace3952016c0b51cd200940928c83228a46ec3be819f02f2359c0d3802d021a3c747354075816a1ae2026c99d0652263a001c0ef000618f40088248805b00440d340038016170c0e6802700ea01dc07780eb01e6108401280d7246218f484a914f03e20bd42fe8831034a0c84026875b0a8a02641208133016e114c2028003012a046408480f50ef605440a9809b046e44a4352809d015a008401640ad912e059c1e5839f1ba1027616d81fb004a02a404e84cd01861a745718af9166a2cc40568ab6812b009c0e6807500ee03bc1b380ef004e18f42fe80eb01e60bd40d28321009a02dc818847900ee1d6c2a18025229e07c441882db212a48c42e181cd00ea07ec21084ed067602542348161065e03142b08199012e06a48738808818b009c03b875b0a8a02641208133206211e400585c30842009405480f901f6038c2f28103018a1a72081c025099a462c4ec40c5804a03145b78b0b166a2bd40aa8289057e420a07dc025036e15341c4861d0b6a13342ad4095809a03bc013863d0bfa03ac07982f5034a02dc22980770eb61514012914f03e220c42e18095239d02de07780f3089a491c04984670676054492785ff004e01dc3ad903108f2002c2e180b7015203e401283ad01f617941c6807c81f7035467e86671be103e600480d510f2345205bc097016e0eb46e18dcf00ba3732026c0ef004e18f42fe832101d603cc17a81a505b6425400585c3039a10842bb80f901f6212c35e809308ce1554792841904ce013207cc025229e18f40f88831004e170c0e6807501de03ac07980f5050e026c27780f881f7114c013863d05ea07c48a792310016073403a807701de03ac079815903fe0af41b38875053203ec13584a3095a08aa07dc1030dd903e6013807701d603cc07c84790412325207cc5c3039a009c0fd80ef01d603cc06b801d04d619dc042839301f1030e16d81b50dea030a04ec5c3044e0094062809d23161d3486387410e6e271427989fd04ea269204ec9b113b6271c4ea89bf051213cc17e8c6b0a22383a026c025005e02742e5804d156a1a247e140f99b36078c62940c5804a269a060c11314e20cc40898afa8113048419c40818022093203ec34b010d015e02b839080a740e4027402f93e62b3c029807d165225f4036800b16d600bc84187490dd21314266877916ca2da40a281c300a61af43178ef108ae1774918810680fb4af48358b68805f014c017897c80a727cc3aa8b2900162dac56790830e921da42668b69003a027435e92691bd6481c2108262805f10ec00e4015802218f2009c88d0772213a008c07d002603e417b8010802717a4008c0130112014c00881c90221004604486bd0026014c20a85b3002a16dc0c791e9070a1d6c2cf867b0c5e003407c828f1ff628cc0088081022a00bc0b6838b03be309a029c0530113004c044807d002a16cc20a875b001a07dc07c80c1048a3f9c85440c1866e0d740c7408980fa004c22e800b00fa022400980150b6e15d47a0875b070a03e42ce85a30022049423a824506ba06c444a4089818a004c87984210aad004e0448415004a00543ad8013025e3ed2044c415004a00543ad8013001a02842d980271466453c18d8365221a43740fa8089073a454c9354089a4ee0a6404484e481431d541e84089818a0c32032c11d004a09c202fcc25055e195c76d8ba6803b021c00e8845098a03ea00ec8451f362d240e180c112d201b435e805f162606e40508b47088e1abc05482db003a0d6418c873b00ca2af41c3819b033a1d143a486f30e7e491c903814d09da2d0c08f811b011202ea060c0a1168e017c58988450152027404380c105b602d48f38b3b085a048a060c0a1168e03042168b3b08423f8a060c09d108a02a4092844d16760574060814e82bb017c1c38f9b1089053e42280a9024a113459d805f1626021c0da80a1168e3e843a487691ef603ee31d8b408143021c26292611681017e02f80a123662d12050c4cd010d017e4228a390152009c043929d1626017c4b4802501f602745a38b3b0b96164421684e280bf02a494e8b1300be2d1c88480a080bf0bb4285805f063205140ed904f1675025604a809b083d05260d58e1c8287050c851916a82872934265899a825f06fc05a905b004e451c8ea818b025e1c5a096c62b0c29044e4948a7304e6255a026c025009a064a086c0b50df6) (q (ReplayFast.packedGroup 6 0x1d667381a30946046c0a683f480971294025402b85f2047408d800b029600440d18089001e039402081c7026200ac0af824c805b00b431e82eb05e60c4408e90a30996068a016c63d05d60bcc016831102860214188863d05d60bcc266811c805b18f417582f30622046c08e852700ea030405c858d034202e4188802d00fd030631e82eb05e60c4403a811d20aa01fa04dc051049101fe261807e80330a4414980191c51021616a80c280ff01fc04d827b019d01fe13c827d165d01e601f83c5000501461888335018a002c0c3804102f6014408a823d1e86046c03c81151e860c543994079829602a42978423209213f403c807580fe048c953405180a20cd4062800b06420b6c35e82f5065e01d42de808480eb0b6c19080c5066a014417a86bd047a0cbc060868d1e860994211821b02c601d2060c00b08420c547a1808480a30cd4062800b030e0c8416d823d065e0bd40288421010a3d0c399408581520304096810d0212044c32384cb026a0a2408890a30282041c27e808d01223edc3c1808480a30bd419a80c50152002c0b7818702f614bc081812d020e13f4028852f0442144c18f80d108ed040e0bd81870a5e08f47a184230f4e05ec11e8f4302de086c03a82050c710316188818721420002028c051020501ee21d843901890006000807a82b700041e640c180020302029c00100a5056600082ee81bf000406f415380020b92027c001009d00e60008038811f0004047414f800219420a6c001059d001600080048037006c14a414b80020c4a0a3c0010a6101fe000807e828b006c16c41418002136a099c001069104be000839a825b00041cc41298036212a091c00110d9047e00087d8823b0004283411b8002465a08cc01b0eb9045e00d8752822b000429941138002249a088c001125d04360008a06821300048874107800247b2081c00112a103ee000890481f3000448640f78002250207ac001127103ce000894a81df00044a340ed800223ea075c001122d039e000895281c300044ac40dd800223fa06dc001121d0366000891a81af00044bf40cf80022602064c00112c5031600089488187000448f40b7800223e205ac001127902ce000890a815b000448340a5800223f2050c001129902760008900813700044af40998002259204ac0011211006e000801a80bf0abc02f4085a3de29f2041c0010a3d000e00180151809000e01f8563006e2fe40018b8701062f3c2f2877d0e061e84080808517f900de1bd91d8800700fc31e8011180a020c1888003179e08342f28143048e088404a8183015e00dc06e857b17f60dc4049845c812b00fc31e8011180a0c4410685e502860d7c17a8c07180200fc60285e5041a020c00186610cfa0e641658add04622f841579057015d020e0a08bfe80f743cc06440778006117201fc17d1c360044727807700f605f470d80111c9e00fc0148c03012a020a042c7710ac901de042808300ee00a460180958ee2145a03bc07718f902160be8e1b0022393c01fc009007d01ee03d8e3480ef38d403b8083810600a42138e4481070504722407b87fa00fa03bc37b1b1202a403d83f900ee392a03dc0151c9d01de0a391d880eb038460883ad1841017e2b88196804b161c1248237223d00060008003004a49a42de405b84620cbc0ad8ff303fa062202ac23115520c7200bc0e7181e124c5d0400180be000c02d83ab0002005c05a836300aa40c485f84790ac201d424c81d50e0a1c043d286cb00f6020c75790491a0e3acc03b81e081070ffc64e8549022d01ee00183ab0002005c85f8f4f206201d424c854b1d6204a406940758006005c7a790bf0ac2150c818847900020d8c1d581d500ea34241d68cf91fc642ea03ac7010d961c143d2800300ea3aac7548ead055e188403bc4bb0b6a0eda03ac0030422036a02ac0b500a9016e02d805f016a0dec0018077002201d203bc00306f605e40d380031fc6359a03ac3b9194d017e00183a680b7000c1bd83b280ab000c07b404b8856068a01dcb2b0992276a01ac5b5010d000e01a84530006016a01ac63d00061b0405040318b6a02ea000c0010c7a004402a402da2ae1dec9354001802e0eac000863d030a1dec893802d09621392016d12702d607c400882f5246219d427381d1005a04b40108edb00be0f1425f8eb6805b00ec75940018756005c0008d491a9a0f145dc863d0022352c0c28d470cc2149c16581d11a61000601680310ef608bc2b383c5024a012c0c2814b0002179403a81cf01ca060415d83571936021401a877d0e0e1b8405282ee80eb162c14f8e04800315f42c980dd0f2e1e7400080350e161c240f286c903a60acc14f81d11aba08f4634404b8bf2088461181428077052c700829f0b1500c6117818101b500b600a81c7047a3adc75a8125193200d48c487050f4a1dec754847f0c06160c2b48e031d5e1274072401f807a118200bc04b1cd205e40928031049e00b4641801f0bce00447108163019e085411f8e2f0ae6005c1a787810e061c9414080d91816020c1278215069e1e043818725050208fc00882a3069e08540eb863b06be1334401401f805a00c47348075024a00440c8803b03f6320c127877d0e061c9414280d91816086c00f4075806205e4734802d1906033c01d824f024a38841a18283069a270a016c179005a) (ReplayFast.packedGroup 6 0x41ac050401d803a00f413f800d1f3600548518059003a00f413f800d1f36005404184cb00f900f600680970996008e851802e803b003485180ed099603da006c00b001a014c00a801d010603cc2da80b4803b4a74070800d0042007407a4021802a04ea00ec00d007a4a7405081bd001603cc02983250c8e011c05a400d801605f40108053253a028423687470f561d24374801d01c2013c01e87d10d5a402c103808b0ef2419c011800d1379008600e929d01c20284029804f007a29a41298a60803b007402a84ed1cf60cd400580cd00410156050805304fe030a00ec015007a014c02a80a103da0c847a6878b0e96007400581370142014c24a81ad07790156645805480b3041c041401d80aa014c82380a104fe007202ac05500b2002c5554059807a014c7a6805500be0cfc050827f00a6005402c808280bf1e2c3a58053142226b40d6929d014101662da8aa280ab00f40298f4d0f161d2c027929d014209fc0f687d105c601542bf832100a6005404182470b6a08c45564055801626f2029c03d099a025a004c009024900f601e8085018500f60638053007a009a029c055007a01dc50e859101de09f45ed403d8c7a00f417b8084807b015431e8077009e03bc19f80a10d5e11b439d86f9213e027c563819b033a02f45328053209e00f417f8aaf03b602041138aa7064204f202ac0ef00da26e2027c44700f602d2021c43519e500f67a1804e803b0bfc027400d8ac6019c0534005a146002c00e800513ea01b406b4005801a007403184cb010e0014907401d807a010c00e80b10996428c835800b16560ba4568401d801a010c00e81fb21460044041920f001a00147f08b830ada1bf428886c717aa2f0460b85a905a5010e851800d001640c40979285192a004c568403d807a04bc006800b214627d49429031192900f600590a313ea0034043800506fa2f4200ed06b0016009c00e8043007a02c442489bd001641ac013801d008600f405890a305da0152021d0a30016010a00ed0a300160074021ca4f0996267200ec2db20d60034005803d003a01644ed80db0d5e164418c850b0372193c4f786f11355007600590a320d6010c00e805589962caa021c4cb01ad007600590a3001a00f4008808305b6009c08b8421099600bc00e873b000a0dda01ec06f011d006e0028228801b41ac021800b01e2070c00a805500e6024c006832f21461af4923805f240e061c054811306a20a74818859a801b03c408481c3007a017c2878f250036405c346800d03b100f607880af064618f401e80c481270054850818503060932039c00b01e2028c084405f80be09fc06d812101ad017e02c8121005d0156067805e8087070c0218093248d010e054800b0132010c0788109164642842768505166601cc36f8ae70eca079c3ba80551fba0312049c00b01e2042428280930e4d01ce00589db026a0d040218099015211040d980f102122c8c2e480bf214213b42828b330dbe0f243b28ef30ebe0554062832f00aa08c403980cb1fe607a400f87cf013e4a8412341178782049208ac5b50105044e60b82f080f70c4403d407d862201f2017c311005d014e188805282230c440a140df8622037a07fc31101fd0436188833c82130c440a5410786221a22081c311091903e6188813281e30c44096408586220212073c31102390396188840681c30c4408640d586220422068c31101f1032618880c8812f0c444dd407786222b62030c3111669017e1888adc80bb0c444ec40598622280a021c311167100261888076800b03440218001001200140008c63078a2e0c095833b012e017c62d4009800200141e283f7024a0fac0218001000a0164004833b00c22f5202cc3f7024a0fac021805901aa017404b8bd50ee22f4a04bd0bf02a2025a06acbdf1b52049c6da405980020eb400240099b5a1dc41d68da0800b317c02c8125000a462437f876d008601ac00480611b86373c02e847f197e3df4022849d205a35d2021c001008631741f9812507ce315c3b88242808716bc06a40018c7a0c44021800107061d6c02080510a8a151c28786eb098e070c79284a1028e03c40ab868d02320e540a440d581060ffc1fb860f1b8e04943b883ad1b45034600a8082803320fc00c40c1840215641bf80c10ea214fc882401985860062067c27f01e503161888afd01c209fc58740c38622000201cc3110072276a027c311009d03062b5874f06d5001e14d80068107020c5ee83c51b99020e6e680c101060eb46d340c19b360ee46e6407181d601c404e40b1844a00ac5e640a787fe1b1a034c37500d2428c04440a385ea425a050c9b1074a428c8ff408989960072042c80301dd01fe091808480eb1414058404b81aa30c2023c43d014500f6008813a807316d44ec4033807a04c2016c11f02b60ba416f80a080570c44015929d022900ae188802d253a18f48a78011011208d42bb8117005604a403f800b029600e403a8033008e3b7401380e8808f01440088089209e054c0544033862200b494e863d229e004404482350aee045c015804b0016052c03f803900ea05fc0b985270066011a015c011001e010412682f9005606140bb905b03dd011e00880890466011c17c802b0c4e0512044c1c704a2012a03fd29d0c7a0044188832f029900e608d80a7064e0ca401c827d01cd))) (q (q (ReplayFast.packedGroup 5 0x6c4358bbb040219840604027804e007e0098185003e042c01786130065007e009817700320b1c00a821d027e0b3400f82b1038d009e00c801787520012009c01300a218f2009c02d005200440068013005607ec1dd8019002e009c1828424805b003401683c5008500b600c8ba1055e303a014c02903f600ac01640298032089400240198052053c00a8019049900a600c800d06de00a41a283b9007d008e15a8dce8033056400c401d815602a200cc63d003a3d3c00680192186066407185e5004213c414f802300a230da011c00d053e104c29d4021855e0b4200ec01902b217cc0064019802a18f4097852705220c2404d400b80220062004c0b9000b0014835802b00ca0022002c021004606d4005802b006a428c002801d0062022200ec023003a0016002800a806304440698441006100d6010800b2146132c06c400b801a01940108023036a002c08884df01a600d40818a5b05ce01fc05d403580460ba43e88f2b0211008694e800b01ce008c026802103722674088810d010e034c22080ba805f00446b58041107d009e02582af1755008e01a8023005e01a401180350016009c01d4035808e008c01e81bb00160394015803500d203e415b852b0f0a1eac027805d007217b2027c4cd0045011e015800b004603e4034803d0376039401a8047012213f4027805d00720a847968685133e3ca423183bc809f008c034803d008e13f401a802b0016005428480e51dd2027c00d404780161624011403d801600f2017c02f0992017201ec06901320324013c02b002a0452011c02300162cdc030802b002a04540344023804600d403780708047008c01a8591004e00ac5ed40238046132c02e403581d626440d98111145600f4518800b146a00d451386470b42011a01ed0a3007900d601a803d945a132c4c840358056044451580150666045451a402d84b20032010c0210d7e4264010c09d0016036c016802101be02cc006832903ba021a016c0210166003494e809d01be002c06d832901ce0354016808d010d00b6051802c804341ac02780531f36036c006809d065200f401080350c32148404a84f506a60b6c8da802c80a73e6c06d800d013a0ca406a80e70a42025485180fb004200d427a861901ba13443e1873720b24664052403d9f36036c32380dd0c8a025401e8021009f428c07d403d865a01d201ac0d1006a00f430c800c807b02b435e802101ba191c01e80d10d4e19a43e4873f0f9a481c04a4021804200f406880b701aa172c027808709fe014c04a84390f51014e19785051b0d013e06880b70b96035405981410542021a01ec09d003b0ca4006c00d003a) (ReplayFast.packedGroup 4 0x3400880030012000430840098012061400680030002163c006800b001e0a7c1378ca8801f00340058001003a31b2005c00100450026028800d0022000c005800100121ef41d7806b0151002e000917a8007003c020800d00160f14001400f8102002e028800b002a005c007801901d208840098512802f0064907401580a2002c3bd8045003208842b38011001a000400a829f078a2f7c0b285cd009630a43be85e5020a1bfc3818249002603f43d08101183a43f417d828b056643bc2ef4015801a00441e28001003204e40b28bf10d1e0122009c0110492097c0af8260801707ec006801100a2000401080e3033213c42f2829f0a7630da004c001003245d2001c0010032000c155829b1735001e00082ad000d000600a8019002e0054009800900560002004c0150016002200ac01500320894006801b008200641b780788037005400c80810449005600c82250036014400a401b8026006411282210586011408583170f1a007a00ac01300320894110860b058600440128249107e097c148810f0472128414e40138c7a004c00a804101fd0056006801906de00dc1a24013802a004c00d90570302016a00fcedb0a9e415c0fc828d00ad005631e801b002a0144012401b8026005401392230586007c00c802b010606040c280051712)) (q (ReplayFast.packedGroup 1 0x1e00380010032003409c82130015001e00280038032089400680030012001c01f4009801a000c0048019000218041dd80011bce0a7c73e400980a2) (ReplayFast.packedGroup 0 0x60014006800700020064105820d0c01))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23821 : (runProg 6 (evenMask 217) (s23821,get4 s23821 0) p23821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z973 18),(R Z5051 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1945,Z6835,Z1945,Z1945⟩,⟨Z2912,Z7614,Z2912,Z2912⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4454,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1203 u22 22),(R Z5473 u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2140 44),Z6993,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3234 63),Z7774,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4740 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z5675 u102 102),Z1465,Z1465⟩,⟨Z2375,(R Z7149 u116 116),Z2375,Z2375⟩,Z3489⟩,⟨⟨(R u78 Z714 78),Z4891,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6713,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),(R Z7512 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4118 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5234 u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2030,(R Z6866 u116 116),Z2030,Z2030⟩,⟨(R Z2989 u60 60),Z7645,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z251,Z4530,Z251,Z251⟩,⟨Z1298,Z5507,Z1298,Z1298⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7031 u116 116),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3261 127),(R Z7815 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z475,Z4781,Z475,Z475⟩,⟨Z1500,Z5729,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7309 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3545⟩,⟨⟨(R u79 Z742 79),(R (R Z4957 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1819 36),Z6738,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2732 113),(R Z7533 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1112 86),(R Z5282 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2046,Z6894,Z2046,Z2046⟩,⟨(R u124 (R (R (R Z3123 u108 108) u116 116) u122 122) 124),(R Z7709 u116 116),(R u124 (R (R (R Z3123 u108 108) u116 116) u122 122) 124),(R u124 (R (R (R Z3123 u108 108) u116 116) u122 122) 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4608 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R (R Z5555 u90 90) u102 102),Z1366,Z1366⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7093 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3298 127),(R Z7842 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4819 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5796 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7359 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3614⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R Z4982 u76 76) u102 102),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6779 u88 88),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u86 Z2794 86),(R Z7553 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3868⟩⟩,⟨⟨⟨Z139,(R Z4380 u90 90),Z139,Z139⟩,⟨Z1168,(R (R Z5422 u90 90) u102 102),Z1168,Z1168⟩,⟨Z2084,(R Z6957 u88 88),Z2084,Z2084⟩,⟨Z3194,(R Z7745 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z377,Z4680,Z377,Z377⟩,⟨Z1399,(R Z5599 u102 102),Z1399,Z1399⟩,⟨Z2329,Z7124,Z2329,Z2329⟩,Z3378⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1654 u88 88),Z5836,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,Z7437,Z2541,Z2541⟩,Z3675⟩,⟨⟨Z936,(R (R Z5023 u76 76) u102 102),Z936,Z936⟩,⟨Z1929,Z6807,Z1929,Z1929⟩,⟨Z2859,Z7588,Z2859,Z2859⟩,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4068 u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z981 18),(R Z5213 u102 102),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1999,Z6839,Z1999,Z1999⟩,⟨(R u49 Z2932 49),(R Z7620 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4472,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z5478 u102 102),Z1236,Z1236⟩,⟨(R u44 Z2147 44),Z6999,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3248 127),(R Z7784 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4746 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,Z5699,Z1478,Z1478⟩,⟨(R u78 Z2381 78),(R Z7155 u116 116),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3496⟩,⟨⟨(R u78 Z718 78),Z4900,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R Z1763 u102 102),Z6721,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z7519 u88 88) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5255,Z1038,Z1038⟩,⟨Z2034,(R Z6873 u122 122),Z2034,Z2034⟩,⟨(R u63 Z3037 63),(R Z7687 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4538,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1304,(R Z5518 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2191 44),(R (R Z7035 u116 116) u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3267 63),(R Z7820 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u14 14),Z4801,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1513,Z5735,Z1513,Z1513⟩,⟨(R u44 Z2465 44),(R (R Z7319 u88 88) u122 122),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3566⟩,⟨⟨(R u79 Z747 79),(R Z4963 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6745 u116 116),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2743 113),(R (R Z7538 u88 88) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3827⟩⟩,⟨⟨⟨Z88,Z4342,Z88,Z88⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5292,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2050,(R Z6900 u122 122),Z2050,Z2050⟩,⟨(R u63 Z3140 63),(R Z7717 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4624,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,(R Z5563 u90 90),Z1375,Z1375⟩,⟨(R u44 Z2255 44),Z7098,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3319,(R (R Z7852 u116 116) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z580 44),(R Z4823 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z7380 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618⟩,⟨⟨(R u79 Z794 79),(R (R Z4993 u76 76) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1873,(R Z6792 u122 122),Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z7562 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4400 u90 90),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1180 u88 88),(R Z5430 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,Z6964,Z2109,Z2109⟩,⟨Z3199,(R Z7751 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z383,Z4692,Z383,Z383⟩,⟨Z1406,(R Z5618 u102 102),Z1406,Z1406⟩,⟨Z2345,Z7128,Z2345,Z2345⟩,Z3397⟩,⟨⟨(R u78 Z702 78),(R Z4869 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1659,Z5847,Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R Z7458 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3686⟩,⟨⟨Z949,(R (R Z5028 u76 76) u102 102),Z949,Z949⟩,⟨Z1933,Z6811,Z1933,Z1933⟩,⟨Z2878,(R Z7596 u122 122),Z2878,Z2878⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4087 u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z985 18),(R Z5222 u90 90),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2007,Z6849,Z2007,Z2007⟩,⟨(R u113 Z2956 113),(R Z7629 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4498,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1282 u90 90),Z5488,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2151 44),Z7012,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3252 127),(R Z7796 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4769,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R Z5717 u102 102),Z1490,Z1490⟩,⟨(R u78 Z2390 78),(R Z7167 u116 116),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3510⟩,⟨⟨(R u78 Z722 78),(R Z4926 u76 76),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u36 Z1772 36),Z6729,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2666 36),(R Z7523 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3771⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4232,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u86 Z1051 86),Z5264,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2038,(R Z6883 u122 122),Z2038,Z2038⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7691,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4550,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1311,(R Z5529 u90 90),Z1311,Z1311⟩,⟨(R Z2236 u108 108),(R Z7082 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3274 63),Z7828,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4809,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u86 Z1535 86),Z5743,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2503 u108 108),Z7325,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3578⟩,⟨⟨(R u79 Z757 79),(R (R Z4968 u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1828 36),Z6766,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2755,(R (R Z7543 u88 88) u116 116),Z2755,Z2755⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4354,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,Z5299,Z1130,Z1130⟩,⟨Z2076,(R Z6946 u88 88),Z2076,Z2076⟩,⟨(R u127 Z3154 127),(R (R Z7731 u116 116) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4638,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z5571 u90 90),Z1388,Z1388⟩,⟨Z2300,Z7105,Z2300,Z2300⟩,Z3326⟩,⟨⟨(R u15 Z630 15),Z4835,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1627,(R Z5811 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2532 113),(R (R Z7396 u116 116) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3637⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z5005 u76 76),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1911,(R Z6796 u88 88),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R (R Z7566 u88 88) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4410 u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1189,Z5443,Z1189,Z1189⟩,⟨Z2125,(R Z6970 u122 122),Z2125,Z2125⟩,⟨Z3218,(R Z7756 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z394,Z4718,Z394,Z394⟩,⟨Z1425,(R Z5624 u102 102),Z1425,Z1425⟩,⟨Z2350,Z7133,Z2350,Z2350⟩,Z3420⟩,⟨⟨(R u78 Z706 78),(R Z4875 u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7493 u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3706⟩,⟨⟨Z964,(R Z5038 u76 76),Z964,Z964⟩,⟨Z1937,Z6816,Z1937,Z1937⟩,⟨Z2884,Z7603,Z2884,Z2884⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R Z5228 u90 90),Z995,Z995⟩,⟨Z2025,(R Z6855 u122 122),Z2025,Z2025⟩,⟨Z2984,Z7636,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z237 65),(R Z4520 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1290 18),Z5493,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2167,(R Z7019 u116 116),Z2167,Z2167⟩,⟨(R u127 Z3257 127),(R Z7802 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,(R Z4775 u102 102),Z459,Z459⟩,⟨Z1495,(R Z5721 u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7172 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3525⟩,⟨⟨(R u15 Z731 15),(R Z4933 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z6734 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z7528 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4250,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1063,(R Z5278 u102 102),Z1063,Z1063⟩,⟨(R u36 Z2042 36),Z6890,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u124 (R (R (R Z3118 u108 108) u116 116) u122 122) 124),Z7697,(R u124 (R (R (R Z3118 u108 108) u116 116) u122 122) 124),(R u124 (R (R (R Z3118 u108 108) u116 116) u122 122) 124)⟩⟩,⟨⟨Z300,(R Z4596 u102 102),Z300,Z300⟩,⟨Z1357,(R Z5539 u90 90),Z1357,Z1357⟩,⟨Z2241,(R Z7086 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3294 127),(R Z7832 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4814 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u78 Z1542 78),Z5751,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2511 49),Z7344,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R u15 Z766 15),(R (R Z4975 u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6772,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2778 u22 22),(R Z7548 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1153,Z5307,Z1153,Z1153⟩,⟨(R Z2080 u102 102),(R Z6952 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3166 127),(R Z7740 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z365,Z4660,Z365,Z365⟩,⟨Z1393,(R Z5581 u90 90),Z1393,Z1393⟩,⟨Z2318,Z7119,Z2318,Z2318⟩,Z3351⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4848,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1631,Z5820,Z1631,Z1631⟩,⟨(R u113 Z2536 113),Z7412,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3665⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5009 u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1922 u102 102),(R Z6802 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z7580,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4438,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1199,Z5457,Z1199,Z1199⟩,⟨Z2136,Z6986,Z2136,Z2136⟩,⟨(R Z3226 u122 122),(R Z7765 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4736 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5659,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2359,Z7138,Z2359,Z2359⟩,Z3464⟩,⟨⟨(R u78 Z710 78),Z4884,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6446 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R (R Z7500 u88 88) u122 122),Z2594,Z2594⟩,Z3739⟩,⟨⟨Z969,(R Z5044 u76 76),Z969,Z969⟩,⟨Z1941,Z6829,Z1941,Z1941⟩,⟨(R (R Z2908 u88 88) u116 116),Z7608,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4054 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z974 18),(R Z5055 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1948,(R Z6836 u116 116),Z1948,Z1948⟩,⟨(R u49 Z2920 49),(R Z7615 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4456,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1204 u22 22),(R Z5474 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2142,Z6994,Z2142,Z2142⟩,⟨(R u63 Z3237 63),Z7778,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4742 u76 76) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1469,(R Z5676 u102 102),Z1469,Z1469⟩,⟨Z2377,Z7150,Z2377,Z2377⟩,Z3491⟩,⟨⟨(R u78 Z715 78),Z4894,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6717 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z7514 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4120 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5236,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u36 Z2031 36),Z6867,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2990,(R Z7649 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z260,Z4532,Z260,Z260⟩,⟨(R u18 Z1299 18),(R (R Z5512 u90 90) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7032,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3263 127),(R (R Z7816 u116 116) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z479,Z4783,Z479,Z479⟩,⟨Z1501,Z5731,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7310 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3546⟩,⟨⟨(R u79 Z743 79),(R Z4959 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6739,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2733 113),(R Z7535 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1122 86),(R Z5284 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2047 36),Z6895,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3124,(R Z7711 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),(R Z4610 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R (R Z5556 u90 90) u102 102),Z1369,Z1369⟩,⟨(R u44 Z2249 44),(R (R Z7094 u88 88) u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3299 127),(R Z7849 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4820 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5797 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z7367 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4988 u76 76),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u36 Z1837 36),Z6783,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u86 Z2797 86),(R (R Z7554 u88 88) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R (R Z4386 u90 90) u102 102),Z141,Z141⟩,⟨(R Z1176 u88 88),(R Z5424 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,(R (R Z6958 u88 88) u122 122),Z2104,Z2104⟩,⟨Z3195,Z7746,Z3195,Z3195⟩⟩,⟨⟨Z378,Z4682,Z378,Z378⟩,⟨Z1400,Z5604,Z1400,Z1400⟩,⟨Z2342,(R Z7125 u116 116),Z2342,Z2342⟩,Z3380⟩,⟨⟨(R u79 Z658 79),Z4856,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z5839,Z1655,Z1655⟩,⟨(R u49 Z2542 49),Z7444,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3680⟩,⟨⟨(R Z940 u17 17),(R (R Z5024 u76 76) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1930,Z6808,Z1930,Z1930⟩,⟨Z2871,Z7589,Z2871,Z2871⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4078 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z982 18),Z5215,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2001,Z6841,Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z7622 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4478 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1261 u17 17),(R Z5480 u102 102),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u44 Z2148 44),(R Z7000 u122 122),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3249 127),(R Z7791 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4747 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,Z5702,Z1479,Z1479⟩,⟨(R u78 Z2384 78),(R Z7157 u122 122),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3498⟩,⟨⟨(R u78 Z719 78),Z4902,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1765,Z6722,Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z7520 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5259 u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u36 Z2035 36),(R Z6878 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7688,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4540,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u18 Z1305 18),(R Z5520 u90 90),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2197 44),(R Z7036 u122 122),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3268 63),Z7821,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z485 u14 14),Z4802,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u86 Z1528 86),Z5737,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2478,Z7321,Z2478,Z2478⟩,Z3572⟩,⟨⟨(R u79 Z748 79),(R Z4965 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1824 36),Z6746,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2744 113),(R Z7539 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4344,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5294,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2064,Z6919,Z2064,Z2064⟩,⟨(R u127 Z3151 127),(R Z7727 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4628,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z5566 u90 90),Z1376,Z1376⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7099,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3320⟩,⟨⟨(R u44 Z581 44),(R Z4825 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5803 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z7381,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4999 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,(R Z6793 u88 88),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R (R Z7563 u88 88) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩⟩,⟨⟨⟨Z158,(R Z4402 u90 90),Z158,Z158⟩,⟨Z1181,Z5432,Z1181,Z1181⟩,⟨Z2110,Z6967,Z2110,Z2110⟩,⟨Z3200,Z7752,Z3200,Z3200⟩⟩,⟨⟨Z386,Z4698,Z386,Z386⟩,⟨Z1408,(R Z5620 u102 102),Z1408,Z1408⟩,⟨Z2347,Z7129,Z2347,Z2347⟩,Z3399⟩,⟨⟨(R u78 Z703 78),(R Z4870 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5851,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7488 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3688⟩,⟨⟨Z950,(R Z5032 u76 76),Z950,Z950⟩,⟨Z1934,Z6812,Z1934,Z1934⟩,⟨Z2880,Z7599,Z2880,Z2880⟩,(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4088 u76 76) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z986 18),(R Z5223 u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2009,Z6850,Z2009,Z2009⟩,⟨(R u113 Z2958 113),(R Z7630 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4502,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1283 u90 90),Z5489,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2152 44),(R Z7013 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3253 127),Z7799,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4770 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5718 u102 102),Z1491,Z1491⟩,⟨(R u78 Z2393 78),(R Z7169 u122 122),(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3517⟩,⟨⟨(R u78 Z723 78),(R (R Z4928 u76 76) u102 102),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1785,(R Z6730 u122 122),Z1785,Z1785⟩,⟨(R Z2669 u60 60),(R Z7524 u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4238,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),Z5265,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2039,Z6885,Z2039,Z2039⟩,⟨(R u127 Z3056 127),Z7693,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4552,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1341,(R (R Z5533 u90 90) u102 102),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R Z7083 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7829 u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z512,Z4810,Z512,Z512⟩,⟨(R u78 Z1536 78),Z5746,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2504,Z7330,Z2504,Z2504⟩,Z3579⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6768,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2764,(R Z7544 u88 88),Z2764,Z2764⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4356,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5302,Z1141,Z1141⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6949 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z3162 127),(R Z7732 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4646,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R Z5574 u90 90),Z1389,Z1389⟩,⟨Z2303,(R Z7106 u122 122),Z2303,Z2303⟩,Z3328⟩,⟨⟨(R u15 Z631 15),Z4838,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1628,(R Z5813 u102 102),Z1628,Z1628⟩,⟨(R u113 Z2533 113),(R Z7397 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3639⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5006 u76 76),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1918 u102 102),(R Z6797 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z7567,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3885⟩⟩,⟨⟨⟨Z162,(R Z4418 u90 90),Z162,Z162⟩,⟨Z1190,Z5451,Z1190,Z1190⟩,⟨Z2133,(R Z6979 u116 116),Z2133,Z2133⟩,⟨Z3223,(R Z7758 u122 122),Z3223,Z3223⟩⟩,⟨⟨Z397,Z4720,Z397,Z397⟩,⟨(R u124 Z1427 124),Z5643,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2351,(R Z7134 u116 116),Z2351,Z2351⟩,Z3434⟩,⟨⟨(R u78 Z707 78),Z4876,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6090 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7494 u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3733⟩,⟨⟨Z965,(R Z5039 u76 76),Z965,Z965⟩,⟨Z1938,(R Z6817 u122 122),Z1938,Z1938⟩,⟨Z2885,(R Z7604 u122 122),Z2885,Z2885⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4106 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R Z5229 u90 90),Z1004,Z1004⟩,⟨Z2027,(R Z6860 u116 116),Z2027,Z2027⟩,⟨(R Z2986 u60 60),(R Z7640 u116 116),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4522,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1293 18),Z5499,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2171,Z7020,Z2171,Z2171⟩,⟨(R u127 Z3258 127),(R Z7805 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z462,Z4777,Z462,Z462⟩,⟨Z1496,(R Z5722 u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7293 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536⟩,⟨⟨(R u15 Z732 15),(R Z4934 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z6735,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R Z7529 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4314 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5279 u102 102),Z1075,Z1075⟩,⟨(R u36 Z2043 36),Z6891,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u124 (R (R Z3119 u116 116) u122 122) 124),(R Z7702 u116 116),(R u124 (R (R Z3119 u116 116) u122 122) 124),(R u124 (R (R Z3119 u116 116) u122 122) 124)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4598 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1361,(R Z5541 u90 90),Z1361,Z1361⟩,⟨(R u44 Z2243 44),(R Z7087 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7837 u116 116),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4815 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5789 u102 102),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u49 Z2514 49),Z7346,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3593⟩,⟨⟨(R u15 Z767 15),(R (R Z4976 u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6775,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u86 Z2783 86),(R (R Z7549 u88 88) u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4370 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,Z5309,Z1154,Z1154⟩,⟨(R Z2081 u100 100),(R Z6953 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3175,Z7741,Z3175,Z3175⟩⟩,⟨⟨Z374,Z4664,Z374,Z374⟩,⟨Z1394,(R Z5583 u90 90),Z1394,Z1394⟩,⟨Z2319,Z7120,Z2319,Z2319⟩,Z3352⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4850 u102 102),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1644,Z5828,Z1644,Z1644⟩,⟨(R u113 Z2537 113),Z7413,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3668⟩,⟨⟨Z917,(R Z5011 u76 76),Z917,Z917⟩,⟨Z1925,(R (R Z6803 u88 88) u116 116),Z1925,Z1925⟩,⟨(R u127 Z2850 127),Z7581,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3982⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4444,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1200,Z5460,Z1200,Z1200⟩,⟨(R u44 Z2137 44),Z6988,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3227,(R Z7766 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4737 u76 76) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨Z2360,(R Z7142 u116 116),Z2360,Z2360⟩,Z3465⟩,⟨⟨(R u78 Z711 78),Z4885,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1712,(R Z6618 u116 116),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z7505 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3741⟩,⟨⟨Z970,(R Z5047 u76 76),Z970,Z970⟩,⟨Z1942,Z6830,Z1942,Z1942⟩,⟨(R Z2909 u88 88),(R Z7609 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R Z5208 u90 90),Z977,Z977⟩,⟨Z1977,Z6837,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z7616,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,Z4458,Z194,Z194⟩,⟨(R Z1205 u22 22),(R Z5475 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2145,Z6997,Z2145,Z2145⟩,⟨(R u63 Z3238 63),(R Z7779 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4744 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z5677 u102 102),Z1470,Z1470⟩,⟨(R u78 Z2378 78),(R Z7151 u122 122),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3493⟩,⟨⟨(R u78 Z716 78),Z4897,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6718,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z7515 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5238 u102 102),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2032,(R Z6868 u122 122),Z2032,Z2032⟩,⟨(R Z2991 u60 60),(R Z7657 u116 116),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4534,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u18 Z1302 18),(R Z5514 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7033 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3264,(R Z7817 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z482 u14 14),(R Z4799 u90 90),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1504,Z5732,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7313 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3547⟩,⟨⟨(R u79 Z744 79),(R Z4961 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1821 36),Z6740,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),(R (R Z7536 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5288,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2048 36),(R Z6898 u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3127 63),(R Z7715 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4618 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R (R Z5558 u90 90) u102 102),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7096,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3300 127),(R (R Z7850 u116 116) u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4821 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5798 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R Z7374 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R u79 Z792 79),(R Z4990 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6784,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2800 u102 102),(R (R Z7556 u88 88) u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3874⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4396 u90 90),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1177 u88 88),(R Z5427 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,Z6960,Z2107,Z2107⟩,⟨Z3196,(R Z7747 u122 122),Z3196,Z3196⟩⟩,⟨⟨Z379,Z4684,Z379,Z379⟩,⟨Z1402,Z5605,Z1402,Z1402⟩,⟨Z2343,Z7126,Z2343,Z2343⟩,Z3392⟩,⟨⟨(R u79 Z659 79),Z4858,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),Z5840,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),Z7446,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3682⟩,⟨⟨(R Z941 u17 17),(R (R Z5025 u76 76) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,⟨Z2872,Z7590,Z2872,Z2872⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z983 18),Z5218,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2002,(R Z6845 u116 116),Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R Z7627 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4482,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z5481,Z1274,Z1274⟩,⟨(R u44 Z2149 44),(R Z7006 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3250 127),Z7792,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4748 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,Z5704,Z1480,Z1480⟩,⟨Z2386,(R Z7160 u116 116),Z2386,Z2386⟩,Z3500⟩,⟨⟨(R u78 Z720 78),(R Z4922 u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u36 Z1770 36),Z6723,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),(R (R Z7521 u88 88) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4210,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5261,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u36 Z2036 36),(R Z6881 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7689,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4542,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u18 Z1306 18),(R (R Z5523 u90 90) u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2230,(R Z7054 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3272 63),(R Z7822 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4804 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1529 78),Z5739,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2494,Z7322,Z2494,Z2494⟩,Z3574⟩,⟨⟨(R u79 Z751 79),(R (R Z4966 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6747 u122 122),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2745 113),(R Z7540 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4348,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5295,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2065,(R Z6929 u116 116),Z2065,Z2065⟩,⟨(R u127 Z3152 127),(R Z7729 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4630,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z5568 u90 90),Z1381,Z1381⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7100,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3321⟩,⟨⟨Z586,Z4827,Z586,Z586⟩,⟨Z1606,(R Z5804 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R Z7382 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5001 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,(R Z6794 u88 88),Z1896,Z1896⟩,⟨(R u63 Z2820 63),(R (R Z7564 u88 88) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4406 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1187,(R Z5434 u102 102),Z1187,Z1187⟩,⟨Z2112,(R Z6968 u116 116),Z2112,Z2112⟩,⟨Z3201,(R Z7753 u122 122),Z3201,Z3201⟩⟩,⟨⟨Z390,Z4710,Z390,Z390⟩,⟨Z1411,(R Z5621 u102 102),Z1411,Z1411⟩,⟨Z2348,Z7130,Z2348,Z2348⟩,Z3417⟩,⟨⟨(R u78 Z704 78),(R Z4872 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5857,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7490 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3697⟩,⟨⟨Z951,(R Z5033 u76 76),Z951,Z951⟩,⟨Z1935,Z6814,Z1935,Z1935⟩,⟨Z2882,Z7601,Z2882,Z2882⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R Z5224 u90 90),Z988,Z988⟩,⟨Z2013,(R Z6853 u116 116),Z2013,Z2013⟩,⟨(R Z2961 u122 122),(R (R Z7631 u116 116) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4510,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1285 u90 90),Z5490,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,Z7014,Z2155,Z2155⟩,⟨(R u127 Z3254 127),(R Z7800 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4772,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R Z5719 u102 102),Z1493,Z1493⟩,⟨(R Z2395 u102 102),(R Z7170 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3521⟩,⟨⟨(R u15 Z726 15),(R Z4930 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,Z6732,Z1809,Z1809⟩,⟨Z2700,(R Z7525 u88 88),Z2700,Z2700⟩,Z3774⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4240,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u86 Z1053 86),Z5267,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2040,(R Z6887 u88 88),Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R Z7694 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z4590 u102 102),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1355,(R Z5535 u90 90),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R Z7084 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3292 127),(R Z7830 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4812,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z5747,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R Z2505 u108 108),(R Z7331 u122 122),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3582⟩,⟨⟨(R u15 Z764 15),(R (R Z4972 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1830 36),Z6769,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2767,(R (R Z7545 u88 88) u122 122),Z2767,Z2767⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4358,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z5303,Z1142,Z1142⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6950 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3163 127),Z7734,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,Z4652,Z349,Z349⟩,⟨Z1390,(R Z5577 u90 90),Z1390,Z1390⟩,⟨Z2304,Z7111,Z2304,Z2304⟩,Z3335⟩,⟨⟨(R u15 Z634 15),(R Z4840 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R Z5815 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z7400 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5007 u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1919 u102 102),(R Z6798 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),(R Z7577 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3886⟩⟩,⟨⟨⟨Z173,Z4422,Z173,Z173⟩,⟨Z1191,(R Z5455 u102 102),Z1191,Z1191⟩,⟨Z2134,(R Z6981 u122 122),Z2134,Z2134⟩,⟨(R Z3224 u122 122),(R Z7763 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4726,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u124 Z1429 124),Z5647,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2354,Z7135,Z2354,Z2354⟩,Z3437⟩,⟨⟨(R u78 Z708 78),Z4879,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6158 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3735⟩,⟨⟨Z966,(R Z5041 u76 76),Z966,Z966⟩,⟨Z1939,(R Z6826 u116 116),Z1939,Z1939⟩,⟨Z2899,Z7605,Z2899,Z2899⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5231 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2028,(R Z6862 u122 122),Z2028,Z2028⟩,⟨(R Z2987 u60 60),(R Z7642 u122 122),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z244,Z4524,Z244,Z244⟩,⟨(R u18 Z1296 18),Z5503,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2180,(R Z7021 u122 122),Z2180,Z2180⟩,⟨(R u127 Z3259 127),(R Z7812 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z469,Z4778,Z469,Z469⟩,⟨Z1497,(R Z5724 u102 102),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7307 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3540⟩,⟨⟨(R u15 Z735 15),(R Z4936 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),Z6736,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7530 u88 88) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1110 86),(R Z5280 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,⟨(R u124 (R (R (R Z3121 u108 108) u116 116) u122 122) 124),Z7706,(R u124 (R (R (R Z3121 u108 108) u116 116) u122 122) 124),(R u124 (R (R (R Z3121 u108 108) u116 116) u122 122) 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4600 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,(R (R Z5552 u90 90) u102 102),Z1362,Z1362⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7088 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7839 u122 122),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4817 u90 90) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5792 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z7353,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3595⟩,⟨⟨(R u15 Z768 15),(R (R Z4978 u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1834 36),(R Z6776 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u86 Z2788 86),(R Z7550 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4374 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,Z5311,Z1155,Z1155⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6955 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3177,Z7742,Z3177,Z3177⟩⟩,⟨⟨Z375,Z4672,Z375,Z375⟩,⟨Z1395,(R Z5585 u90 90),Z1395,Z1395⟩,⟨Z2326,Z7121,Z2326,Z2326⟩,Z3372⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4852,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1645,Z5832,Z1645,Z1645⟩,⟨(R u113 Z2538 113),Z7416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3671⟩,⟨⟨Z922,(R (R Z5021 u76 76) u102 102),Z922,Z922⟩,⟨Z1927,(R Z6804 u88 88),Z1927,Z1927⟩,⟨(R u127 Z2852 127),Z7584,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3990⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4446,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1201,Z5461,Z1201,Z1201⟩,⟨(R u44 Z2138 44),(R Z6989 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3228 u122 122),(R (R Z7767 u116 116) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4738 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1452,Z5662,Z1452,Z1452⟩,⟨Z2362,Z7143,Z2362,Z2362⟩,Z3467⟩,⟨⟨(R u78 Z712 78),Z4886,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u36 Z1723 36),(R Z6662 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2598 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3756⟩,⟨⟨(R u18 Z971 18),(R Z5048 u76 76),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1943,Z6831,Z1943,Z1943⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7611 u122 122),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4066 u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,Z5211,Z980,Z980⟩,⟨Z1978,(R Z6838 u122 122),Z1978,Z1978⟩,⟨(R u49 Z2927 49),(R Z7617 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4470,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R Z5477 u102 102),Z1235,Z1235⟩,⟨Z2146,(R Z6998 u116 116),Z2146,Z2146⟩,⟨(R u63 Z3247 63),(R Z7781 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4745 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5679 u102 102),Z1471,Z1471⟩,⟨Z2380,Z7154,Z2380,Z2380⟩,Z3495⟩,⟨⟨(R u78 Z717 78),Z4898,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R Z1762 u100 100),Z6720,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),(R Z7518 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4198 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5247,Z1023,Z1023⟩,⟨Z2033,(R Z6871 u116 116),Z2033,Z2033⟩,⟨Z3018,(R Z7672 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u22 22),Z4536,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u18 Z1303 18),(R Z5517 u90 90),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2189,(R Z7034 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3266 63),Z7819,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z483,Z4800,Z483,Z483⟩,⟨Z1507,Z5734,Z1507,Z1507⟩,⟨Z2454,(R (R Z7317 u88 88) u116 116),Z2454,Z2454⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R Z4962 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1822 36),Z6741,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),(R Z7537 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3826⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4338,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5289,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2049 36),Z6899,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3128 63),Z7716,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4622,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z5562 u90 90),Z1371,Z1371⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7097,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3317,(R Z7851 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z579,(R Z4822 u90 90),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5799 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z7379,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617⟩,⟨⟨(R u79 Z793 79),(R Z4991 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z6790 u116 116),Z1871,Z1871⟩,⟨Z2806,(R (R Z7561 u88 88) u116 116),Z2806,Z2806⟩,Z3875⟩⟩,⟨⟨⟨Z152,(R Z4398 u90 90),Z152,Z152⟩,⟨(R Z1179 u88 88),(R Z5428 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,Z6962,Z2108,Z2108⟩,⟨Z3198,Z7750,Z3198,Z3198⟩⟩,⟨⟨Z380,Z4690,Z380,Z380⟩,⟨Z1405,Z5607,Z1405,Z1405⟩,⟨Z2344,(R Z7127 u122 122),Z2344,Z2344⟩,Z3395⟩,⟨⟨(R u79 Z660 79),(R Z4868 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),Z5844,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7450 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3684⟩,⟨⟨Z948,(R (R Z5026 u76 76) u102 102),Z948,Z948⟩,⟨Z1932,Z6810,Z1932,Z1932⟩,⟨Z2875,(R Z7594 u116 116),Z2875,Z2875⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4086 u76 76) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z984 18),Z5219,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2004,(R Z6847 u122 122),Z2004,Z2004⟩,⟨(R u113 Z2955 113),Z7628,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,Z5485,Z1277,Z1277⟩,⟨(R u44 Z2150 44),Z7009,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3251 127),(R (R Z7795 u116 116) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4750 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,Z5706,Z1482,Z1482⟩,⟨(R u78 Z2387 78),(R Z7162 u122 122),(R u78 Z2387 78),(R u78 Z2387 78)⟩,Z3506⟩,⟨⟨(R u78 Z721 78),(R (R Z4923 u76 76) u90 90),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u36 Z1771 36),(R Z6728 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2645 u116 116),(R Z7522 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4218 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5262,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u36 Z2037 36),(R (R Z6882 u116 116) u122 122),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7690,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4544,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u18 Z1308 18),(R Z5528 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2231,(R Z7065 u116 116),Z2231,Z2231⟩,⟨(R u63 Z3273 63),(R Z7827 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4806,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5740,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2502 u108 108),Z7324,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3575⟩,⟨⟨(R u79 Z754 79),(R (R Z4967 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6765 u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2753,(R Z7542 u88 88),Z2753,Z2753⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2066,(R Z6931 u122 122),Z2066,Z2066⟩,⟨(R u127 Z3153 127),(R Z7730 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4634,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z5569 u90 90),Z1382,Z1382⟩,⟨Z2295,(R Z7104 u116 116),Z2295,Z2295⟩,Z3325⟩,⟨⟨Z618,(R Z4829 u102 102),Z618,Z618⟩,⟨Z1617,(R Z5807 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2531 113),(R Z7392 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5003 u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z6795 u88 88),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4408 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1188,Z5440,Z1188,Z1188⟩,⟨Z2115,Z6969,Z2115,Z2115⟩,⟨Z3212,Z7755,Z3212,Z3212⟩⟩,⟨⟨Z392,Z4712,Z392,Z392⟩,⟨(R Z1420 u60 60),(R Z5622 u102 102),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2349,Z7131,Z2349,Z2349⟩,Z3418⟩,⟨⟨(R u78 Z705 78),(R Z4873 u102 102),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z7491 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3704⟩,⟨⟨Z960,(R Z5035 u76 76),Z960,Z960⟩,⟨Z1936,(R Z6815 u116 116),Z1936,Z1936⟩,⟨Z2883,(R Z7602 u116 116),Z2883,Z2883⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4098 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5226 u90 90) u102 102),Z989,Z989⟩,⟨Z2024,Z6854,Z2024,Z2024⟩,⟨Z2972,(R Z7632 u122 122),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z233 65),(R Z4518 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1286 u90 90),Z5491,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,Z7018,Z2156,Z2156⟩,⟨(R u127 Z3256 127),Z7801,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4773,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R Z5720 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7171 u116 116) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3524⟩,⟨⟨(R u15 Z728 15),(R Z4931 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),Z6733,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R Z7527 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4242,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u86 Z1057 86),(R Z5277 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u36 Z2041 36),Z6888,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3063 127),(R Z7696 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4594 u102 102),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1356,(R Z5538 u90 90),Z1356,Z1356⟩,⟨(R Z2240 u108 108),(R Z7085 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7831 u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4813 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1541 86),Z5749,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2509 49),(R Z7340 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3589⟩,⟨⟨(R u15 Z765 15),(R (R Z4974 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1831 36),Z6770,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2776 u22 22),(R Z7546 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1151,Z5306,Z1151,Z1151⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6951 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3165 127),(R Z7738 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,Z4656,Z353,Z353⟩,⟨Z1392,(R Z5580 u90 90),Z1392,Z1392⟩,⟨Z2316,Z7118,Z2316,Z2316⟩,Z3341⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4846,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1630,Z5819,Z1630,Z1630⟩,⟨(R u113 Z2535 113),(R Z7404 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5008 u76 76),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1920 u102 102),(R Z6799 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z7578,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3907⟩⟩,⟨⟨⟨Z179,Z4426,Z179,Z179⟩,⟨Z1192,Z5456,Z1192,Z1192⟩,⟨Z2135,Z6983,Z2135,Z2135⟩,⟨(R Z3225 u122 122),Z7764,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4734 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1438 124),(R Z5654 u102 102),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2356,(R Z7136 u122 122),Z2356,Z2356⟩,Z3460⟩,⟨⟨(R u78 Z709 78),Z4882,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6359 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z7499 u88 88),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,Z3738⟩,⟨⟨Z967,(R Z5043 u76 76),Z967,Z967⟩,⟨Z1940,(R Z6828 u122 122),Z1940,Z1940⟩,⟨(R (R Z2907 u88 88) u116 116),Z7606,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4110 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5232 u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2029,Z6865,Z2029,Z2029⟩,⟨(R Z2988 u60 60),Z7643,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z247,Z4528,Z247,Z247⟩,⟨(R u18 Z1297 18),Z5505,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7024 u116 116),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3260 127),Z7813,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z473,Z4780,Z473,Z473⟩,⟨Z1499,Z5728,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7308 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3542⟩,⟨⟨(R u15 Z741 15),(R Z4955 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z6737,Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z7532 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1111 86),(R Z5281 u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2045,Z6893,Z2045,Z2045⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),Z7708,(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4606 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z5554 u90 90) u102 102),Z1364,Z1364⟩,⟨(R u44 Z2246 44),(R (R Z7092 u88 88) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7841 u116 116) u122 122),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4818 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5793 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z7355,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4980 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6778 u122 122),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u86 Z2792 86),(R (R Z7551 u88 88) u122 122),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4378 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z5420 u90 90),Z1167,Z1167⟩,⟨Z2083,(R (R Z6956 u88 88) u116 116),Z2083,Z2083⟩,⟨Z3185,Z7744,Z3185,Z3185⟩⟩,⟨⟨Z376,Z4678,Z376,Z376⟩,⟨Z1397,(R Z5589 u102 102),Z1397,Z1397⟩,⟨Z2328,Z7122,Z2328,Z2328⟩,Z3375⟩,⟨⟨(R u79 Z656 79),Z4853,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),Z5834,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2540 113),(R Z7422 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3672⟩,⟨⟨Z927,(R (R Z5022 u76 76) u102 102),Z927,Z927⟩,⟨Z1928,(R (R Z6805 u88 88) u122 122),Z1928,Z1928⟩,⟨Z2855,(R Z7587 u122 122),Z2855,Z2855⟩,Z3992⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4448,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1202,Z5463,Z1202,Z1202⟩,⟨(R u44 Z2139 44),(R Z6991 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3229 u122 122),(R Z7768 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z406,(R Z4739 u76 76),Z406,Z406⟩,⟨Z1464,(R Z5673 u102 102),Z1464,Z1464⟩,⟨Z2365,(R Z7144 u122 122),Z2365,Z2365⟩,Z3488⟩,⟨⟨(R u78 Z713 78),Z4888,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1737,(R (R Z6706 u116 116) u122 122),Z1737,Z1737⟩,⟨(R u49 Z2606 49),(R (R Z7511 u88 88) u122 122),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3758⟩,⟨⟨(R u18 Z972 18),(R Z5050 u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1944,Z6832,Z1944,Z1944⟩,⟨(R (R Z2911 u88 88) u116 116),Z7612,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23821 ok23821)
