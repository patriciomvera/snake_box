import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s10646 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 64327403610195) (lf 79171279978512) (lf 8707908131370195288106)) (node (lf 1220741) (lf 1585320401457315872) (lf 819749693805658152) (lf 1220741)) (node (lf 8486322024707295297670) (lf 202317723713640) (lf 109959216627784) (lf 8486322024707295297670)) (node (lf 94905178124558541550665754) (lf 3424599) (lf 134150351650836) (lf 94905178124558541550665754))) (node (node (lf 11074183301) (lf 118211594469526) (lf 79172890951696) (lf 16375513144)) (node (lf 1212552) (lf 7315726437) (lf 95665833492520) (lf 1212552)) (node (lf 8633913991695816810658) (lf 13872496543863466164312) (lf 11140849702) (lf 8633913991695816810658)) (node (lf 581699) (lf 3375473) (lf 8560054952304818077732) (lf 581699))) (node (node (lf 352267) (lf 120960977617050) (lf 85769423487004) (lf 1099005860212703292)) (node (lf 85837127663781805736280084) (lf 127558852591782) (lf 7896026213243641315372) (lf 85837127663781805736280084)) (node (lf 129753983303844) (lf 3187075) (lf 738665111585325064) (lf 129753983303844)) (node (lf 57730333745223) (lf 95660598951971) (lf 1044925280483475492) (lf 57730333745223))) (node (node (lf 11745222791) (lf 8389369941) (lf 963856087936303132) (lf 134155183489116)) (node (lf 1400995) (lf 68727060930667) (lf 94566053969964) (lf 1400995)) (node (lf 12013838485) (lf 3244331) (lf 1062924286098341896) (lf 12013838485)) (node (lf 893021) (lf 13087211604) (lf 134151559610406) (lf 893021)))) (node (node (node (lf 1138823) (lf 64327672078421) (lf 774698306382430224) (lf 5906071608)) (node (lf 1237139) (lf 1925349) (lf 94563637493800) (lf 1237139)) (node (lf 31338833174537) (lf 16443662515) (lf 119855089664084) (lf 31338833174537)) (node (lf 12550815914) (lf 3342685) (lf 747687701855387684) (lf 12550815914))) (node (node (lf 4765048839) (lf 66526963769431) (lf 963849493416689680) (lf 1098999263142838328)) (node (lf 10537361555) (lf 7852564517) (lf 109959216431144) (lf 10537361555)) (node (lf 33538124898341) (lf 8389615675) (lf 13288333382) (lf 33538124898341)) (node (lf 1663171) (lf 3252619) (lf 990882084149461028) (lf 1663171))) (node (node (lf 13624270987) (lf 53332555817045) (lf 774704905868115996) (lf 120959835799626)) (node (lf 270359) (lf 66528037642281) (lf 900814489111822380) (lf 270359)) (node (lf 11745452199) (lf 3375389) (lf 747672308692598792) (lf 11745452199)) (node (lf 13490512009) (lf 109964249595944) (lf 8707908128071660404772) (lf 13490512009))) (node (node (lf 3422724115) (lf 105181121531399715726983196) (lf 85769960718364) (lf 1044943972181147718)) (node (lf 88255274378863047984037892) (lf 7584194605) (lf 95665565368366) (lf 88255274378863047984037892)) (node (lf 11946721428) (lf 3424567) (lf 120955406614536) (lf 11946721428)) (node (lf 113813011087502) (lf 702640709391581200) (lf 8707908129171172032550) (lf 113813011087502)))) (node (node (node (lf 1597587) (lf 48934106587207) (lf 783705506442493968) (lf 134148203708472)) (node (lf 12282159251) (lf 1925351) (lf 94566053412904) (lf 12282159251)) (node (lf 57728185999397) (lf 16443654372) (lf 8322482260) (lf 57728185999397)) (node (lf 68723570860077) (lf 3440993) (lf 8117315080136474017828) (lf 68723570860077))) (node (node (lf 13355835527) (lf 66526426865737) (lf 79173159682064) (lf 14764703804)) (node (lf 12550627475) (lf 16443613413) (lf 8322187304) (lf 12550627475)) (node (lf 59927477723179) (lf 68727329366077) (lf 14764728412) (lf 59927477723179)) (node (lf 98531217821735768226848834) (lf 3219847) (lf 90165859549220) (lf 98531217821735768226848834))) (node (node (lf 909820593553129611) (lf 51133398294557) (lf 783712104586002460) (lf 120960372670546)) (node (lf 10335993998) (lf 128108541542600) (lf 900814491527741484) (lf 10335993998)) (node (lf 1433745) (lf 3178789) (lf 8707610875103090622472) (lf 1433745)) (node (lf 99740291233317385788735498) (lf 13087244328) (lf 91265371144230) (lf 99740291233317385788735498))) (node (node (lf 14161191059) (lf 14832844956) (lf 981870487116922908) (lf 1062977062656868440)) (node (lf 30239724216359) (lf 130307833233580) (lf 102262903865402) (lf 30239724216359)) (node (lf 93696104730989123407855638) (lf 3350935) (lf 91269397528596) (lf 93696104730989123407855638)) (node (lf 1638544) (lf 702640712344371216) (lf 1062942977796014122) (lf 1638544)))) (node (node (node (lf 172037) (lf 118211661586583) (lf 819734302656217104) (lf 720952)) (node (lf 10067542152) (lf 1925315) (lf 95663149137960) (lf 10067542152)) (node (lf 90068884478223274941366282) (lf 66528306077785) (lf 8322482288) (lf 90068884478223274941366282)) (node (lf 516155) (lf 3162467) (lf 765702100364902436) (lf 516155))) (node (node (lf 1122313) (lf 104576584825608357357895706) (lf 85767544438812) (lf 127550328864828)) (node (lf 14698373275) (lf 7047274535) (lf 8322285608) (lf 14698373275)) (node (lf 7315365933) (lf 14020088513050675216444) (lf 6125057697579801018376) (lf 7315365933)) (node (lf 8486430125394151096454) (lf 3383707) (lf 127554355527716) (lf 8486430125394151096454))) (node (node (lf 368669) (lf 53332555767837) (lf 819740902410338332) (lf 15838576728)) (node (lf 319523) (lf 7315742763) (lf 963864884700430380) (lf 319523)) (node (lf 12550856883) (lf 3162407) (lf 74770817679368) (lf 12550856883)) (node (lf 1053955576127045770) (lf 107213927120940) (lf 1098969576328593446) (lf 1053955576127045770))) (node (node (lf 1220629) (lf 778327) (lf 85769960816668) (lf 1220629)) (node (lf 819750800901554310) (lf 7584211023) (lf 109959216529480) (lf 819750800901554310)) (node (lf 12282282134) (lf 3162443) (lf 115458653700116) (lf 12282282134)) (node (lf 981902380672499858) (lf 702640714760290320) (lf 11409227818) (lf 981902380672499858))))) (node (node (node (node (lf 1106053) (lf 48933972369429) (lf 79172353720336) (lf 9003074050948594499626)) (node (lf 1237015) (lf 876645) (lf 837764092583575592) (lf 1237015)) (node (lf 31338833174565) (lf 202317723697256) (lf 981897974907617358) (lf 31338833174565)) (node (lf 94905178124558541550600218) (lf 3293529) (lf 990873288056700948) (lf 94905178124558541550600218))) (node (node (lf 1105927) (lf 53332287348821) (lf 79173159387152) (lf 127550328864824)) (node (lf 1269787) (lf 7047258149) (lf 102260219002920) (lf 1269787)) (node (lf 8633859947400709554314) (lf 8389615731) (lf 11409285162) (lf 8633859947400709554314)) (node (lf 614467) (lf 3457393) (lf 90163980468260) (lf 614467))) (node (node (lf 614411) (lf 120960977551514) (lf 85770228793372) (lf 1099008059235991612)) (node (lf 121506572230805) (lf 1908841) (lf 819749696624312364) (lf 121506572230805)) (node (lf 1433647) (lf 3293443) (lf 8560027915313891016712) (lf 1433647)) (node (lf 57729259986953) (lf 95662008287272) (lf 1062939679261392932) (lf 57729259986953))) (node (node (lf 13892968591) (lf 6241820701) (lf 981870486714220572) (lf 129757942218856)) (node (lf 1466531) (lf 68727060930661) (lf 94566322470956) (lf 1466531)) (node (lf 16443138213) (lf 3309867) (lf 1098953083654176776) (lf 16443138213)) (node (lf 1695823) (lf 117660831187030) (lf 990883183661350950) (lf 1695823)))) (node (node (node (lf 1597575) (lf 51133264076821) (lf 774698308261478416) (lf 120952453562424)) (node (lf 1237127) (lf 1990885) (lf 963864884028997672) (lf 1237127)) (node (lf 57728185999399) (lf 16309182643) (lf 7516979284) (lf 57728185999399)) (node (lf 12550815898) (lf 3318163) (lf 747687702123823140) (lf 12550815898))) (node (node (lf 11208302727) (lf 66526426882121) (lf 79172354179088) (lf 1062977062656868408)) (node (lf 10537361547) (lf 15906709733) (lf 117653516222504) (lf 10537361547)) (node (lf 3020251173) (lf 8255135803) (lf 13556768842) (lf 3020251173)) (node (lf 1728707) (lf 3424633) (lf 1044925280483213348) (lf 1728707))) (node (node (lf 11476885643) (lf 6510321755) (lf 774704906136551452) (lf 129755928952906)) (node (lf 86441664369572614215221262) (lf 62129453998121) (lf 7896107278036934131756) (lf 86441664369572614215221262)) (node (lf 11745419407) (lf 3391773) (lf 747672308961034248) (lf 11745419407)) (node (lf 15638012041) (lf 117660831105064) (lf 9003056033251550101540) (lf 15638012041))) (node (node (lf 10134659219) (lf 1810650) (lf 85770229153820) (lf 990902974870650954)) (node (lf 10773348921001831055364) (lf 8389500973) (lf 95665833803822) (lf 10773348921001831055364)) (node (lf 16376021156) (lf 3359035) (lf 129751499767816) (lf 16376021156)) (node (lf 13893181585) (lf 6346382602065745772560) (lf 93462515351594) (lf 13893181585)))) (node (node (node (lf 7158066364012550996100) (lf 65426781003847) (lf 783705507516235792) (lf 13288128568)) (node (lf 12282159239) (lf 1990887) (lf 94566321848360) (lf 12282159239)) (node (lf 57727112224777) (lf 8121147479) (lf 117655798153302) (lf 57727112224777)) (node (lf 68723570860061) (lf 3473761) (lf 8560036937906308562980) (lf 68723570860061))) (node (node (lf 11208417415) (lf 66526963769417) (lf 774704900767809564) (lf 15570108476)) (node (lf 14698111123) (lf 15906676901) (lf 117654187327528) (lf 14698111123)) (node (lf 7315234859) (lf 68727329235005) (lf 15570108511) (lf 7315234859)) (node (lf 98530627489893313900199942) (lf 3391869) (lf 990882084149493796) (lf 98530627489893313900199942))) (node (node (lf 3020136465) (lf 6241869853) (lf 783712105122873372) (lf 134154512400466)) (node (lf 6509830173) (lf 15638249672) (lf 963864884029325356) (lf 6509830173)) (node (lf 1417361) (lf 3260709) (lf 9002758780282980319240) (lf 1417361)) (node (lf 120410416439435) (lf 900814494413422636) (lf 990883183661088806) (lf 120410416439435))) (node (node (lf 12013723795) (lf 1810588) (lf 981870488727535644) (lf 1099008059235991640)) (node (lf 88859811084653856798556166) (lf 15906717868) (lf 927851480844189768) (lf 88859811084653856798556166)) (node (lf 100617327796375) (lf 3162439) (lf 8117315071340380995604) (lf 100617327796375)) (node (lf 50033618231379) (lf 7895909104260166680592) (lf 93464394432554) (lf 50033618231379)))) (node (node (node (lf 303109) (lf 118211594469526) (lf 963849490866536464) (lf 14764703800)) (node (lf 10067542152) (lf 1990819) (lf 981880382318559272) (lf 10067542152)) (node (lf 90068884532266470469812234) (lf 66528306077753) (lf 9127583752) (lf 90068884532266470469812234)) (node (lf 516151) (lf 3195235) (lf 765702100633337892) (lf 516151))) (node (node (lf 13490004103) (lf 121510733439179) (lf 963856087935942684) (lf 129749620555836)) (node (lf 4093878293) (lf 6912794663) (lf 8053981224) (lf 4093878293)) (node (lf 11611234469) (lf 1007727) (lf 6272631650169745866760) (lf 11611234469)) (node (lf 8486466154191170060422) (lf 3506559) (lf 129753378816036) (lf 8486466154191170060422))) (node (node (lf 1140973575) (lf 8389402717) (lf 837755300651417628) (lf 16375513176)) (node (lf 352291) (lf 7181262891) (lf 963864886311043116) (lf 352291)) (node (lf 16308953267) (lf 3211559) (lf 9127264264) (lf 16308953267)) (node (lf 1053962173196812426) (lf 963877534184423468) (lf 990883183661121574) (lf 1053962173196812426))) (node (node (lf 1243008891726479364) (lf 778319) (lf 85770229252124) (lf 1243008891726479364)) (node (lf 1035927981531652258) (lf 7584210991) (lf 963880277863219272) (lf 1035927981531652258)) (node (lf 66524279136297) (lf 3244363) (lf 9932832788) (lf 66524279136297)) (node (lf 1089988771729391762) (lf 774698303698042896) (lf 129753781469226) (lf 1089988771729391762))))) (node (node (node (node (lf 1138821) (lf 64327672045651) (lf 79172890591248) (lf 11945836594)) (node (lf 3691175955) (lf 106994141370981130044981282) (lf 900814488306286632) (lf 3691175955)) (node (lf 22542605918217) (lf 7852679251) (lf 117655797940308) (lf 22542605918217)) (node (lf 102816351084699) (lf 3359067) (lf 1044916484390453268) (lf 102816351084699))) (node (node (lf 2617319431) (lf 66526426882133) (lf 963849491537641488) (lf 1044956066809086008)) (node (lf 3959660571) (lf 7852630117) (lf 109956800512040) (lf 3959660571)) (node (lf 8633913991695749628042) (lf 8389615723) (lf 778296) (lf 8633913991695749628042)) (node (lf 680003) (lf 3482023) (lf 11006312484) (lf 680003))) (node (node (lf 5033517067) (lf 120410617757850) (lf 774704904257503260) (lf 13288276038)) (node (lf 10537353364) (lf 66528037642343) (lf 819749698234925100) (lf 10537353364)) (node (lf 11142328850567594852366) (lf 3457297) (lf 8707601867903835865096) (lf 11142328850567594852366)) (node (lf 57730333745161) (lf 107214061027368) (lf 1098968476817227812) (lf 57730333745161))) (node (node (lf 1224996691971784712) (lf 68725718556701) (lf 85768350105628) (lf 134155988795496)) (node (lf 1351717) (lf 8389533805) (lf 95663954755630) (lf 1351717)) (node (lf 16443138197) (lf 3326251) (lf 9127297032) (lf 16443138197)) (node (lf 13893198023) (lf 117660831383638) (lf 1044926379995103270) (lf 13893198023)))) (node (node (node (lf 1204363) (lf 64327403610133) (lf 774698308798349328) (lf 127550328635448)) (node (lf 1499287) (lf 1876163) (lf 94564442800168) (lf 1499287)) (node (lf 57727112241161) (lf 2007157) (lf 8053850196) (lf 57727112241161)) (node (lf 12550750362) (lf 3375457) (lf 91270471270436) (lf 12550750362))) (node (node (lf 13355786375) (lf 53332287332425) (lf 79172891050000) (lf 1099008059235991608)) (node (lf 12550643867) (lf 16443580645) (lf 6443139112) (lf 12550643867)) (node (lf 59926403964965) (lf 68727732019261) (lf 14093639762) (lf 59926403964965)) (node (lf 47834058006599) (lf 3449251) (lf 1062939679261130788) (lf 47834058006599))) (node (node (lf 13624369291) (lf 68725987057755) (lf 783712102706954268) (lf 134153975529546)) (node (lf 1269911) (lf 66527500509225) (lf 900814489917128748) (lf 1269911)) (node (lf 96218677297294) (lf 3490077) (lf 747672310840082440) (lf 96218677297294)) (node (lf 127556839325832) (lf 13087014952) (lf 91263492096038) (lf 127556839325832))) (node (node (lf 10403094675) (lf 14832844956) (lf 963856088607408156) (lf 1044956066809086040)) (node (lf 10773348923200854310916) (lf 15906717924) (lf 100062001266742) (lf 10773348923200854310916)) (node (lf 16376021140) (lf 3506491) (lf 1044909887320686600) (lf 16376021140)) (node (lf 13826064528) (lf 6420169578360718196752) (lf 11408965674) (lf 13826064528)))) (node (node (node (lf 73733) (lf 103367511432038939215151126) (lf 783705508053106704) (lf 13556596792)) (node (lf 14429905047) (lf 1892547) (lf 819750793317302312) (lf 14429905047)) (node (lf 57728185999369) (lf 8121147447) (lf 119855089713242) (lf 57728185999369)) (node (lf 68723570745373) (lf 3490145) (lf 8707610890496253411364) (lf 68723570745373))) (node (node (lf 13355901063) (lf 12691900407449987498056) (lf 783712100156768284) (lf 15838576700)) (node (lf 12550627467) (lf 16443547813) (lf 117655797940264) (lf 12550627467)) (node (lf 4094009381) (lf 68726792364093) (lf 15838576735) (lf 4094009381)) (node (lf 113812943986823) (lf 3416479) (lf 1044925280483246116) (lf 113812943986823))) (node (node (lf 237585) (lf 6510321749) (lf 783712105391308828) (lf 14764703832)) (node (lf 6509830161) (lf 15638233288) (lf 94564443127852) (lf 6509830161)) (node (lf 11678351504) (lf 3309861) (lf 8560054936911655288840) (lf 11678351504)) (node (lf 129206509461643) (lf 900827139401121836) (lf 1044926379994841126) (lf 129206509461643))) (node (node (lf 12013756563) (lf 794719) (lf 981870488995971100) (lf 9003074085033454960744)) (node (lf 88859811120682653817520134) (lf 15906668716) (lf 963880277192114248) (lf 88859811120682653817520134)) (node (lf 12282380454) (lf 3227975) (lf 9932570644) (lf 12282380454)) (node (lf 63227757764691) (lf 8043483056850111528976) (lf 990885382684377130) (lf 63227757764691)))) (node (node (node (lf 10000343173) (lf 14430126230) (lf 79171280338960) (lf 15570108472)) (node (lf 1228948) (lf 1597603) (lf 95663954444328) (lf 1228948)) (node (lf 102815948431499) (lf 66528305946681) (lf 9932890132) (lf 102815948431499)) (node (lf 516143) (lf 3342691) (lf 765702102512386084) (lf 516143))) (node (node (lf 13490004101) (lf 121510733373595) (lf 981870486713860124) (lf 134148203937852)) (node (lf 6241361941) (lf 15638257831) (lf 8322416680) (lf 6241361941)) (node (lf 15906218155) (lf 974959) (lf 738665109437841416) (lf 15906218155)) (node (lf 8486466157489704943750) (lf 107212047712272) (lf 134151425392676) (lf 8486466157489704943750))) (node (node (lf 3154255887) (lf 6510321693) (lf 900805693824106524) (lf 127558113624156)) (node (lf 1351843) (lf 15906726091) (lf 94566053838892) (lf 1351843)) (node (lf 12550824083) (lf 3227943) (lf 74772696727560) (lf 12550824083)) (node (lf 761931) (lf 117660831105108) (lf 11140792358) (lf 761931))) (node (node (lf 1220755) (lf 12986944728738600517664) (lf 85770229448732) (lf 1220755)) (node (lf 1035923583015338118) (lf 62129856946281) (lf 963880279473832008) (lf 1035923583015338118)) (node (lf 1531963) (lf 3162451) (lf 120956211920916) (lf 1531963)) (node (lf 1089990970752647314) (lf 783705503087001616) (lf 990885382684606506) (lf 1089990970752647314))))) (node (node (node (node (lf 1597573) (lf 64327135158293) (lf 79173159026704) (lf 491576)) (node (lf 5838921751) (lf 1892581) (lf 927836086473162792) (lf 5838921751)) (node (lf 57727112241189) (lf 16443662547) (lf 117656066375764) (lf 57727112241189)) (node (lf 102816283967642) (lf 3391835) (lf 8560280123490093989908) (lf 102816283967642))) (node (node (lf 4764803079) (lf 53332287348809) (lf 963849493148254224) (lf 1062970465587003448)) (node (lf 6107389979) (lf 7315693605) (lf 109957605818408) (lf 6107389979)) (node (lf 1417261) (lf 8389615707) (lf 778300) (lf 1417261)) (node (lf 1630403) (lf 3506545) (lf 90165859516452) (lf 1630403))) (node (node (lf 11476787339) (lf 1810525) (lf 774704905331245084) (lf 13556711498)) (node (lf 14765236378) (lf 66528037642313) (lf 837764095133827116) (lf 14765236378)) (node (lf 11142328850567594819598) (lf 3293461) (lf 9002749773083725561864) (lf 11142328850567594819598)) (node (lf 15638012103) (lf 107214866432040) (lf 8560280132286187012132) (lf 15638012103))) (node (node (lf 1187977) (lf 8389369885) (lf 85769423847452) (lf 134156257230956)) (node (lf 10773348923201055662114) (lf 68727060930605) (lf 95665028497454) (lf 10773348923201055662114)) (node (lf 16443023509) (lf 3359023) (lf 9127526408) (lf 16443023509)) (node (lf 13893165199) (lf 13087211616) (lf 8560280133385698639910) (lf 13893165199)))) (node (node (node (lf 1597579) (lf 64327672045589) (lf 783705505637187600) (lf 129749620326456)) (node (lf 1761431) (lf 1876131) (lf 94565516541992) (lf 1761431)) (node (lf 31338833158153) (lf 68727597867093) (lf 8322285652) (lf 31338833158153)) (node (lf 33539064438813) (lf 3408225) (lf 747687704002871332) (lf 33539064438813))) (node (node (lf 11208351879) (lf 66526963769429) (lf 79173159485456) (lf 720956)) (node (lf 14698127515) (lf 15638241445) (lf 8053751848) (lf 14698127515)) (node (lf 4094009387) (lf 68727329366109) (lf 778328) (lf 4094009387)) (node (lf 56630687948871) (lf 3187075) (lf 1098968476816965668) (lf 56630687948871))) (node (node (lf 13624500363) (lf 68725718605909) (lf 783712103512260636) (lf 14093582418)) (node (lf 1237135) (lf 15638249700) (lf 900814490990870572) (lf 1237135)) (node (lf 1433773) (lf 3359007) (lf 8560036922513145774088) (lf 1433773)) (node (lf 1663051) (lf 13087146024) (lf 11140530214) (lf 1663051))) (node (node (lf 12013707411) (lf 14832844956) (lf 963856090218020892) (lf 1098999263142838360)) (node (lf 1026915284114751620) (lf 130307833233580) (lf 102262903668794) (lf 1026915284114751620)) (node (lf 16375906452) (lf 3277117) (lf 8707908112678497615880) (lf 16375906452)) (node (lf 1687696) (lf 6862891436130552741904) (lf 1044928579018096682) (lf 1687696)))) (node (node (node (lf 2483101701) (lf 103367511432038939215052822) (lf 783705508321542160) (lf 14093533240)) (node (lf 10134659209) (lf 1990891) (lf 837765192095219752) (lf 10134659209)) (node (lf 1400875) (lf 7986667575) (lf 8322482272) (lf 1400875)) (node (lf 1423205656064114732) (lf 3514795) (lf 9002758795676143108132) (lf 1423205656064114732))) (node (node (lf 13356032135) (lf 104576584825608357357961242) (lf 837755296490520604) (lf 120952453791804)) (node (lf 14698111115) (lf 7047274567) (lf 8053850152) (lf 14698111115)) (node (lf 7315234853) (lf 14020088513050675347548) (lf 16375513183) (lf 7315234853)) (node (lf 7896134315035445444742) (lf 3359103) (lf 11006574628) (lf 7896134315035445444742))) (node (node (lf 368657) (lf 68725987057749) (lf 819740899725983772) (lf 15570108504)) (node (lf 303139) (lf 1925227) (lf 94566053740588) (lf 303139)) (node (lf 1466419) (lf 3326245) (lf 8707628889501600137224) (lf 1466419)) (node (lf 1053962173398212802) (lf 927848737165393964) (lf 1062940778772758566) (lf 1053962173398212802))) (node (node (lf 14161436819) (lf 778331) (lf 85769423945756) (lf 14161436819)) (node (lf 100617059360903) (lf 7584211047) (lf 109957605916744) (lf 100617059360903)) (node (lf 12282380438) (lf 3342663) (lf 81369766526996) (lf 12282380438)) (node (lf 102158438020456222141603906) (lf 702640713149677584) (lf 1098971775351881770) (lf 102158438020456222141603906)))) (node (node (node (lf 11074084997) (lf 14430027926) (lf 79172354080784) (lf 15838576696)) (node (lf 1228936) (lf 8929278100447367282850) (lf 95665565057064) (lf 1228936)) (node (lf 6862972516324592599178) (lf 66527500640313) (lf 11006631972) (lf 6862972516324592599178)) (node (lf 1597507) (lf 3285391) (lf 8117333094534983532580) (lf 1597507))) (node (node (lf 900799099506311300) (lf 120410684874907) (lf 85768349745180) (lf 1044956066809086012)) (node (lf 6241624093) (lf 15503777959) (lf 8322482216) (lf 6241624093)) (node (lf 15906218149) (lf 14093861976347205419070) (lf 738665109706276872) (lf 15906218149)) (node (lf 1646665) (lf 107213926793256) (lf 990882084149723172) (lf 1646665))) (node (node (lf 11745222795) (lf 68725987057693) (lf 927827291588378652) (lf 129757136912476)) (node (lf 1368227) (lf 15772246187) (lf 94566322274348) (lf 1368227)) (node (lf 8929061901273685835922) (lf 3162411) (lf 1044909887320424456) (lf 8929061901273685835922)) (node (lf 893003) (lf 13087014996) (lf 127554489745446) (lf 893003))) (node (node (lf 1286293) (lf 1585320401457348640) (lf 783720896249823272) (lf 1286293)) (node (lf 1035927981061849222) (lf 202317723713644) (lf 981894676372734024) (lf 1035927981061849222)) (node (lf 33539064487979) (lf 3408215) (lf 127553281785876) (lf 33539064487979)) (node (lf 51133264076883) (lf 79170474672144) (lf 1062942977796276266) (lf 51133264076883))))))
set_option maxRecDepth 524288 in
private def p10646 : Prog := (q (q (ReplayFast.packedGroup 6 0x14ea29ec5ff0256170a29cc10f020a1762284c1090b2d043608685090a8614e4085853c8a13142408881030a9d1426284855e821b043408a8109021e164a086c5490b1204342d54549822604142ea4509820e1522259c22509f5129e2ae85a7020a1742115c5bd045608cc25944a58952176c25243b78ba2188c086855c86d312a4252822f094d0cae095860084730edc2a2412d825a08e2185c2a705421702094c5bb0bf604a431a4077861601da133c5ed025a1692131c369060503d619580f503c2192a129c26704a6098c2844337873e0cda03bc07703f905660ac85790315071631981c50ac916f625b822709690f6e33e83db002515e6066817687b701f404c40958356069c04a83da82eb037c071817482b7056c1ce42cd859a137411384da859b08cc11584d8858f0b1c166848e869306641a4411b8236159a19ac335066218a217ac2f506a10d7e1af8350806700cc07f4037806e03f20d6c487090a06b4245435f86be06c225ec31b0ce506e624782eb097900b601681b8833b0024091404184520102075c2a301d50516098814481e306740784181832606020d8c0db036115c600f835a8aaf08ec0ed41b7806a06da018c03101a1036615c80d8847b013411e81da895712ac11484ac849b093423240eb822603aa271c13509c5009615c8025021a0362271c2a308d7006c076446381a6107413f4459823e10761b483008777007c20e424d88d6093423143b9817206321dbc12b0aad0ed609a80ec868f0b7c0ed426b84d602bc139421b811e086a08ec11d016a061a03dc23b068d01a6034807a85eb0bd406c4125852e04921d9c29105d90ebe1588311052e0bb2108c06f02bd076614881d881e7084407943ad856e03ca1d4c30706210e9e03b830b02bd0b6616e82ec82ff0ad4077414582fe0b640a243a5805603e20ccc19906520e6a0c0c0a5065206021b6c0d505010d8e23e817b08b10886110862b063a19d2110c319063e18b204ac09504410d3605480c4865703d432442d585d20b94271424b84b60974125847482e3072c1694087810e05c2053c32b014d0b4e169828705a90c5e06983a481830d34060421f811e087a0b8c31702e10d361a6836c8147028c1b1438187020e420c1c0a5030502ae05480ab0025060e0c98182874b097c13f41838652060a1b9c37305fd0e760468176847304dc2ff40a7814e08e21cbc2bd071700ac07e437386d20a021b8c27f06d30e541d34365819e027a1a7c34f07390c4e15582ce840f06a41b241f781be0da2020c31300810746103837281eb077c07a4119826e04620d8c2db0b79068e15486848343068c0e840f3834206c206cc0d901e503ae06b80ea81cf035c07340ed81ae03b20d9c1a1036506960d281f6847309dc11c434d872e0d321abc37106ad0e0e1c5838287470e941d14381875a0e021cfc3b507650e6e1dc839a870b0ee41c2436b87720daa1b7c39f06dd0dee1d4837a87330ebc1cc437d875e0df219fc3bb067d0e6e1db833e850b0e6c142439987320a121cec39d050906060cc8180830706640c1421784f2085a1a2c0df06890d1e0d58346823f035413f40e181c2047a091c0e102450486070812083af06a40eb40ff81be03fa07dc0df01f5040606f810083f306ac0fc40f981be03e20ddc1a70375057e071815e824b038409241bd834e06f20dcc1a7037106de0d381b683b306a40ec41db8352076a0fec1ab03f90d760d4867a853b0a741ae4369810a03fc15e81cc842b08542f040ad875a0da2030c0ad0189017e030805f00250e1e003828d01dd0dfe14a800b01f908de05a8676840f081c100820d0af1081e32782070af507ee0d581fa842b1774106857083e7037400f8345050e03ba064c0a50181010613c823703e60e141c383b9076a0e341bf80410192085211bc0a7065607cc11b428184ea0a022edc22f044a12ca1d5c3ad075515ce15e82ce883b0acc09f80ee86e7160432d82030ca507ee18581fa86cf02ac06241fb80ee07ea1b2c1cd03ca06f21b0c5730176176a1aec295001603fa1a7c37106c90d1e03881fc868b00ac07f4343835607ea13ec08d02f1070e06f82bd01f5051e1b98366828b036c341411b8cae070c32240f583ba197a04dc0cd0135032e066809e81470e2c1a34085857e1072020c22f04f9000606a827505f6067402e817d071a0e4c1dc83a5069e0d9c1a283a3028a051c03282ff0602045c15c80250082005416c811b06c60d841c583a906860d7400080f5010a032c051818c828b0bec0ce805d028909fe13a827e82330a9c16c80db00821a1c08c835f06a116f60228118854b0a9415482a70ccd0a962dd82a50b7905c60cd817086970ed41a5468d811e027a07ec0df01f9107606f841c8d170bec18040f185f603c40a34395872e0e52344c08d013d1a1e06b801b026e03b2342c0d7025203b2341c04102351a06033803e8cff0024002803e86f30de41d783508743025c068406d83520b7c02781d880d701b403580d086e70ee41d0434186820dca1afc3af06bd0ec604780d086b70abc077435987620d6a077c0dd01dd0bd61d7835885e70e941a2409385ea0a24179409181260244009467d81160224009441d806e03fa20dc421083a08a420d467b815602bc0ed46798c2a077c30f40e981ae03a233bc11d031900be017803301a1) (q (ReplayFast.packedGroup 6 0x1532084c10b021215b2099c11502121792090c1210bfe04bc31d4121827204cc2f940fd87960a74088822c81c3052407d8159024203f407040d781ae099a07dc14901f5095e2a28139078d06e612b81b9026a16b214fc12f0b31057e039815e84af04e40dc422d821e15b20fac3c903e903ae29c85ae81af03ac06b4105820a17320fac1f50a8106e62d181370c1d066617481b8811f066412b808e800f0cac09c800680e701cc11641ad890a06b424882c70cd10a5e24284d10592133a147c2e50a1d075e14b81d683f308ec0fc41d9850e0eca0e0c61d0382184a016c1e503b200b20c2c0bb0b0504960c2812502bd0946149829e84670a5c17640c1872e0302107c1ab051d082e0d5825082ef097423140a5832602920bac17504160eb20bac6550cb6083c2bd409182ee05d404840fd8522002407e422d80ea034203ec07d0139089e1b8822d0466089a04ac09504fd08c61df83cf099a08c426e43cf845a08bc26843c7878e043c084858a878f14fc081854a878b0f141e384dd044a13621e3c3c70446136a1e2c4d7078a13521e6c08100fa004a166c68d05990f2e2d38623022615721e4c10f020615321e3c22f078b08a426943bf8992135c11984d4877b04bc2cf41fb83f60742095c5a3025617aa124c5f5025616ca115c68d0455041e2e785a5020e18720dec10b02221632047c24908e900d601a808f03790c460d4812c850b0a1c149831080d70a14009806b01390cae31d81350b8503ae08a810f01d60caa15ec2bd027204bc2f842bd8c1e04cc2f5429d8b8204542a0426784ce1522146c0cf0139030634480cb057a03020ddc081051900c601881ba835306a414e43b5805e03e2110c22107a50e1e286851104be11a21bfc47d04ae11e2105c20d04161982121c00104850cde19b836d0c820c7431c436d86360c7c31e43378c22183418c860882bb0574009432581560342184c06f0025013602680d0860b000412042f580a2004a024c04d00920e82166c2cd09a2132c11484cc816b02d4058c0b1002501de1dc807680bf01f4040805e85e3017c0a642df8292048a168c01f02fd0aa602580d0853b0a742574227844e1412151c14902810a7e14582ce853b0ed425b429b857a0b4214cc46508c208a4234429584521442018c0350061048e02782df024502ce12d84a480030004059428f80020bd2055c00101550a3600083da812300040484285800219f2009c00100250946000829e8473097c22c41a78412069a10dc01b0551017e00081ab00bd084e1a5838f062d07fe27c853c83eb04242c741af8bae18ac08385ac8357038c06e828e8353176c25541a7840219420cfc20903fe194a0ccc25104ca096428a40db831a057a06bc53b0471033619283230509002e33381df0c990006005828d053206a4000812705e2003a064c1930191025619b838e807f0314008c0cd0139002e0058011045208941ef40118016086c1f1822f07b9002e10d83e507c2088c1f34007826e16c2000c001070e06a409f800e800300040df829500ce0a540058007007d003e25e8658800316dc0008299001e0a9c15186590536195a007c1ab0c9e06a432381a70c8a067c00785dd053a0dfc0a48095028612cc2fc83d7035e036c0fa83d8801f003c008800b000e0c2414a83bf020e072c32b40018b6e035c0d5864f034e1914297819f029e054c1bf821b060a186427c83cd078a0f3c1e883bd07960db417d800104260e340cc83c6852b13f41468295034e0f24168811a879313f42b383c90c32045432b828d052a0b4227ec1a7060a073225ec1df0c8d12d603f80c48967069c0d480628437069c0d5821a80c7018c0f444a585ca0bfa1b4c369094a12dc11884ac894b08cc11684ae883b0ac4178425584b6095425843d58b820c6c2e243d3897a19c21dac22f044612d21d6c581041215f21d5c57f041a19921c0c5ab063216ba1adc2b506210c4e14b81fc85db0a2c17642a985520ed20cec131062503ee07d80f905220672131c263023d0d1e32181330bed0cf617d841d06d90c8615180e6851f0a3c0b542eb85461872155c2ab06420bb216ac2d509c20bac28c432185220a241674305852a0a3416742f581560312094c54302510bbe010835a85370aac17740e985ea03a2059c0b701650a3e147829b062102ce059801285b714bc10482010a6208ec2964037829200da140c02101dd011613d8277008a0b6c0d041a584ee09e418281a4842f09ec13c83ac8363009c0d9418385020e0410b40db81b606c2080c04f068d03060178100814b02940608182828f0af407f40f185920174345814701e10c061b6839107260eac1d18321067a0c0204cc08d01310c261e983d500250afe184815e82630a1c14882ee81d7168409885b4808309240204017802e03aa01bc2bf006d0dc61b884b30a02088c27e422b8456129229ec6230b4e041c2e844f989f20444085858e89f3170408185e489ef042c088859089eb174c31281070b5112ce1b8822f09650dc627b84f9045213d2195c32b0b910ace15980ee825b04b429e434f88ca1174118847883630b6c1a781b085ff0dc417f454f80fe026c06245458aa216b42a785448aa3157c2a781030aa1157e2b081050bad153e08781090b2915262d6812b0be1150e09b81330272166a096c12d0266167229dc133026e) (ReplayFast.packedGroup 6 0xd5c022853500860b64295402384f609e40ce81b30a36008c00e8198808b003415681a10a36072c29281670a3e0a9c09b80e7020601120d0c00d02ce147c09b82a701ce043c292419f8342067c29a41a18a66085c02181a30a55010e006837506f60ddc1ab827b04ee010c0d0828305ae059c20e851f024e11aa0d1c00d05620b620cfc533042e0ddc1ab82a1033e147c09b80e7022214920cfc1670019067613d8279036101ee1aa83830469003629b800d00f609d428783310a4d01ee0ce8531001a14dc0cf81a300e2077c295807b043e07e20d1c52f041a14720cfc52f040214b20cec19d0a6d00360068534827f071c29940bf83be14aa03dc1e505b6075c03d404585361482006c093027e149c29b80bf0a3e14bc00d813d008a0804006404584360d441be801b027a0694006c045001a14b205fc5370a6202fc0cec2090a5d02fe0ce80bf0a4d0676293827704ea0ccc134838906ae086c28f40458a4614ac29381a306f201120ccc1cb0d0106560f58080813701fc04d415d812e001a083c4e509ce13ac12d84e909320b2409a840f05ca098a039c10700e605720abc157020604442f441578b92042c2ca407982ae0c3403c816c82a301fc01f4139808e01aa097c139025e180a007c00f02a2046a0c1c18307aa169a0c8c31b0b01010621b843d0876010421f40bd817a02ec31f418f87e20fbc1fa83f907ee01041f940a9815208fc189835c805b019c33f802c82b7188408585e080eb0a4c0ad80fe809701d402540838356020a0c6c13507f505262628229098104260a4810882bb05742dc417380ce0202006c2dd0476155c00681fd05160b62052c0a50c22182c197860e81bf04d40f6409b86ce06ac062834d0242026a039c1bd020d013606f807302e60134009415f81fe0a4c0af418b850a05aa080c23b0201061e09a81f0830b04d4040408b89ea13dc045418387020c7c18e85ca82f304d40aa4177868603ea08dc445088e04d422583eb04b6035413f839307460b94219811b089100560cc80148113022405f8184811315dc05e863680fb022403e413580ce054c00340fd81fa10e206dc0db02d9009e013813482bb040c2ef4027852e0b1c013414d8cc6078432e408b811613d209ac491058e1212045c5c70206179a043c087011611f2092c44509be064c263411d80fe09ca047c253011d02c60c3811d0161033e067805f013902061d78080822f08bc112846c8097012c092402d839200b2071c0e30611023e126808f022d031e0a683bd049102ae05580c681030204049412b825604d414f415180aa10220a6c1350491048601e803b00250206155823303b204fc0b5816f00de04f40a781ab010205340658120829b05bc040809700760e2c0418179006504860d581210399051e1dc81da82670cec17f4131870e0dfc12c82650a2d04b602a84348187030c068412183de06d40f381e505e903ee090819f01f6067c32d41218caa069c330411b85920c0a08bc47b049e11c207ec4b10326128a07dc2050c9d01de03b83a681e311a42338457089a0fc4078843881af141c14a850e815b07842b54047808e0aa2052c3350c5a0ccc313409f8c6a0784318408b831e13c2043c1950322116a041c23702ba062201ac61f03c2186a018c41b00621094112842c806705ac108816e806308bc1118426804f0b2c2704015891e0b94249400f80b2015c1f840078126153c00380fd0066032c0c6800f045600542488433090a124c24182c7032618e200ac0330259003e00380cb031a1a340078033014201e40f5801507f6123421984930906035412f8213019100560d48120801f001c01980a100f2032c344868d013e0634007812d01fa00cc05080350621003e2468491091e121c21984810926120c13a82f901a60c5412f83490191001e04381ab01fa0d9401980a101961a24346809f01f6020c045800f045600c4003848d0922123c21984810916121424982c701a60c5412f856d0b8219c42f2846303060054013830b05760bec0744031804203bc0dd8287009e00c40f4400f8d1a021c07e8033039a07940074087810e03f401980a10d1a027c11581b7035a001c0b3811b0c3212a40998220810f045c07e8033014201e406586890d1a027c01a80d7091a1244247848708661204245849304ea0be4069819b062a08a412f80a5062e0dcc231848307220e340c580ad0736055c0b2832d06da021a01ac02101de0734143803481af1a3401980d6825b0da4090410987f6015421940fd81fa1a2404f808b028e067405083650d1a0bbc1618033029a06a4096848d08fe123c17d817700fe10ca07ec68d033a00cc07e81510246003e0d4800e81fb0284346819d05de0b0c01981a9000e123424883fb091e0c04244830f0925035e0d48006806707dc0fa80a10d12027c08480fb00660a1c098828101fa035c16641098d1a07dc0fa80a10196042408682cd02c201fc1b88227038a0d3c0c78195031613ba0fbc2d303eb0284344809f0116081c0fa81f7021107d6177814703e9081e34683c5013e022c34680a104ae099c010807f056603bc143820704e603d2133c689013e022c0fb810c84af099c05082ef013e022c3448147033a095a133c19d01420bbc0dc422d8aea083431041f583ea129a0a4c05900ae0fa2099c1390c5d04261db81090266))) (q (ReplayFast.packedGroup 6 0xb7c07f8023001208f40ed83b9013e053418d8086800b049c02481790296002c16f8003000a008404c80ff02da0a440a3815e8093049c16f8041812604a2018c2d50592005200fc317071e0e7c1a5838d06d6097c19481930302032403c8338803b0b1417b84628033050c0bc400b8016061a009c2fb0471002e005800f807200a2005c00b018e003c09d801f02ce0a34024803b0022022c0a7801300d60ec402880310016059c00881510076006415a801f03920b04033820b060e09cc047815b009e022400e804108c900c600581670022003c00f828d027600ec0358051076201240a780130116054406382b500b60724160806704160c1c139803102b602240b0405b8016003c0a8814f003e00ec0b3828d00d6004409d805100b602ba027c31f017a013a02dc0d50092002c00980c7003200e40e9824b04de09fc1c982f300ca0174083808d045e0072024c163001500660058163003100762f1810b0cd900660a88131016a002c0b38011003e0a34007813b007601ac02881cf00ae05440a780130312031c00c830702b6029c1b0810b017900661ad800a801f0b44005c00b02a2003c058800b02f215c401c803b0002006401480e70216085200cc07d019e007c0ae801d05e1002e024805b013606140e5800b08d2015408f400b818a00e419b8069017610e416480190cae0c7400540698aea160409a831d0b09016e09d804900b6074403b816c80b7010c024c03b0092061408e80f480b309b403a4035815a0532016c055087d00ae02d80648053156c0b8801980b200d400c80290bda05e406f861f01d61692014c0190b4a156c01a801b00560bac30e82df0246173c0398143057203a4014802d0c25016606f8678806b156c00c80350c32181c2d280df0c3e1874271814106a20d040ef8615005a01b408081c10c26078c30b82b701e500ae01581b88033156c02c8187030a187c09d86070bda02440b381630aea181400c80bb028a028c03440918c0e05440c381850c4218640e5861d063200ec04880490cf102462ba8091017611a202cc187007618640e5861d003e05fc310831901860162056c0ad022a00d2046c12d02ad00360cd800c805700ac0464135832215d2090c1ab024100760d5801c80cf04d403340478356011a053c135014d01260d5804880b304d402c40178356005a007c135001d058609a818e82b706ac18240f1826a03c2035c1ab00d5055e09a83fc82ab04d41f44153826a102209fc135081904f609a83ec827304d420b4137826a1042099c13507fd04be09a8422825704d420c411f826a1082018c1350061045e09a842a821304d42004105826a1052081c135080d03f609a843081f704d420940f9826a10ba071c1350851037608680c701ba158c071854681bb14e406e40eb8286046200ec01d0271003618a800c81cf0eac32b40e38206154a04ac133012902f605e8586806b00d406fc185030d037628480ea81b70b9412d8262811f091c1d48241011d013e0278298818f0ab414282ce80e305dc07d807102e9031609a841f02a20154233406180fe0182061c07f041d025e09783468107020c0a88440810704d402a8402808f05cc01d8097008e0f32033c1d503dd013e08b8479044611ba009c39d0749002e009814f00160e94022c39d02c2010a005c18700760374022804900150116009813b00fa09f402282510cca004c09d807d04fa0114128828d003e061c01d80110762020c0b6815103f6056c02b80fd066d004e00f80dd030e019c0aa803b00fa004c00080c3009e002a061c06702aa007c17840bf817e054408d40bf826a0154205407b835601ea05ac27304d612d2058c135021102b60568568815f04d40f740ab855e15ca053c3f908f2047c1c6838508b6029c23940a982ae06ba045c1ab016101d6047808a80b301d4206805907f1015e02b84b680f701ec065405780ae12fc25d8153029e101424f809d81aa0bec0594057826a101402b8490812308b430c404980920f32046c12b024e0af41dd8006808f011c0a0408181ca0f1c082855880f700ec01e80b480eb015402b811a80df095425c8261095900b60e4802c808b004406d402f8ae2001a015c13d012500060008043068a053c0f9828502dd0006015804500fe00bc0004045805600740d580ab00560114037839d01f101be022814f073a0d140f9818a808b00ac00e8681012e04d40d5816500de038c0b08049008e01d412181fd011e0874063804502aa0f140a1866f0b7e19ac31b85fd06be086a017c02b003a1a0404b8135029603e41ce802f008e05840aa804581020502000c01d03560e8400082708087023404e400d801a0cfa017c0e30121008e01780fe802f0234192400d826a00340df81f0801b008c00b81eb010214d429780bf04ea0034147850a801b003428e80230086080c29680a90189005e0068023008609dc13a827b002e140a021c51d04f609d4022804308bd011613a804308ee065429a82e508f5008e0118275001a147422e80438176149a011c00d04ee09d427f8017815e0312006c00d002e008c13d827509e5008e011827704f209d40f281e709fe13ec139826b018608641224017801a008c29881dd0a56079406f400d8046072409f852f0a36003413c827502ce149428f831f00f6005a011c529001a067c156802306ee) (q (ReplayFast.packedGroup 5 0x252006c0070096002401780390046004c00682c9001e00f401d817b003a056400b80450c65006606f847708f611e4173831f00650026004801880630024018404b801202fa024c0090291011e004811a802b002400a404580120492013c009004d001e00480068083002411840378012063201ac009027d00be004848c803b0024261401380121372006c4cd0013061c00481cb0012031c017800902a21a3412882c304e601c400980d7006d002600680090016011a004c185005e002405a8034801b0034050400982860072000c0010011006e00d81828073033c004403380361722015c01b0b8100a62e1801b81be00a400d80e5018e05aa014c029000e00ac0a7801c805700a4072810d005605e40708143006500ae0728029021a00ac072802900820432019c029007200cc2ad40418052032c34483b4807300a4088810f0aaa04642b74033822618ac08c85ee80570394151401b8052001c0a7804102f2037c072803902ca0a94093801b028203b4025835306de01140e18251006605f400e802901ca151406e802b01010116020802901ca0ed4086801c808300a43444039814200a60228187007200a40b88041030a005402b8659063e198a022c00d030d01060208187001a00040bc404182e20394039402f829e0022006c00b001a011c021402d845e088c289401f81c608a407e401d82a20024041801d003e055404e8442803f007400480d301060bec02a80b302050076084815100590026004801d020a054402a8452803b007407d805502a2114200ec2c902a2007409b8055089d00760a8801d027a034c12e827f07260e8c18182e5027100760a8805501b61152006c00b00fa061c0908047046e0082004c49d020e054421a815701aa020c0bc812707820f0c12c827f07260e541798057094208bc00e801f061e025424b830105c60b8417e8159092a003419683270646033424d839906b20ee405c8351001204ec1da83210b15004e16980c701be0294017827d002612b4286817b09d900be0638003015605bc03f80c1029e054c02a811a8027031c0c280a5018a0b0c017814f02a2041c0788013026604ac0bd811e805f0944063802f02f205bc019805f02ba01ec0684037818a143c19e812e80570cc40cb40258926053c2504021804205ba011c1bf030d008615f81688013009401580d8800b03e417381168007037c0028129000601140424005806e000e0018127015e018c0bc4003824e001416f800902fe058c0018285073a03fa004c127008100160938049005e049c024800505be024c15e809701de0a24143815102f2052c00480f7009a0e72004c1270126) (ReplayFast.packedGroup 3 0x1200340c380070396000c0c3807d000e048401c800f0016037c009800103fe02a40088043007e0ec4002801505ce00b40624015803e014c1b14005800a014c00c401381be015c009831f002a00ca009c08301be00ac0188028801b00340b88006801b001c0058009001a01f401c8013002e048400780010022010c1d8801d003600d200ec04b059205ec024802a800300e4003800b00fe0e8400080b700b1006e003807d0016010c02a804700c2008200bc0070016009c020802a8027001c005804b001200dc012805701aa006c186801500de))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10646 : (runProg 5 (evenMask 217) (s10646,get4 s10646 0) p10646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h34 h38 h70 h76 h84 h88 h90 h94 h96 h98 h102 h104 h106 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u128 := (R u96 (R (R (R (R Z1655 u80 80) u92 92) u94 94) u95 95) 96)
  have u120 := (R u128 (R u104 (R u88 Z2905 88) 104) 128)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s10646 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2139,(R (R Z4780 u84 84) u112 112),Z7486⟩,⟨(R u90 (R u76 Z499 76) 90),(R (R Z2479 u40 40) u64 64),(R Z5195 u84 84),(R u90 (R u76 Z499 76) 90)⟩,⟨Z969,(R (R (R Z2884 u24 24) u40 40) u64 64),(R (R Z5784 u112 112) u124 124),Z969⟩,⟨Z1470,Z3719,(R (R Z7136 u34 34) u98 98),Z1470⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2241 u111 111) u123 123),(R (R Z4887 u106 106) u124 124),(R (R (R Z7651 u34 34) u92 92) u98 98)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u49 Z2542 49),(R (R Z5221 u84 84) u126 126),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨Z1071,(R Z3092 u64 64),(R (R Z6255 u34 34) u98 98),Z1071⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3826,Z7199,(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z2344 u111 111) u125 125),(R (R Z5070 u84 84) u120 120),(R Z7731 u94 94)⟩,⟨Z694,(R (R Z2645 u119 119) u123 123),Z5346,Z694⟩,⟨(R (R Z1127 u70 70) u94 94),Z3318,(R Z6759 u108 108),(R (R Z1127 u70 70) u94 94)⟩,⟨Z1826,(R Z4193 u84 84),(R Z7284 u108 108),Z1826⟩⟩,⟨⟨(R u79 Z343 79),(R u38 Z2365 38),(R Z5172 u106 106),(R (R Z7765 u34 34) u98 98)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2755,(R (R Z5415 u120 120) u124 124),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u90 Z1322 90),Z3521,(R Z6827 u92 92),(R u90 Z1322 90)⟩,⟨(R u38 (R u6 Z1944 6) 38),(R (R Z4668 u106 106) u124 124),(R (R Z7361 u34 34) u98 98),(R u38 (R u6 Z1944 6) 38)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2148,(R Z4792 u106 106),(R (R (R Z7638 u92 92) u94 94) u108 108)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u113 Z2526 113),(R (R Z5201 u84 84) u106 106),(R u79 (R u76 Z539 76) 79)⟩,⟨Z978,(R u113 Z2947 113),(R (R Z5846 u106 106) u126 126),Z978⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3749,(R Z7176 u92 92),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z104 1),Z2248,(R Z4893 u126 126),(R Z7684 u92 92)⟩,⟨(R u79 Z645 79),(R u49 Z2550 49),(R (R Z5275 u84 84) u124 124),(R u79 Z645 79)⟩,⟨Z1081,(R u63 Z3128 63),(R (R Z6535 u34 34) u98 98),Z1081⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3854,(R Z7234 u92 92),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z2349,(R Z5086 u124 124),(R (R Z7744 u34 34) u98 98)⟩,⟨(R u15 Z727 15),Z2665,(R Z5375 u106 106),(R u15 Z727 15)⟩,⟨(R u88 Z1156 88),Z3451,(R Z6767 u92 92),(R u88 Z1156 88)⟩,⟨(R u104 Z1851 104),(R Z4216 u84 84),Z7290,(R u104 Z1851 104)⟩⟩,⟨⟨(R u1 Z414 1),Z2371,(R (R Z5176 u106 106) u124 124),(R Z7788 u108 108)⟩,⟨Z887,(R u38 Z2769 38),(R (R Z5492 u106 106) u124 124),Z887⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z3575,(R (R Z6844 u34 34) u98 98),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z4751 u84 84),Z7395,(R (R Z2029 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2191,(R Z4809 u112 112),(R (R Z7642 u92 92) u94 94)⟩,⟨(R u79 Z550 79),(R u113 Z2530 113),(R (R Z5206 u84 84) u124 124),(R u79 Z550 79)⟩,⟨Z985,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z5852 u106 106) u124 124) u126 126),Z985⟩,⟨Z1509,Z3760,Z7184,Z1509⟩⟩,⟨⟨(R u65 Z127 65),Z2256,(R (R Z4903 u124 124) u126 126),(R (R (R Z7693 u34 34) u94 94) u98 98)⟩,⟨(R u79 Z656 79),(R u113 Z2572 113),(R (R (R Z5297 u84 84) u106 106) u126 126),(R u79 Z656 79)⟩,⟨Z1085,Z3195,(R (R Z6555 u34 34) u98 98),Z1085⟩,⟨Z1786,Z3868,(R (R Z7243 u94 94) u108 108),Z1786⟩⟩,⟨⟨(R Z244 u70 70),Z2355,(R Z5099 u120 120),(R (R Z7755 u34 34) u98 98)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R Z2696 u84 84) u120 120),(R Z5380 u124 124),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z3488,Z6777,(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1897,(R (R Z4252 u84 84) u126 126),(R (R Z7338 u92 92) u108 108),Z1897⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z2399 u102 102) u106 106) u126 126),(R Z5183 u112 112),(R Z7846 u108 108)⟩,⟨Z922,(R (R Z2802 u102 102) u120 120),(R (R Z5707 u124 124) u126 126),Z922⟩,⟨Z1364,Z3613,(R (R Z7058 u34 34) u98 98),Z1364⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R Z4761 u106 106),(R Z7432 u92 92),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2230,(R Z4831 u106 106),(R (R (R (R Z7647 u34 34) u92 92) u98 98) u108 108)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u113 Z2535 113),(R (R Z5215 u84 84) u106 106),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1046,Z3085,(R (R (R Z5872 u120 120) u124 124) u126 126),Z1046⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3765,(R Z7190 u92 92),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨Z141,Z2319,(R (R Z5066 u84 84) u106 106),(R (R Z7724 u94 94) u108 108)⟩,⟨(R u79 Z660 79),(R u49 Z2598 49),(R (R (R Z5309 u84 84) u112 112) u126 126),(R u79 Z660 79)⟩,⟨(R u6 Z1096 6),(R Z3200 u64 64),Z6748,(R u6 Z1096 6)⟩,⟨Z1814,Z3881,(R (R Z7254 u34 34) u98 98),Z1814⟩⟩,⟨⟨(R u38 (R u6 Z267 6) 38),Z2361,(R Z5126 u126 126),(R (R (R Z7761 u34 34) u98 98) u108 108)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2707 49),(R Z5404 u112 112),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1262 90),Z3498,(R (R Z6818 u92 92) u94 94),(R u90 Z1262 90)⟩,⟨(R Z1920 u102 102),(R Z4288 u106 106),(R Z7342 u92 92),(R Z1920 u102 102)⟩⟩,⟨⟨Z459,(R u63 (R u15 Z2420 15) 63),(R (R Z5188 u112 112) u124 124),Z459⟩,⟨(R Z964 u84 84),(R u63 Z2814 63),(R (R Z5772 u106 106) u124 124),(R Z964 u84 84)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3661,(R (R Z7131 u34 34) u98 98),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R Z2131 u106 106),(R Z4766 u124 124),(R (R (R Z7448 u34 34) u98 98) u108 108),(R Z2131 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2140,(R (R Z4781 u84 84) u120 120),Z7488⟩,⟨Z512,(R u49 Z2510 49),(R Z5196 u84 84),Z512⟩,⟨Z972,(R (R (R Z2885 u24 24) u40 40) u64 64),(R Z5828 u112 112),Z972⟩,⟨Z1471,Z3730,(R Z7163 u108 108),Z1471⟩⟩,⟨⟨Z88,Z2243,(R (R Z4888 u106 106) u126 126),(R (R Z7679 u92 92) u108 108)⟩,⟨Z618,(R u49 Z2545 49),(R (R Z5251 u84 84) u106 106),Z618⟩,⟨Z1072,(R u63 Z3125 63),(R (R Z6311 u34 34) u98 98),Z1072⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3829,(R (R Z7227 u92 92) u94 94),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),(R (R Z2345 u111 111) u125 125),(R (R Z5072 u84 84) u126 126),(R Z7732 u94 94)⟩,⟨Z704,Z2647,(R Z5348 u112 112),Z704⟩,⟨Z1129,Z3325,Z6761,Z1129⟩,⟨Z1828,(R Z4195 u84 84),(R Z7285 u108 108),Z1828⟩⟩,⟨⟨(R u79 Z346 79),(R u38 Z2366 38),(R Z5173 u106 106),(R (R Z7766 u34 34) u98 98)⟩,⟨(R u113 (R u65 Z857 65) 113),Z2764,(R (R Z5417 u124 124) u126 126),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u90 Z1323 90),Z3524,(R Z6828 u92 92),(R u90 Z1323 90)⟩,⟨Z1977,(R Z4680 u112 112),(R Z7388 u108 108),Z1977⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2149,(R Z4796 u120 120),(R (R Z7639 u92 92) u94 94)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u113 Z2527 113),(R Z5202 u84 84),(R u79 (R u76 Z543 76) 79)⟩,⟨Z979,(R u113 Z2958 113),(R (R (R Z5847 u106 106) u112 112) u120 120),Z979⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3756,(R Z7177 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z117 65),Z2250,(R (R Z4898 u112 112) u120 120),(R Z7685 u92 92)⟩,⟨(R u79 Z646 79),(R u113 Z2568 113),(R (R Z5292 u84 84) u106 106),(R u79 Z646 79)⟩,⟨(R u6 Z1082 6),(R u63 Z3140 63),(R (R Z6539 u34 34) u98 98),(R u6 Z1082 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3860,(R Z7235 u92 92),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z237 65),(R u38 Z2350 38),(R Z5087 u126 126),(R (R Z7746 u34 34) u98 98)⟩,⟨(R u15 Z741 15),Z2666,Z5376,(R u15 Z741 15)⟩,⟨(R u88 Z1161 88),Z3452,(R Z6768 u94 94),(R u88 Z1161 88)⟩,⟨(R u104 Z1863 104),(R Z4232 u84 84),Z7291,(R u104 Z1863 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z2395 u102 102) u106 106) u112 112) u126 126),(R (R Z5177 u106 106) u126 126),(R Z7808 u108 108)⟩,⟨(R Z888 u26 26),(R u38 Z2773 38),(R (R Z5493 u106 106) u126 126),(R Z888 u26 26)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z3589,(R (R Z6846 u34 34) u98 98),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u104 Z2063 104),Z4752,(R (R Z7423 u92 92) u94 94),(R u104 Z2063 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2203,(R Z4810 u120 120),(R (R (R Z7643 u34 34) u92 92) u98 98)⟩,⟨(R u79 Z555 79),(R u113 Z2531 113),(R (R Z5207 u84 84) u126 126),(R u79 Z555 79)⟩,⟨Z986,(R u63 Z3024 63),(R (R Z5860 u120 120) u124 124),Z986⟩,⟨Z1510,Z3761,Z7185,Z1510⟩⟩,⟨⟨(R u65 Z128 65),Z2259,(R Z5057 u84 84),(R (R (R Z7694 u34 34) u94 94) u98 98)⟩,⟨(R u79 Z657 79),(R u113 Z2574 113),(R (R Z5299 u84 84) u112 112),(R u79 Z657 79)⟩,⟨(R u6 Z1086 6),Z3196,(R (R Z6559 u34 34) u98 98),(R u6 Z1086 6)⟩,⟨Z1787,Z3874,(R Z7244 u94 94),Z1787⟩⟩,⟨⟨(R u6 Z261 6),(R u38 Z2357 38),(R Z5100 u124 124),(R (R Z7758 u34 34) u98 98)⟩,⟨(R u15 Z762 15),(R (R (R Z2698 u84 84) u120 120) u124 124),(R Z5397 u106 106),(R u15 Z762 15)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z3493,Z6778,(R u96 (R u88 Z1222 88) 96)⟩,⟨Z1912,Z4274,(R Z7339 u92 92),Z1912⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z2400 u102 102) u106 106) u112 112) u126 126),(R Z5185 u124 124),(R Z7848 u108 108)⟩,⟨Z940,(R (R (R Z2803 u102 102) u120 120) u126 126),(R Z5764 u112 112),Z940⟩,⟨Z1381,Z3642,Z7064,Z1381⟩,⟨Z2084,Z4762,(R (R Z7439 u94 94) u108 108),Z2084⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2237 u108 108) u111 111),(R Z4883 u106 106),(R (R (R Z7648 u34 34) u92 92) u98 98)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u113 Z2538 113),(R Z5217 u84 84),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1048,Z3086,(R (R Z5991 u34 34) u98 98),Z1048⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3767,(R Z7191 u94 94),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u76 Z176 76),Z2326,(R Z5067 u84 84),(R (R Z7725 u94 94) u108 108)⟩,⟨(R u6 Z688 6),(R u49 Z2610 49),(R (R (R Z5310 u84 84) u120 120) u124 124),(R u6 Z688 6)⟩,⟨(R u88 Z1103 88),(R u63 Z3238 63),Z6749,(R u88 Z1103 88)⟩,⟨Z1815,Z3885,(R (R Z7255 u34 34) u98 98),Z1815⟩⟩,⟨⟨(R u15 Z305 15),(R u38 Z2362 38),(R Z5136 u124 124),(R (R (R Z7762 u34 34) u98 98) u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2719 49),(R Z5406 u124 124),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u90 Z1265 90),Z3500,(R (R (R Z6819 u34 34) u92 92) u98 98),(R u90 Z1265 90)⟩,⟨(R Z1922 u102 102),Z4292,(R Z7349 u94 94),(R Z1922 u102 102)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R u63 (R u15 Z2421 15) 63),(R (R Z5189 u112 112) u126 126),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z965 u84 84),(R u63 Z2815 63),(R Z5775 u112 112),(R Z965 u84 84)⟩,⟨Z1403,Z3665,(R (R (R Z7132 u34 34) u98 98) u108 108),Z1403⟩,⟨(R Z2133 u106 106),(R Z4768 u84 84),(R (R Z7451 u34 34) u98 98),(R Z2133 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2142,(R (R Z4782 u84 84) u124 124),(R (R (R Z7568 u34 34) u92 92) u98 98)⟩,⟨(R u15 Z524 15),(R u49 Z2524 49),(R Z5198 u84 84),(R u15 Z524 15)⟩,⟨Z973,(R u49 Z2920 49),(R (R Z5841 u106 106) u124 124),Z973⟩,⟨Z1490,Z3733,(R Z7164 u108 108),Z1490⟩⟩,⟨⟨(R u1 Z91 1),Z2245,(R Z4890 u112 112),(R Z7682 u92 92)⟩,⟨(R u15 Z621 15),(R u49 Z2546 49),(R (R Z5270 u84 84) u106 106),(R u15 Z621 15)⟩,⟨Z1075,(R u63 Z3126 63),(R (R (R Z6455 u34 34) u92 92) u98 98),Z1075⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3830,(R (R (R Z7228 u34 34) u92 92) u98 98),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z2347 u111 111) u125 125),(R Z5084 u112 112),(R (R (R Z7736 u34 34) u98 98) u108 108)⟩,⟨(R (R (R Z718 u70 70) u80 80) u94 94),Z2652,(R Z5350 u124 124),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R Z1153 u24 24),Z3395,Z6762,(R Z1153 u24 24)⟩,⟨Z1838,(R Z4196 u84 84),(R Z7286 u108 108),Z1838⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z2367,(R (R Z5174 u106 106) u112 112),(R (R Z7767 u34 34) u98 98)⟩,⟨Z864,(R u38 Z2767 38),(R (R Z5490 u106 106) u112 112),Z864⟩,⟨(R u90 Z1324 90),Z3525,(R (R (R Z6829 u34 34) u94 94) u98 98),(R u90 Z1324 90)⟩,⟨(R u104 Z2004 104),(R Z4688 u124 124),(R Z7389 u108 108),(R u104 Z2004 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2152,(R Z4797 u124 124),(R (R Z7640 u92 92) u94 94)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u113 Z2528 113),(R (R Z5204 u84 84) u112 112),(R u79 (R u76 Z544 76) 79)⟩,⟨Z980,Z2965,(R (R (R Z5848 u106 106) u112 112) u124 124),Z980⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3758,(R (R Z7178 u34 34) u98 98),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z118 65),Z2253,(R (R Z4899 u112 112) u124 124),(R Z7687 u92 92)⟩,⟨(R u79 Z647 79),(R u113 Z2569 113),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u79 Z647 79)⟩,⟨Z1083,Z3186,(R (R Z6547 u34 34) u98 98),Z1083⟩,⟨Z1770,Z3861,(R Z7236 u92 92),Z1770⟩⟩,⟨⟨(R u65 Z238 65),Z2351,(R Z5095 u106 106),(R (R Z7747 u34 34) u98 98)⟩,⟨(R u79 Z747 79),Z2667,(R Z5378 u112 112),(R u79 Z747 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3456,(R Z6774 u108 108),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z4240 u84 84) u112 112),(R (R Z7332 u92 92) u94 94),(R (R Z1868 u98 98) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z5179 u112 112),(R Z7843 u108 108)⟩,⟨(R Z889 u26 26),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z5634 u106 106) u112 112),(R Z889 u26 26)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z3595,(R Z6875 u108 108),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z4753,(R (R (R Z7424 u34 34) u92 92) u98 98),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2212,(R Z4811 u124 124),(R (R (R Z7644 u34 34) u92 92) u98 98)⟩,⟨(R u79 Z557 79),(R u113 Z2532 113),(R Z5209 u84 84),(R u79 Z557 79)⟩,⟨Z990,(R u63 Z3025 63),(R (R Z5865 u112 112) u126 126),Z990⟩,⟨Z1520,Z3762,Z7186,Z1520⟩⟩,⟨⟨(R u65 Z129 65),(R Z2267 u12 12),(R Z5058 u84 84),(R (R (R Z7695 u34 34) u94 94) u98 98)⟩,⟨(R u79 Z658 79),(R u113 Z2576 113),(R (R Z5301 u84 84) u124 124),(R u79 Z658 79)⟩,⟨(R u6 Z1093 6),Z3197,(R (R Z6563 u34 34) u98 98),(R u6 Z1093 6)⟩,⟨Z1798,Z3875,(R Z7245 u94 94),Z1798⟩⟩,⟨⟨(R u38 (R u6 Z262 6) 38),(R u38 Z2359 38),(R Z5101 u126 126),(R (R (R Z7759 u34 34) u98 98) u108 108)⟩,⟨(R u15 Z767 15),(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R Z5399 u106 106) u112 112),(R u15 Z767 15)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z3495,Z6790,(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z1913,Z4276,(R Z7340 u92 92),Z1913⟩⟩,⟨⟨(R u65 Z449 65),(R u63 (R u15 Z2411 15) 63),(R Z5186 u126 126),Z7852⟩,⟨Z941,(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z5768 u106 106),Z941⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3645,(R (R (R Z7108 u34 34) u92 92) u98 98),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2086,Z4763,(R Z7440 u94 94),Z2086⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z4885 u106 106) u112 112),(R (R (R Z7649 u34 34) u92 92) u98 98)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u113 Z2539 113),(R (R Z5218 u84 84) u112 112),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨Z1057,Z3087,(R (R Z6131 u34 34) u98 98),Z1057⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3774,(R Z7197 u108 108),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨(R u76 Z182 76),Z2330,(R Z5068 u84 84),(R (R Z7726 u94 94) u108 108)⟩,⟨(R u6 Z689 6),(R u113 Z2624 113),(R (R (R Z5311 u84 84) u120 120) u126 126),(R u6 Z689 6)⟩,⟨(R u88 Z1106 88),(R u63 Z3241 63),(R Z6752 u92 92),(R u88 Z1106 88)⟩,⟨Z1817,(R Z3984 u84 84),(R (R Z7256 u34 34) u98 98),Z1817⟩⟩,⟨⟨(R u15 Z308 15),(R u38 Z2363 38),(R Z5153 u112 112),(R (R Z7763 u34 34) u98 98)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u113 Z2732 113),(R (R Z5413 u112 112) u124 124),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u90 Z1267 90),Z3501,(R (R Z6824 u92 92) u108 108),(R u90 Z1267 90)⟩,⟨(R u38 (R u6 Z1933 6) 38),(R Z4652 u106 106),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u38 (R u6 Z1933 6) 38)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z2477 u64 64),(R (R Z5192 u124 124) u126 126),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z966 u84 84),Z2860,(R Z5777 u124 124),(R Z966 u84 84)⟩,⟨Z1447,Z3697,(R (R Z7133 u34 34) u98 98),Z1447⟩,⟨(R Z2134 u106 106),(R Z4769 u84 84),(R Z7479 u108 108),(R Z2134 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2146,(R (R Z4783 u84 84) u126 126),(R (R (R (R Z7633 u34 34) u92 92) u94 94) u98 98)⟩,⟨(R u15 Z531 15),(R u113 Z2525 113),(R Z5200 u84 84),(R u15 Z531 15)⟩,⟨Z974,(R u113 Z2946 113),(R (R Z5842 u106 106) u126 126),Z974⟩,⟨(R (R Z1494 u94 94) u95 95),Z3735,Z7167,(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨(R u1 Z92 1),Z2247,(R Z4892 u124 124),(R Z7683 u92 92)⟩,⟨(R u15 Z634 15),(R u49 Z2548 49),(R (R Z5273 u84 84) u112 112),(R u15 Z634 15)⟩,⟨Z1076,(R u63 Z3127 63),(R (R (R Z6495 u34 34) u94 94) u98 98),Z1076⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3831,(R (R Z7233 u92 92) u108 108),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z2348,(R Z5085 u120 120),(R (R (R Z7743 u34 34) u98 98) u108 108)⟩,⟨(R (R (R Z721 u70 70) u80 80) u94 94),Z2664,(R Z5359 u112 112),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨(R Z1154 u24 24),Z3418,Z6763,(R Z1154 u24 24)⟩,⟨(R u104 Z1850 104),(R Z4208 u84 84),Z7287,(R u104 Z1850 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R u38 Z2368 38),(R (R Z5175 u106 106) u120 120),(R (R Z7768 u34 34) u98 98)⟩,⟨(R Z886 u26 26),Z2768,(R (R Z5491 u106 106) u120 120),(R Z886 u26 26)⟩,⟨(R u90 Z1334 90),Z3536,(R (R (R Z6843 u34 34) u98 98) u108 108),(R u90 Z1334 90)⟩,⟨(R u104 Z2010 104),(R (R Z4716 u112 112) u124 124),Z7392,(R u104 Z2010 104)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2155,(R Z4806 u106 106),(R (R Z7641 u92 92) u94 94)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u113 Z2529 113),(R (R Z5205 u84 84) u120 120),(R u79 (R u76 Z545 76) 79)⟩,⟨Z984,Z2977,(R (R (R Z5849 u106 106) u112 112) u126 126),Z984⟩,⟨Z1508,Z3759,(R Z7183 u108 108),Z1508⟩⟩,⟨⟨(R u65 Z126 65),Z2254,(R (R Z4900 u112 112) u126 126),(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108)⟩,⟨(R u79 Z648 79),(R u113 Z2571 113),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u79 Z648 79)⟩,⟨(R u6 Z1084 6),Z3194,(R (R (R Z6551 u34 34) u98 98) u108 108),(R u6 Z1084 6)⟩,⟨Z1782,Z3866,(R Z7237 u92 92),Z1782⟩⟩,⟨⟨(R u65 Z239 65),Z2354,(R Z5098 u112 112),(R (R (R Z7754 u34 34) u98 98) u108 108)⟩,⟨(R u79 Z751 79),(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z5379 u120 120),(R u79 Z751 79)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z3460,Z6776,(R u96 (R u88 Z1210 88) 96)⟩,⟨Z1871,(R (R Z4244 u84 84) u120 120),(R (R (R Z7333 u34 34) u92 92) u98 98),Z1871⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z5181 u124 124),(R Z7845 u108 108)⟩,⟨(R Z913 u84 84),(R (R Z2801 u120 120) u126 126),(R (R Z5704 u112 112) u126 126),(R Z913 u84 84)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z3602,Z6881,(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z4756,(R Z7431 u92 92),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2214,(R Z4812 u126 126),(R (R (R Z7646 u34 34) u92 92) u98 98)⟩,⟨(R u76 Z593 76),(R u113 Z2534 113),(R Z5210 u84 84),(R u76 Z593 76)⟩,⟨Z1023,(R u63 Z3037 63),(R (R (R Z5871 u112 112) u124 124) u126 126),Z1023⟩,⟨(R (R Z1522 u26 26) u32 32),Z3763,Z7187,(R (R Z1522 u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z130 65),Z2318,(R Z5061 u84 84),(R (R Z7723 u94 94) u108 108)⟩,⟨(R u79 Z659 79),(R u49 Z2597 49),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u79 Z659 79)⟩,⟨(R u6 Z1095 6),(R Z3198 u64 64),(R (R Z6567 u34 34) u98 98),(R u6 Z1095 6)⟩,⟨Z1813,Z3880,(R (R (R Z7252 u34 34) u98 98) u108 108),Z1813⟩⟩,⟨⟨(R u38 (R u6 Z263 6) 38),Z2360,(R Z5120 u106 106),(R (R (R Z7760 u34 34) u98 98) u108 108)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2700,(R (R Z5401 u106 106) u124 124),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1235,Z3496,Z6791,Z1235⟩,⟨(R Z1918 u102 102),Z4284,(R Z7341 u92 92),(R Z1918 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),(R u63 (R u15 Z2417 15) 63),(R (R Z5187 u112 112) u120 120),(R u65 Z452 65)⟩,⟨Z960,(R u63 Z2811 63),(R (R Z5770 u106 106) u112 112),Z960⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3651,(R (R Z7123 u94 94) u108 108),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2104,(R Z4764 u112 112),(R Z7443 u94 94),Z2104⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z4886 u106 106) u120 120),(R (R (R Z7650 u34 34) u92 92) u98 98)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u113 Z2540 113),(R (R Z5220 u84 84) u124 124),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,⟨Z1070,Z3091,(R (R Z6195 u34 34) u98 98),Z1070⟩,⟨Z1659,Z3823,Z7198,Z1659⟩⟩,⟨⟨(R Z190 u84 84),Z2339,(R (R Z5069 u84 84) u112 112),(R Z7727 u94 94)⟩,⟨(R u6 Z691 6),(R u113 Z2636 113),(R (R (R Z5312 u84 84) u124 124) u126 126),(R u6 Z691 6)⟩,⟨(R u88 Z1115 88),(R (R u63 Z3247 63) u64 64),(R Z6753 u94 94),(R u88 Z1115 88)⟩,⟨Z1818,(R Z4192 u84 84),(R Z7283 u108 108),Z1818⟩⟩,⟨⟨(R u79 Z340 79),Z2364,(R Z5168 u112 112),(R (R Z7764 u34 34) u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2745 113),(R (R Z5414 u112 112) u126 126),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1287,Z3517,(R Z6826 u92 92),Z1287⟩,⟨(R u38 (R u6 Z1934 6) 38),(R (R Z4660 u106 106) u112 112),(R (R Z7359 u34 34) u98 98),(R u38 (R u6 Z1934 6) 38)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z2478 u40 40) u64 64),(R Z5193 u84 84),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z967 u84 84),(R (R (R Z2883 u24 24) u40 40) u64 64),(R Z5779 u112 112),(R Z967 u84 84)⟩,⟨Z1452,Z3718,(R (R Z7134 u34 34) u98 98),Z1452⟩,⟨Z2137,(R (R Z4777 u84 84) u106 106),(R Z7481 u108 108),Z2137⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10646 ok10646)
