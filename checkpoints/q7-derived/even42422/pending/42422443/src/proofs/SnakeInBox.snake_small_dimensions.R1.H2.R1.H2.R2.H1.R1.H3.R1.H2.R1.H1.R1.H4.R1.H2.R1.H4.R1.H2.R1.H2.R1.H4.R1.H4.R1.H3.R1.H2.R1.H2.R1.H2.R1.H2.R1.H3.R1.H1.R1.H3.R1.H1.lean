import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s35109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 8560090965708674318344) (lf 57349)) (node (lf 1269903) (lf 85771570872336) (lf 8117504242315940200504) (lf 1269903)) (node (lf 12027736546106338197510) (lf 117653516058668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258181) (lf 1062954524816015372) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3227973) (lf 7969795157547918180364) (lf 84122371432581)) (node (lf 12416524455) (lf 702645107706527768) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 837769590544482358) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 909832139498405930) (lf 16846250155) (lf 16846250155))) (node (node (lf 18143082815497) (lf 3342697) (lf 882808885621522452) (lf 18143082815497)) (node (lf 4362412049) (lf 9150593950447406153752) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215151126) (lf 15034122336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1126035163082014898) (lf 1044940129527726140) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 84628054252200188107210772) (lf 1080956277062393896) (lf 7231970447087142141994) (lf 84628054252200188107210772)) (node (lf 94902964506261946789871642) (lf 11274649640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1567320846287716380) (lf 122604673466376) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615677) (lf 972892981051457618) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1204359) (lf 3440927) (lf 8560136001704948105224) (lf 1204359)) (node (lf 6509830169) (lf 9664036880) (lf 7674755365147364638780) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 1080977167783411756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 6912794663) (lf 108864469516308) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033287691) (lf 3457359) (lf 7969840193544191967244) (lf 5033287691)) (node (lf 129205167055019) (lf 8264898033328603856920) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756624) (lf 8855446061760190873654) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980517101) (lf 882810542271004722) (lf 16980517101) (lf 16980517101))) (node (node (lf 936836693155233928) (lf 3252619) (lf 936859778536783892) (lf 936836693155233928)) (node (lf 16308920467) (lf 1008892084880769052) (lf 16308920467) (lf 16308920467)) (node (lf 66526963769369) (lf 138555109113976) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 945863680263340100) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378259) (lf 138546787147820) (lf 8707908131370195288106) (lf 1946378259)) (node (lf 35738222026781) (lf 837761893963087912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 909832137216704520) (lf 1826911) (lf 1826911)) (node (lf 139104060407996) (lf 1044957723861254236) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 8707800026287440527368) (lf 13221601413)) (node (lf 15302197380) (lf 837748699823554576) (lf 8707908141265799938108) (lf 15302197380)) (node (lf 15906611403) (lf 1135030259721961516) (lf 15906611403) (lf 15906611403)) (node (lf 13282196226605860044900) (lf 860280998456541222) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887652990688889487364) (lf 3539287) (lf 8560226075896518934540) (lf 9887652990688889487364)) (node (lf 11068532865973856059404) (lf 95667712540696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120410953392339) (lf 14362001472) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040714415) (lf 882810542673657912) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944596496403) (lf 3441023) (lf 7231925408891845099558) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962530456) (lf 1117012568583372890) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 66527500640313) (lf 1004417079401119814) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 136352529055808) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 532543) (lf 9150593959243499175976) (lf 532543) (lf 532543)) (node (lf 106390194929471083827036192) (lf 1062972116733624328) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 7969624018563054534664) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 1044912086343385100) (lf 11208417415)) (node (lf 819750800968704134) (lf 131951059927056) (lf 8117504252211544850506) (lf 819750800968704134)) (node (lf 1062970472298791052) (lf 14228504622) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1117024664621465768) (lf 1004421475300212774) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5301723147) (lf 3408225) (lf 1062942977795899412) (lf 5301723147)) (node (lf 3154485289) (lf 1116976278525181976) (lf 3154485289) (lf 3154485289)) (node (lf 119311307530437) (lf 1008926169741606976) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 1044957721445335096) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12282175639) (lf 107212584779800) (lf 8707745999584586399782) (lf 12282175639)) (node (lf 11511308769138242289688) (lf 981901277469032476) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 121510733373595) (lf 9298240000213807661152) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 1004421477716131914) (lf 8255332411) (lf 8255332411))) (node (node (lf 846764701413228684) (lf 1080987068958376032) (lf 7231970454783723536440) (lf 846764701413228684)) (node (lf 1630403) (lf 927841584031383596) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 891817738975625228) (lf 876579) (lf 876579)) (node (lf 3326211) (lf 7231871349203642138632) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548869) (lf 3375385) (lf 7453313342881852227592) (lf 548869)) (node (lf 1564823) (lf 8264843985735028801552) (lf 8560262128882793775160) (lf 1564823)) (node (lf 1035945575865442498) (lf 136347495432236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 105014769303572) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3162439) (lf 6936804511016068513804) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 85772107743256) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 116560446881846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 945860936517435434) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957257) (lf 3260781) (lf 972880879511109652) (lf 5435957257)) (node (lf 11215908652483279650832) (lf 756690503600504860) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 119311441748119) (lf 123159664394326) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675407239156744292) (lf 1062952873400983612) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 119309428007063) (lf 13086752812) (lf 8560136020396645777450) (lf 119309428007063)) (node (lf 103916399583387) (lf 1080956277062205480) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 1004396184519131144) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389501021) (lf 1004423677276291154) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7674728314962298044424) (lf 1597587)) (node (lf 10805813401) (lf 1008885487811002384) (lf 7748569363040101335100) (lf 10805813401)) (node (lf 13893197963) (lf 123159530176556) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 122609505796116) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3244369) (lf 7305793435686459179020) (lf 11476770955)) (node (lf 128655344099466) (lf 819738698689380376) (lf 128655344099466) (lf 128655344099466)) (node (lf 15101206673) (lf 1008908577555349562) (lf 15101206673) (lf 15101206673)) (node (lf 7584211023) (lf 936846585403932722) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 3506553) (lf 945870276460675092) (lf 1812111379)) (node (lf 1548467) (lf 6862972507520915324956) (lf 1548467) (lf 1548467)) (node (lf 136903762043093) (lf 1117009269645836366) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781975) (lf 990899682979577924) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 7231970451485188653106) (lf 6107389979)) (node (lf 68723570860061) (lf 1008898681950699560) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 1004417075240370184) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 1062977068226936936) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 8707854069482969071624) (lf 2617319431)) (node (lf 56628540203047) (lf 116557896744976) (lf 7674755369545411149892) (lf 56628540203047)) (node (lf 15906513093) (lf 819750793988456494) (lf 15906513093) (lf 15906513093)) (node (lf 13282196226605860044840) (lf 860288695038050342) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 86321394720907) (lf 3277145) (lf 8117540246923703418892) (lf 86321394720907)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (node (lf 120410819158163) (lf 16643981376) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946257) (lf 1004411580903374904) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243008891927830546) (lf 107212852977692) (lf 7969822193439333613606) (lf 1243008891927830546)) (node (lf 1515577) (lf 1080949679992602652) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1135030265627770976) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775325369) (lf 990900776048754758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888187405) (lf 1736899) (lf 7748569357542543196210) (lf 18143888187405)) (node (lf 1564859) (lf 837765192095219756) (lf 1564859) (lf 1564859)) (node (lf 1013431976714764448) (lf 1004393985764278284) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034753) (lf 801715503818244104) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3522875) (lf 7305658327697637818380) (lf 1122313)) (node (lf 1035927981531652230) (lf 1008922874427998224) (lf 8117513262709334491216) (lf 1035927981531652230)) (node (lf 44535523139655) (lf 136351119769646) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742763) (lf 1062954526560845862) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3514795) (lf 909824986230177812) (lf 9731956871)) (node (lf 4362461225) (lf 123155503644696) (lf 4362461225) (lf 4362461225)) (node (lf 990910679573217476) (lf 1135030259721961536) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1990771) (lf 882810542942093372) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 1080971123154092056) (lf 8117504232420335550502) (lf 12282159239)) (node (lf 101717107875993) (lf 8043744272225569259548) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956933029675210) (lf 122608700391487) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 1044957722653294666) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 684626311150501904) (lf 7969840217733447778360) (lf 990895282651873420)) (node (lf 178127595151426) (lf 1080963973643681836) (lf 178127595151426) (lf 178127595151426)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 6567806576947399835656) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 8560117987306438590472) (lf 155659)) (node (lf 8191210140627507527822) (lf 6420223621556246741008) (lf 8707908139066776682552) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 14362001452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 122607894986772) (lf 1941733) (lf 1941733))) (node (node (lf 756688309946753158) (lf 3342663) (lf 8117396131735627300876) (lf 756688309946753158)) (node (lf 15637749897) (lf 8855139800492854706200) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192783) (lf 1116992771199598646) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314407980) (lf 1004423674591936554) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 88520417976457) (lf 3457393) (lf 891820483057057812) (lf 88520417976457)) (node (lf 1466419) (lf 819740897712635932) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 123159932829786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 204517485248612) (lf 1004411581708681284) (lf 204517485248612) (lf 204517485248612))) (node (node (lf 119309428007049) (lf 123151745122339) (lf 8560172049193664806954) (lf 119309428007049)) (node (lf 138001260044443) (lf 95668786282536) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890928797) (lf 860290892048072712) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672121417788) (lf 990910678095855704) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 15100813465) (lf 783705504295010320) (lf 8707800054874742849596) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 1008923970718318636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 118753631862804) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3195219) (lf 8560172032700990390284) (lf 13624369291)) (node (lf 7315234859) (lf 116558433452056) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 138550948364346) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1004421476105519154) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422773267) (lf 3375485) (lf 1062963868517138452) (lf 3422773267)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043033) (lf 8265123242996786741326) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 1044942872669577284) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 1116999922186387510) (lf 8560136024794692288562) (lf 14698127515)) (node (lf 68723570745373) (lf 117659019165736) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1004421473286946824) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 6124949611188743929864) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 828739301008375820) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 1080943082922835984) (lf 8117504248913009967172) (lf 88859811084653856798556166)) (node (lf 15906513037) (lf 8264979110216524578862) (lf 15906513037) (lf 15906513037)) (node (lf 136904835915945) (lf 882810541465698342) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731940485) (lf 3490139) (lf 8707908114877520871436) (lf 9731940485)) (node (lf 131403384971431) (lf 9150404799263056248856) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 1135020364117164096) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584194641) (lf 945860937456959544) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 107212047908880) (lf 7231970444888118886438) (lf 1237015)) (node (lf 31339772715033) (lf 117658213859356) (lf 31339772715033) (lf 31339772715033)) (node (lf 50033349713947) (lf 8855419057754612645974) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905708208312) (lf 1062958376529264710) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 33537050976269) (lf 16644595832) (lf 8707800049377184710706) (lf 33537050976269)) (node (lf 8657575993) (lf 116559909863468) (lf 8657575993) (lf 8657575993)) (node (lf 876645) (lf 860288693293219852) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 936823494652624904) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 6789167508031340363788) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 8265123208911926280208) (lf 8707854110164899299410) (lf 7046766631)) (node (lf 61028197556295) (lf 1008922876441264174) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 1004403883382341674) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3260771) (lf 990889780730806292) (lf 13892706443)) (node (lf 7583834159) (lf 1008922874964869144) (lf 7583834159) (lf 7583834159)) (node (lf 120960776315076) (lf 117661569302606) (lf 120960776315076) (lf 120960776315076)) (node (lf 942131) (lf 1004413780195098684) (lf 942131) (lf 942131))) (node (node (lf 1253401) (lf 878304192388087836) (lf 8707908129171172032550) (lf 1253401)) (node (lf 16711622825) (lf 8855446047466539712540) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 122610042732607) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 1004418179583852624) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 83572547584016) (lf 7969876246530466807864) (lf 778263)) (node (lf 1459221259480481796) (lf 116560715268140) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 7748398197666958622728) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 7674692286165279014920) (lf 1138821)) (node (lf 4362346525) (lf 783705503087034384) (lf 8117450201319434911804) (lf 4362346525)) (node (lf 58829174300683) (lf 16643981356) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986815079) (lf 122608163454996) (lf 7986815079) (lf 7986815079))) (node (node (lf 1812045835) (lf 3260747) (lf 7305757406889440149516) (lf 1812045835)) (node (lf 32438747504683) (lf 6715371531134182948888) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756686) (lf 131953610063926) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177963) (lf 1062942977796333610) (lf 16175177963) (lf 16175177963))) (node (node (lf 720655664502898824) (lf 3228021) (lf 990899676335603732) (lf 720655664502898824)) (node (lf 12282388627) (lf 927827290380140572) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 936856480001851455) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667656) (lf 131948912074796) (lf 8117477213021594533930) (lf 972878684850667656)) (node (lf 9224227824150619963546) (lf 819747495453573160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 882780300131205128) (lf 14832803997) (lf 14832803997)) (node (lf 139105000063196) (lf 1044957723592818776) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 8707773004689676255240) (lf 9463472261)) (node (lf 417827) (lf 819734301314039824) (lf 8560262131081817030716) (lf 417827)) (node (lf 14027415693) (lf 1080983764853276716) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642343) (lf 127558314950676) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944059559947) (lf 3342675) (lf 8707773006888699510796) (lf 15944059559947)) (node (lf 4094009357) (lf 1116976278525018136) (lf 4094009357) (lf 4094009357)) (node (lf 12470512453668972421186) (lf 9298167921729048674362) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3539325) (lf 1062970465587003412) (lf 12013756563)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 1080981572541087830) (lf 136904298930329) (lf 136904298930329)) (node (lf 8658034793) (lf 1062972120760156228) (lf 8658034793) (lf 8658034793))) (node (node (lf 14698111115) (lf 117653516083264) (lf 7674728338052042227762) (lf 14698111115)) (node (lf 16980091067) (lf 136350717116456) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800609) (lf 1044940126038065160) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958111) (lf 6936606350433440595976) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 936825693675880460) (lf 11208302727)) (node (lf 127005338443943) (lf 14228258832) (lf 8560280149878373056580) (lf 127005338443943)) (node (lf 15906611341) (lf 1008901980485582894) (lf 15906611341) (lf 15906611341)) (node (lf 136905372803241) (lf 1004413778718703654) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3277149) (lf 882798990016725012) (lf 1171471)) (node (lf 1071961176664260774) (lf 10201071640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 138552693194816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 1004421476508172344) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 8560136018197622521894) (lf 5838659603)) (node (lf 66524816023593) (lf 136349911810076) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825607806998102042) (lf 9298167937122211463254) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615723) (lf 945866978798223434) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 8707836078174203740210) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1135002771930857516) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1004406080392364044) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 1044909887320129544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740061028098951421956) (lf 3522881) (lf 8707628891700623392780) (lf 9740061028098951421956)) (node (lf 3825541129) (lf 9150593946049359642640) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465358) (lf 8265105211006091182126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 882810541734133802) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 936849882931986452) (lf 7600842263877932630150)) (node (lf 7583670313) (lf 8855419023669752184856) (lf 7583670313) (lf 7583670313)) (node (lf 48934106488855) (lf 136353267253326) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 972882535489667132) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 1116999920441557020) (lf 6936804527508742930474) (lf 48929945329673)) (node (lf 1531963) (lf 783718697226567720) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 630578720997998600) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 1044949475577888848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 9297843639466133225488) (lf 7969903268128231079992) (lf 1319055)) (node (lf 56630687948871) (lf 1135009369000722476) (lf 56630687948871) (lf 56630687948871)) (node (lf 1089999768121016514) (lf 1004421473555382284) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293453) (lf 7674647250169005228040) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8707664918298619166728) (lf 90117)) (node (lf 1564827) (lf 7600761199080276983824) (lf 8560226100085774745656) (lf 1564827)) (node (lf 12027736550504384708614) (lf 119852807749676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893029) (lf 1062926485121916940) (lf 893029) (lf 893029))) (node (node (lf 92918464454789) (lf 3260741) (lf 8117369110137863028748) (lf 92918464454789)) (node (lf 11342766217) (lf 6715317487938654404632) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 954865387798216758) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 1004413778987139114) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 3178861) (lf 891816085010481172) (lf 1140957193)) (node (lf 7583834153) (lf 9298167903037351002136) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215052822) (lf 16107864176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599347) (lf 1044957721713770556) (lf 8389599347) (lf 8389599347))) (node (node (lf 84628054252200188107210760) (lf 107214061027372) (lf 7674692304856976687146) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 116559507193896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489067548) (lf 860278797419986952) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727731888189) (lf 972892974609006674) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1597575) (lf 3490079) (lf 8707709954294892953608) (lf 1597575)) (node (lf 4362346513) (lf 927820693310373904) (lf 8117477222917199183932) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 1117005965339246636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040927463) (lf 122608834625556) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3490127) (lf 8117414146134136815628) (lf 5033517067)) (node (lf 102266259726474) (lf 8855193843688383250456) (lf 102266259726474) (lf 102266259726474)) (node (lf 16174948559) (lf 9150666024534118629430) (lf 16174948559) (lf 16174948559)) (node (lf 16980484325) (lf 1004410480989077554) (lf 16980484325) (lf 16980484325))) (node (node (lf 936836693155217544) (lf 3375481) (lf 972888576092618772) (lf 936836693155217544)) (node (lf 133603213598867) (lf 1080949679992438812) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297302) (lf 963886882314960974) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130743) (lf 1004418178778546244) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 138551552344108) (lf 7969822200036403380274) (lf 3959660571)) (node (lf 68723839311931) (lf 8855274917277769089064) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 909801897895477256) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1062970465587028060) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1613957) (lf 3211569) (lf 8117513223126915891208) (lf 1613957)) (node (lf 1368103) (lf 9297996761853464100880) (lf 7453376426261984362564) (lf 1368103)) (node (lf 14832722061) (lf 1117024657037197356) (lf 14832722061) (lf 14832722061)) (node (lf 108807751488355205487820840) (lf 1004396186532397094) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887652997286160605194) (lf 3178841) (lf 8707800028486463782924) (lf 9887652997286160605194)) (node (lf 1433647) (lf 8855220865286147522584) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 14630469696) (lf 133605092925651) (lf 133605092925651)) (node (lf 8855513644349823500462) (lf 882806688410271800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944596496389) (lf 3473791) (lf 8707664934791293583398) (lf 15944596496389)) (node (lf 9076653869361651925142) (lf 10469507100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570648) (lf 1135026967092887642) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445145505848) (lf 1004418178912763974) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537051025429) (lf 138546787123235) (lf 8707746006181656166450) (lf 33537051025429)) (node (lf 516155) (lf 9150666016837537234984) (lf 516155) (lf 516155)) (node (lf 123709890961617) (lf 105012755857420) (lf 123709890961617) (lf 123709890961617)) (node (lf 8658067521) (lf 8117197971152999383048) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 1062926485121302540) (lf 13355901063)) (node (lf 1035927981531660455) (lf 136349106503696) (lf 8117513259410799607882) (lf 1035927981531660455)) (node (lf 1062970471896088716) (lf 117659421818926) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1117024664621449384) (lf 1004423674323501094) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5301723143) (lf 3440993) (lf 846774590507466772) (lf 5301723143)) (node (lf 4362461229) (lf 1134990677303099416) (lf 4362461229) (lf 4362461229)) (node (lf 121510330785989) (lf 1135026961187029056) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507124990160) (lf 1062954527768805432) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429659287) (lf 13087473688) (lf 7969885243834116915238) (lf 14429659287)) (node (lf 12416639145) (lf 1008922875233304604) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855819) (lf 14965792788) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266875) (lf 990902975072010314) (lf 8255266875) (lf 8255266875))) (node (node (lf 990879889489084556) (lf 1117024662070427760) (lf 7305757431078695960632) (lf 990879889489084556)) (node (lf 1663171) (lf 116560446799916) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 891789698409218060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3408153) (lf 7674674271766769500168) (lf 90119)) (node (lf 1826967) (lf 9150287701274697891856) (lf 8707836081472738623544) (lf 1826967)) (node (lf 963883583311200390) (lf 138546787123244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241477) (lf 122606955347988) (lf 15638241477) (lf 15638241477))) (node (node (lf 684626317392527492) (lf 3211591) (lf 7674674273965792755724) (lf 684626317392527492)) (node (lf 128104447402121) (lf 7600761203478323494936) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 981884780365217846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 1004418177033715754) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 3309933) (lf 990895278289027092) (lf 79724190736521)) (node (lf 11216124825265393434640) (lf 92369446043676) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 135804250415303) (lf 131955757547606) (lf 135804250415303) (lf 135804250415303)) (node (lf 204517485248626) (lf 1062972120223285308) (lf 204517485248626) (lf 204517485248626))) (node (node (lf 101715631349897) (lf 1597484) (lf 8707709972986590625834) (lf 101715631349897)) (node (lf 138001394393259) (lf 1116985074618040360) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 860285394489851912) (lf 16980353243) (lf 16980353243)) (node (lf 8389500989) (lf 1044957723190165586) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 873778601320824964) (lf 3227943) (lf 7969876220142187741192) (lf 873778601320824964)) (node (lf 10805813393) (lf 1080943082922672144) (lf 7969930291925018607676) (lf 10805813393)) (node (lf 15772377291) (lf 131955623329836) (lf 15772377291) (lf 15772377291)) (node (lf 16040911047) (lf 115455096930324) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3260753) (lf 7453367388276404027404) (lf 13624254603)) (node (lf 1053944579064422538) (lf 837753097467297816) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948497) (lf 1080966172667019322) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 1004417078058942514) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3539321) (lf 972891874627551252) (lf 3422724115)) (node (lf 1548473) (lf 783712101364776988) (lf 1548473) (lf 1548473)) (node (lf 119311441764505) (lf 8043744299713359953998) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781943) (lf 990899676537126980) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 107214598045750) (lf 7674692309255023198258) (lf 10537361555)) (node (lf 35738221912093) (lf 1080956277062369320) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1062977062656868447) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 8707908112678497615880) (lf 4764803079)) (node (lf 56628003266567) (lf 963849490866372624) (lf 8117477227315245695044) (lf 56628003266567)) (node (lf 14027366541) (lf 954863188238057518) (lf 14027366541) (lf 14027366541)) (node (lf 13282196226605860028456) (lf 1004403883113906214) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9731940491) (lf 3359067) (lf 8560262104693537964044) (lf 9731940491)) (node (lf 61026049777679) (lf 8043600154838469885976) (lf 61026049777679) (lf 61026049777679)) (node (lf 133604958691475) (lf 16912449600) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129722695761) (lf 1004413779926663224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243006692703223812) (lf 136352529055779) (lf 8117396146029278461990) (lf 1243006692703223812)) (node (lf 35737953558569) (lf 1116978477548437532) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 1135039061720793200) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 1004423676470984774) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477269) (lf 14631329882) (lf 7969930286427460468786) (lf 33537319477269)) (node (lf 1564855) (lf 95661806960684) (lf 1564855) (lf 1564855)) (node (lf 1013431976714698912) (lf 860280996711710732) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8657969249) (lf 846751500763037704) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271623) (lf 3244349) (lf 7748380185467472363532) (lf 13745036271623)) (node (lf 1384489) (lf 1080980468466057232) (lf 8560280156475442823248) (lf 1384489)) (node (lf 61028331806795) (lf 138550143057966) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960523) (lf 1062972118746890278) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3539297) (lf 936846584397053972) (lf 11745239183)) (node (lf 3154452497) (lf 131951596797976) (lf 3154452497) (lf 3154452497)) (node (lf 120960776315090) (lf 1117024657037197376) (lf 120960776315090) (lf 120960776315090)) (node (lf 974963) (lf 1004410481660166204) (lf 974963) (lf 974963))) (node (node (lf 14429642887) (lf 1116999920173121560) (lf 8560226090190170095654) (lf 14429642887)) (node (lf 136901614297257) (lf 8265105201110486532124) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 107764958093380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 1062960575552520266) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224588) (lf 6420151563962208682000) (lf 8117414170323392626744) (lf 990895282853224588)) (node (lf 178125514752004) (lf 1116992771199516716) (lf 178125514752004) (lf 178125514752004)) (node (lf 1876163) (lf 936853735249412108) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 6936741458422261956616) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 8707691939896383438856) (lf 286739)) (node (lf 1318945) (lf 756683906530738192) (lf 7305793462074738245692) (lf 1318945)) (node (lf 1663051) (lf 14630469676) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 103358321360916) (lf 1876165) (lf 1876165))) (node (node (lf 756688309946753156) (lf 3162443) (lf 8560117989505461846028) (lf 756688309946753156)) (node (lf 128105521160329) (lf 9150287705672744402968) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 1135007169977516086) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590572) (lf 1044940128319766570) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697043081) (lf 3482023) (lf 909834881834975252) (lf 114908697043081)) (node (lf 11289920813158002606098) (lf 837755296490553372) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571222) (lf 136354072559706) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 909834889686761540) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635278472) (lf 123151745310764) (lf 8707746001783609655338) (lf 828750302635278472)) (node (lf 7010609527555859234970) (lf 8264925063722461151272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 846751503112175624) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180253) (lf 990910671653404760) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8117459179931387346952) (lf 1409392645)) (node (lf 15100813457) (lf 95667175669776) (lf 7969939299124273365052) (lf 15100813457)) (node (lf 14027415749) (lf 1117010363385823276) (lf 14027415749) (lf 14027415749)) (node (lf 15503777959) (lf 122610042732564) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3227987) (lf 8707745985290935238668) (lf 13624500363)) (node (lf 33538124898317) (lf 963853888912719896) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 1117009268303659066) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194343) (lf 1004423675128807474) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 3391869) (lf 990910671452045332) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930389) (lf 9298239990318203011150) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147497) (lf 1044957722250641476) (lf 8121147497) (lf 8121147497))) (node (node (lf 12550627475) (lf 107214866481210) (lf 8707709977384637136946) (lf 12550627475)) (node (lf 11658900734477227884572) (lf 119858042454056) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1843297) (lf 990896930509520904) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 6272523563778688778248) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 846753699786293260) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1116971880478670864) (lf 8560226106682844512324) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 11677466670) (lf 15906611397) (lf 15906611397)) (node (lf 136905372803301) (lf 882796792805621798) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537279629) (lf 3539291) (lf 846767993437601812) (lf 10537279629)) (node (lf 131403384971407) (lf 837753097870065688) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 119860995244096) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584161873) (lf 1004418177973239864) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691192343) (lf 13087408144) (lf 7453331373773036159014) (lf 3691192343)) (node (lf 66524279136297) (lf 119857237147676) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626072629275) (lf 9150566962934502342742) (lf 67626072629275) (lf 67626072629275)) (node (lf 1121531562716496056) (lf 1062958370959122502) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51129237020685) (lf 16913031292) (lf 8560235103986494619698) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 1008901980485435436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 1004403881369075724) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 945830694041583624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 6936741460621285212172) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 8855419019271705673744) (lf 8707908156658962727000) (lf 31338833174537)) (node (lf 43435743043599) (lf 1080980470479323182) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 846770192662364202) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3309923) (lf 1044932977064558612) (lf 11745222791)) (node (lf 7583686673) (lf 1117009266021957656) (lf 7583686673) (lf 7583686673)) (node (lf 1761367) (lf 119860592590926) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 1004417078730031164) (lf 8255332403) (lf 8255332403))) (node (node (lf 13745439023113) (lf 107212853215260) (lf 6936777505910978658346) (lf 13745439023113)) (node (lf 16711622809) (lf 9150593952646429409308) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 118760074371160) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 1004421478118785104) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 15369674949) (lf 1008908577555300396) (lf 15369674949) (lf 15369674949)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 8707628889501600137224) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7748479262460251439112) (lf 1204357)) (node (lf 6509830173) (lf 819734300642869264) (lf 8560172059089269456956) (lf 6509830173)) (node (lf 58829979607051) (lf 16912449580) (lf 58829979607051) (lf 58829979607051)) (node (lf 7047274567) (lf 107764957872148) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3293515) (lf 7453331359479384997900) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 756688304577249304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513262256791076880) (lf 136351656640566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484331) (lf 1062972119015325738) (lf 16980484331) (lf 16980484331))) (node (node (lf 7674566190327676371080) (lf 3277173) (lf 1044942872669356052) (lf 7674566190327676371080)) (node (lf 16308953267) (lf 116558701887516) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 936856487451033668) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576584) (lf 131954482479148) (lf 7969930282029413957674) (lf 7969822190145161576584)) (node (lf 9224227823600260169882) (lf 100066832859176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 1004410478170505224) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105000063164) (lf 1062968272133914712) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1122437) (lf 3522861) (lf 7969930263337716285448) (lf 1122437)) (node (lf 1384581) (lf 100065222246416) (lf 8707836083671761879100) (lf 1384581)) (node (lf 14832722117) (lf 1135026961187029036) (lf 14832722117) (lf 14832722117)) (node (lf 66527500754985) (lf 129755190755348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 24740957888523) (lf 3359063) (lf 7748569336651822268428) (lf 24740957888523)) (node (lf 7315365933) (lf 1134990677302935576) (lf 7315365933) (lf 7315365933)) (node (lf 12470404365078690807826) (lf 9298239979323086733370) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16040943791) (lf 1062947375842582578) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3359103) (lf 1062977062656868372) (lf 14161240211)) (node (lf 135802102669479) (lf 8264979100320919928860) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570708) (lf 1117010369560117334) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8121032793) (lf 909835989198389318) (lf 8121032793) (lf 8121032793))) (node (node (lf 14698373275) (lf 119859854393408) (lf 7748515314347014651954) (lf 14698373275)) (node (lf 16980091037) (lf 138549740404776) (lf 16980091037) (lf 16980091037)) (node (lf 70925010313249) (lf 1044957718224109576) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958079) (lf 7231754255613330292744) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 945832893064839180) (lf 13355786375)) (node (lf 100616656707719) (lf 117657408552976) (lf 8707854102468317904964) (lf 100616656707719)) (node (lf 1062970472298791108) (lf 1080959575597252654) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1117024664621465828) (lf 936853736994242598) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140973575) (lf 3293533) (lf 909820588183601172) (lf 1140973575)) (node (lf 1071961176664260750) (lf 981868287690801176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 1008923970718318656) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192074449) (lf 1004423675531460664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 8707709970787567370278) (lf 5838921751)) (node (lf 66524816023577) (lf 138548935098396) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 8855446081551400173658) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 8560280139982768406578) (lf 85837127663781805736280076)) (node (lf 614467) (lf 837769590141796396) (lf 614467) (lf 614467)) (node (lf 843843) (lf 882810539720867852) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 1062924286098046984) (lf 3285391) (lf 3285391)))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 6936777489418304241676) (lf 84122371432583)) (node (lf 7046897705) (lf 9298167898639304491024) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 8265123225404600696878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 882798991828877354) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3228009) (lf 990893079265738772) (lf 1187857)) (node (lf 4362444817) (lf 9150566928849641881624) (lf 4362444817) (lf 4362444817)) (node (lf 65426781003847) (lf 138552290541646) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 1004421476776607804) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846101) (lf 11274616867) (lf 7969822195638356869162) (lf 48932092846101)) (node (lf 33539064487979) (lf 819747494782402600) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 1004379691844468744) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1044957723055947856) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 6198808649475800924176) (lf 8117477220718175928376) (lf 1564833)) (node (lf 47834057990151) (lf 524332) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 1004423672578670604) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 7748434226463977652232) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 6936804508817045258248) (lf 155653)) (node (lf 1826971) (lf 954848892573417488) (lf 8707800052675719594040) (lf 1826971)) (node (lf 127008023109831) (lf 123151745286188) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 105014500835348) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3293509) (lf 8560090967907697573900) (lf 92919001325701)) (node (lf 15637749927) (lf 6862891440528599253016) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 8855274924974350483510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 936853737262678058) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3195245) (lf 909830483788398612) (lf 44531361882121)) (node (lf 7583637521) (lf 9150666008041444212760) (lf 7583637521) (lf 7583637521)) (node (lf 119311441748167) (lf 16644735096) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599333) (lf 1062952873400721468) (lf 8389599333) (lf 8389599333))) (node (node (lf 101715094462601) (lf 107214597963820) (lf 7969840210036866383914) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 981877083783659560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 1004393985495842824) (lf 15101305051) (lf 15101305051)) (node (lf 8658067565) (lf 1004421478253002834) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1204363) (lf 3522847) (lf 7305793433487435923464) (lf 1204363)) (node (lf 6509830161) (lf 963849490866208784) (lf 8560199080687033729084) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 117661971955756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 111057050353684) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3178833) (lf 8560136003903971360780) (lf 9597722763)) (node (lf 128655344124075) (lf 9150341748868272947224) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027448465) (lf 12482773050) (lf 14027448465) (lf 14027448465)) (node (lf 1135039063399416036) (lf 1004411580500721714) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3424633) (lf 990902974870536212) (lf 1204243)) (node (lf 1089973376620322962) (lf 1116978477548273692) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1549304248486510616) (lf 981901280824475726) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16577880279) (lf 972885278027612228) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 107214061174830) (lf 8560118010396182773810) (lf 6107144219)) (node (lf 33539064438813) (lf 11274813480) (lf 33539064438813) (lf 33539064438813)) (node (lf 778331) (lf 1004413776705437704) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 1062972122370768988) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3244337) (lf 8707809033486695284744) (lf 1105927)) (node (lf 30239724216359) (lf 9664200720) (lf 8560181070686570725444) (lf 30239724216359)) (node (lf 15906463885) (lf 1135039055815114796) (lf 15906463885) (lf 15906463885)) (node (lf 13282160193960349040680) (lf 860285396503117862) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887652997285959254020) (lf 3211609) (lf 8117513225325939146764) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 9150368770466037219352) (lf 3154468903) (lf 3154468903)) (node (lf 118211795902611) (lf 15033172032) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974385) (lf 1004410481391730744) (lf 1974385) (lf 1974385))) (node (node (lf 10182728842672787832836) (lf 3506559) (lf 6936804525309719674918) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 116558702051356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554264) (lf 1080987070099226720) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 136905775456473) (lf 1004421477447696454) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237069845) (lf 138546787147840) (lf 8707755013380910923826) (lf 51129237069845)) (node (lf 516151) (lf 9298239969427482083368) (lf 516151) (lf 516151)) (node (lf 1013431976714764496) (lf 122604941901836) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8658034801) (lf 8559919828922833928200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 6936723446222775697420) (lf 13356032135)) (node (lf 1035923583082487942) (lf 138548129792016) (lf 8560280153176907939914) (lf 1035923583082487942)) (node (lf 1062970472298741900) (lf 123156980039726) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1925227) (lf 1044940128051331110) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3473761) (lf 882803388063301652) (lf 5301985295)) (node (lf 3154485265) (lf 14228324376) (lf 3154485265) (lf 3154485265)) (node (lf 121510599237829) (lf 1080987063388209216) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124957392) (lf 1062950674377728056) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 981891931351760920) (lf 8707755006783841157158) (lf 12282159251)) (node (lf 12416639129) (lf 1117009266290393116) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 122606687084582) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 1004423676739420234) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282853224602) (lf 1135039060579942512) (lf 7453331383668640809016) (lf 990895282853224602)) (node (lf 1728707) (lf 963870381587218476) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1004411577950584844) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 8117315064743311228936) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 7969822176946659196936) (lf 155655)) (node (lf 1564815) (lf 9297861653864642740240) (lf 8560280143281303289912) (lf 1564815)) (node (lf 1035941177349128326) (lf 13825065004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908965) (lf 122607492284436) (lf 1908965) (lf 1908965))) (node (node (lf 756683911430455428) (lf 3227975) (lf 7748461250260765179916) (lf 756683911430455428)) (node (lf 12416524425) (lf 8043483061248158040088) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092016033906830) (lf 1008906378532094006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 972882534281707562) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114908697059469) (lf 3342701) (lf 1044938474622779412) (lf 114908697059469)) (node (lf 11216124835161132335120) (lf 8855193845887406506012) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 135804116164807) (lf 136353804124246) (lf 135804116164807) (lf 135804116164807)) (node (lf 204517216764004) (lf 891820491177246788) (lf 204517216764004) (lf 204517216764004))) (node (node (lf 119307817394313) (lf 14228676652) (lf 7453367404769078444074) (lf 119307817394313)) (node (lf 102816351084699) (lf 1134999473395957800) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1004400582565707784) (lf 14832853149) (lf 14832853149)) (node (lf 8389369917) (lf 1062964968028889170) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 872488965) (lf 3260711) (lf 8117450172732132589576) (lf 872488965)) (node (lf 15100813469) (lf 1116971880478507024) (lf 8117504244514963456060) (lf 15100813469)) (node (lf 14698504331) (lf 136353669906476) (lf 14698504331) (lf 14698504331)) (node (lf 16040911015) (lf 122609640030228) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3293521) (lf 7674728317161321299980) (lf 11476787339)) (node (lf 4094009387) (lf 83567179038744) (lf 4094009387) (lf 4094009387)) (node (lf 132506252353681) (lf 1116994970222854202) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449960495) (lf 1004418177570586674) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570207763) (lf 3187075) (lf 990906273405468692) (lf 5570207763)) (node (lf 12617973938) (lf 95667980976156) (lf 12617973938) (lf 12617973938)) (node (lf 136904298930391) (lf 8265105228598277226574) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 1004423676336767044) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 13087719478) (lf 7748479285549995622450) (lf 10537361547)) (node (lf 68723839311917) (lf 1116985074618204200) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 972882532000006152) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1062977070374420584) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 747674506507747340) (lf 2617368583)) (node (lf 56628540137479) (lf 981863889644290064) (lf 8560199085085080240196) (lf 56628540137479)) (node (lf 15906611409) (lf 9150404811357684154414) (lf 15906611409) (lf 15906611409)) (node (lf 136905372803303) (lf 860290894061338662) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246859) (lf 3391835) (lf 8560280119092047478796) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 8264961083723387158552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 116562057609280) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584194665) (lf 936853738202202168) (lf 7584194665) (lf 7584194665))) (node (node (lf 1243008891726479364) (lf 79169333854224) (lf 8560118003799113007142) (lf 1243008891726479364)) (node (lf 35737953558553) (lf 113260167282716) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 1135043459767304312) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905708339416) (lf 1044943978019749958) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 51129505521685) (lf 15033983072) (lf 8117504239017405317170) (lf 51129505521685)) (node (lf 1564847) (lf 11677319212) (lf 1564847) (lf 1564847)) (node (lf 1013431976446263456) (lf 765688908842614796) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8657969217) (lf 882780298318872584) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541666230281) (lf 3326269) (lf 8117315066942334484492) (lf 22541666230281)) (node (lf 3825541159) (lf 8265105194513416765456) (lf 8707854109065387671632) (lf 3825541159)) (node (lf 61028331806791) (lf 8265069182209072152622) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255266891) (lf 1004400584847409194) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892722831) (lf 3162467) (lf 945853783786012692) (lf 13892722831)) (node (lf 7583686697) (lf 136349643374616) (lf 7583686697) (lf 7583686697)) (node (lf 118761551708356) (lf 1135039055815114816) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007731) (lf 1004411581171810364) (lf 1007731) (lf 1007731))) (node (node (lf 14429905047) (lf 107212853051420) (lf 8707800042780114944038) (lf 14429905047)) (node (lf 136901614297241) (lf 9298122869240100470812) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675162) (lf 122608834625599) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 1062960569982378058) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 6715299469142098378768) (lf 8560136028093227171896) (lf 778273)) (node (lf 1459221259480481796) (lf 102258876825644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925351) (lf 1004417075508805644) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7231889363602151653384) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7231970428395444469768) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 92368640737296) (lf 7453367414664683094076) (lf 2214830105)) (node (lf 58829979639883) (lf 15033172012) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892455) (lf 105015977410580) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3195211) (lf 8707691942095406694412) (lf 1138699)) (node (lf 1044936279962468488) (lf 9297861658262689251352) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 117659958689846) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314358828) (lf 1044957720505810986) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114909770817677) (lf 3178869) (lf 936856480001851412) (lf 114909770817677)) (node (lf 11289920815357025861650) (lf 85766202294300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061472918) (lf 138553095848026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147507) (lf 909834883244310596) (lf 8121147507) (lf 8121147507))) (node (node (lf 972865490711134344) (lf 123158389325868) (lf 7969885246033140170794) (lf 972865490711134344)) (node (lf 9224227824150620029098) (lf 8855220874082240544808) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 1004406080123928584) (lf 15101304989) (lf 15101304989)) (node (lf 139105067180221) (lf 1004423677678944344) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 8707754990291166740488) (lf 4630618117)) (node (lf 319523) (lf 8855220860888101011472) (lf 8707809062073997606972) (lf 319523)) (node (lf 14832771275) (lf 1135024762163740716) (lf 14832771275) (lf 14832771275)) (node (lf 9076870068535266164902) (lf 122610311200788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 8707754992490189996044) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 1008889885857513496) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 9298140900131284402234) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194319) (lf 1044932977064665138) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3416479) (lf 1062968266563715092) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 9297978754052024352796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622493337) (lf 981902380738756694) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147481) (lf 1062957277017636932) (lf 8121147481) (lf 8121147481))) (node (node (lf 14698111123) (lf 1597504) (lf 7305793456577180106802) (lf 14698111123)) (node (lf 11658900736126696652828) (lf 123156577386536) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 53332555800657) (lf 990866691188293640) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 6567671468958578475016) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 882782497342128140) (lf 9597689991)) (node (lf 100617059377319) (lf 1134986279256588304) (lf 8707800059272789360708) (lf 100617059377319)) (node (lf 14832672909) (lf 116559910010926) (lf 14832672909) (lf 14832672909)) (node (lf 132506789388457) (lf 1004410480183771174) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246853) (lf 3195229) (lf 1062940778772611092) (lf 10537246853)) (node (lf 131403384938639) (lf 8855274908481676066840) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 123159530176576) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 972878680487878712) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838675991) (lf 1080943082922598416) (lf 7674692302657953431590) (lf 5838675991)) (node (lf 66524279136281) (lf 123155772080156) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 9298140915524447191126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904768684216) (lf 936859785985917002) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 51131384569877) (lf 1080977167783411747) (lf 8707809056576439468082) (lf 51131384569877)) (node (lf 1597507) (lf 1080959575597105196) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 860290892316508172) (lf 827459) (lf 827459)) (node (lf 3195139) (lf 972852292208459784) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 7748398199865981878284) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 9150566924451595370512) (lf 8707908158857985982556) (lf 57728185999399)) (node (lf 61028197523471) (lf 1135023666007867438) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846266603) (lf 860290894329774122) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3342691) (lf 1062947375842476052) (lf 13892706439)) (node (lf 4362444841) (lf 9150548914451132366872) (lf 4362444841) (lf 4362444841)) (node (lf 48934106587207) (lf 123159127523406) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 945860937725395004) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143619751945) (lf 13087506460) (lf 7231925411090868355114) (lf 18143619751945)) (node (lf 136901614182553) (lf 9298167905236374257692) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725987057755) (lf 127558314950719) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 990906280049344592) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 8855121781696298680336) (lf 8707746009480191049784) (lf 1319067)) (node (lf 14295801989) (lf 1080966172666970156) (lf 14295801989) (lf 14295801989)) (node (lf 1925315) (lf 972882532268441612) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 6936777487219280986120) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 7969840191345168711688) (lf 1597573)) (node (lf 2214797329) (lf 837748699420786704) (lf 8707746011679214305340) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 963883575726948396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047274535) (lf 107758515421204) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3342667) (lf 7674692288364302270476) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 92369177608216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271052884099088) (lf 138550679928886) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104396091621) (lf 1004403883919212594) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936828446616682632) (lf 3309941) (lf 1062957271447273492) (lf 936828446616682632)) (node (lf 12550824083) (lf 963856087935975452) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 136355548954736) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 936856481008582724) (lf 16712130803) (lf 16712130803))) (node (node (lf 972878685320454280) (lf 136352529055788) (lf 8117504234619358806058) (lf 972878685320454280)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 891817738707189768) (lf 16980353181) (lf 16980353181)) (node (lf 139104999932092) (lf 1062968266563772504) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 8117504215927661133832) (lf 13221568645)) (node (lf 1876137) (lf 8855256889685120040976) (lf 8560280145480326545468) (lf 1876137)) (node (lf 15906463941) (lf 1080987063388209196) (lf 15906463941) (lf 15906463941)) (node (lf 66528037642341) (lf 129749620613140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957921293) (lf 3424599) (lf 7969930265536739541004) (lf 24740957921293)) (node (lf 7315234829) (lf 6715398552731947221016) (lf 7315234829) (lf 7315234829)) (node (lf 12470512451469747699730) (lf 13825065024) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16040911055) (lf 1062972119552196658) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3383707) (lf 6936741474914936373286) (lf 14161436819)) (node (lf 135801968418983) (lf 8855274910680699322396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905638552) (lf 1008926177526284378) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8121032761) (lf 909835982755938374) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618171440365453450) (lf 123158389325888) (lf 7969876243231931924530) (lf 8043618171440365453450)) (node (lf 138551150198940) (lf 1080980470076669992) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095537184) (lf 1062954524547579912) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1126035162746568894) (lf 7674476113383164837896) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 972854491231715340) (lf 11208351879)) (node (lf 127005875314855) (lf 119856431841296) (lf 8707908145663846449220) (lf 127005875314855)) (node (lf 990906280788394124) (lf 1116988373153087534) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1080992019110461608) (lf 1004417077253636134) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3154255887) (lf 3318163) (lf 936842186350477332) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1008889885857677336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 1117010363385823296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507057856721) (lf 1044940129259290680) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 107212584615960) (lf 7453367402570055188518) (lf 10268893331)) (node (lf 66524279021593) (lf 7896134290838605381660) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003542139091) (lf 9150593986731289870426) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 972888583004946506) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1117012567442522202) (lf 8707854092572713254962) (lf 103914386186381)) (node (lf 680003) (lf 100059853537324) (lf 680003) (lf 680003)) (node (lf 942187) (lf 882782499154460684) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 6789149491433807593480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 7231925394598193938444) (lf 92918464454791)) (node (lf 7046766601) (lf 9298239956233342550032) (lf 7046766601) (lf 7046766601)) (node (lf 114912858300615) (lf 8855446057362144362542) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 1004410480452206634) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3260777) (lf 1044936275599491092) (lf 9346855575561)) (node (lf 7583834157) (lf 9298140881439586730008) (lf 7583834157) (lf 7583834157)) (node (lf 47834326425623) (lf 14363033686) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 990895278490615868) (lf 16846315699) (lf 16846315699))) (node (node (lf 48932092846089) (lf 13087604776) (lf 8117396148228301717546) (lf 48932092846089)) (node (lf 67624059232307) (lf 837761893560320040) (lf 67624059232307) (lf 67624059232307)) (node (lf 1567320846489067610) (lf 105012487421960) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615725) (lf 1062963874087403600) (lf 8389615725) (lf 8389615725))) (node (node (lf 1826977) (lf 702640709660016656) (lf 8560199078488010473528) (lf 1826977)) (node (lf 56630151012359) (lf 113254932676652) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315726437) (lf 1044940126306500620) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 7969795155348894924808) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 7231952413996934955016) (lf 286725)) (node (lf 1237135) (lf 8043483056850111528976) (lf 8117540271112959230008) (lf 1237135)) (node (lf 118211393151111) (lf 131948912050220) (lf 118211393151111) (lf 118211393151111)) (node (lf 827461) (lf 122606686879764) (lf 827461) (lf 827461))) (node (node (lf 92919001391241) (lf 3342661) (lf 8707664920497642422284) (lf 92919001391241)) (node (lf 101716168335497) (lf 702645109048705048) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 12214337590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478765) (lf 1004417077522071594) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435957261) (lf 3244397) (lf 936852081955274772) (lf 5435957261)) (node (lf 7583834129) (lf 756690502258327580) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415315) (lf 119861129461846) (lf 135804250415315) (lf 135804250415315)) (node (lf 1675407239156744292) (lf 1062954528037240892) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 119307280507017) (lf 107214866432044) (lf 8117414162626811232298) (lf 119307280507017)) (node (lf 103916399648939) (lf 1008898681950535720) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 860280996443275272) (lf 14832853205) (lf 14832853205)) (node (lf 8658067517) (lf 990907373118521426) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1597579) (lf 3162407) (lf 7453367386077380771848) (lf 1597579)) (node (lf 6510092321) (lf 981863889644126224) (lf 8707773033276978577468) (lf 6510092321)) (node (lf 14698537163) (lf 119860995244076) (lf 14698537163) (lf 14698537163)) (node (lf 15638257863) (lf 122609103093780) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3211601) (lf 8707709956493916209164) (lf 10403029131)) (node (lf 128654538793098) (lf 783709901133545496) (lf 128654538793098) (lf 128654538793098)) (node (lf 16175079633) (lf 116560715317306) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 1004413779524010034) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3449251) (lf 1044946171204288532) (lf 1543675923)) (node (lf 1515699) (lf 1134992876326191132) (lf 1515699) (lf 1515699)) (node (lf 123709622509781) (lf 1008922878588747854) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880247) (lf 1004421477313478724) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 13087653934) (lf 8707691962986127622194) (lf 3959644171)) (node (lf 68723570860077) (lf 981877083783823400) (lf 68723570860077) (lf 68723570860077)) (node (lf 778327) (lf 936853734980976648) (lf 778327) (lf 778327)) (node (lf 974943) (lf 1062977062656868415) (lf 974943) (lf 974943)))) (node (node (node (lf 1006706695) (lf 3326257) (lf 8707836055084459556872) (lf 1006706695)) (node (lf 30239724199943) (lf 927820693310537744) (lf 8707755023276515573828) (lf 30239724199943)) (node (lf 14832771269) (lf 1135043453861691436) (lf 14832771269) (lf 14832771269)) (node (lf 13282196222757368004648) (lf 1004400584578973734) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887652997286160605188) (lf 3227993) (lf 8560235083095773691916) (lf 9887652997286160605188)) (node (lf 3154436111) (lf 819738699360550936) (lf 3154436111) (lf 3154436111)) (node (lf 133605361361107) (lf 16107044928) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856946281) (lf 891817741928415288) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 7453313359374526644262) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1008892084880932892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1117015867118256224) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 990900782491205702) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569883) (lf 138551552344128) (lf 8707773027779420438578) (lf 51131384569883)) (node (lf 516143) (lf 819750793317302316) (lf 516143) (lf 516143)) (node (lf 8302034753247350751392) (lf 860278797688422412) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8658034785) (lf 8707493781512778776584) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7231871351402665394188) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 8855364976076177129488) (lf 8707854105766852788298) (lf 1035927981128999046)) (node (lf 1695823) (lf 131953073193006) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 1044957720237375526) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3490145) (lf 891810587452260372) (lf 9731956875)) (node (lf 7583686701) (lf 117657945423896) (lf 7583686701) (lf 7583686701)) (node (lf 990910679573217476) (lf 1117015860944044096) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132506990739664) (lf 1062972119954849848) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 8117477210822571278374) (lf 14429642899)) (node (lf 16711622839) (lf 1135023664799907868) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855771) (lf 122608163479612) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 1044946177043005514) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939724) (lf 5756068777307456864272) (lf 7674692312553558081592) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1008906378532012076) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 909832137485139980) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8707610875103090622472) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 8117396129536604045320) (lf 286727)) (node (lf 1826959) (lf 756683905188560912) (lf 8707854095871248138296) (lf 1826959)) (node (lf 1035945575395639430) (lf 1736748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 105015708942356) (lf 15906676933) (lf 15906676933))) (node (node (lf 756688309476966532) (lf 3293511) (lf 7969822179145682452492) (lf 756688309476966532)) (node (lf 15637881001) (lf 8264843990133075312664) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1080963973643763766) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 1004421475568648234) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059465) (lf 3285391) (lf 1062952873400696852) (lf 114908697059465)) (node (lf 11216124835160998084624) (lf 783712100156801052) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9076798002144061571270) (lf 138552827412566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 204517485199460) (lf 891820484734795844) (lf 204517485199460) (lf 204517485199460))) (node (node (lf 119309428072601) (lf 117660831105068) (lf 7674728333653995716650) (lf 119309428072601)) (node (lf 138001260109995) (lf 783718698434543656) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305045) (lf 860288693024784392) (lf 15101305045) (lf 15101305045)) (node (lf 68726792364093) (lf 1062972121699680338) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 10805780625) (lf 1134986279256424464) (lf 8560226102284798001212) (lf 10805780625)) (node (lf 129207314800843) (lf 138552693194796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 118760074313748) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3162451) (lf 8117450174931155845132) (lf 11476885643)) (node (lf 3020251149) (lf 10200907800) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898670224) (lf 1135009369000771642) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449731119) (lf 972882534818578482) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 3219847) (lf 1044949469739221012) (lf 3422740499)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 9150548944137946316878) (lf 123709622509721) (lf 123709622509721)) (node (lf 9150697582724241866934) (lf 1044942878508122180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 1080971125167358006) (lf 8117414167024857743410) (lf 12550643867)) (node (lf 68723839311901) (lf 1134999473396121640) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 972852292678778888) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 630578715964833800) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 801717702841499660) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 1008885487811166224) (lf 8707773037675025088580) (lf 88858040197222780681601030)) (node (lf 14832771213) (lf 837765192497971246) (lf 14832771213) (lf 14832771213)) (node (lf 132506789404841) (lf 1004406082137194534) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720901) (lf 3440987) (lf 8707854071681992327180) (lf 86321394720901)) (node (lf 96218744414351) (lf 8855256894083166552088) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 1008919572671742016) (lf 120410953375891) (lf 120410953375891)) (node (lf 8657969261) (lf 1004417078461595704) (lf 8657969261) (lf 8657969261))) (node (node (lf 1243008891927830532) (lf 107212047745040) (lf 8707691956389057855526) (lf 1243008891927830532)) (node (lf 66524816023607) (lf 14228357148) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 8265123247394833252438) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905708339384) (lf 1044957722384859206) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 51129505521677) (lf 16107724912) (lf 8560226096787239862322) (lf 51129505521677)) (node (lf 4362575929) (lf 927837185984806956) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 1004400582834143244) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 909801896485748744) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 8707610877302113878028) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 9150548910053085855760) (lf 8707908152260916215888) (lf 2751782921)) (node (lf 44535523106831) (lf 981901278676992046) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255266859) (lf 860288695306485802) (lf 8255266859) (lf 8255266859))) (node (node (lf 11745222795) (lf 3195235) (lf 972875381952888852) (lf 11745222795)) (node (lf 4362461201) (lf 138548666662936) (lf 4362461201) (lf 4362461201)) (node (lf 120960574963908) (lf 14228766798) (lf 120960574963908) (lf 120960574963908)) (node (lf 942163) (lf 909830485197799484) (lf 942163) (lf 942163))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 8707854085975643488294) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 9150566931048665137180) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029609626) (lf 122609640030271) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1062972121162809418) (lf 16846315739) (lf 16846315739))) (node (node (lf 221207) (lf 684626312492679184) (lf 8707709980683172020280) (lf 221207)) (node (lf 1459221259480481796) (lf 12482723884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990887) (lf 945860934504169484) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 7674611221371986198536) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 7453331357280361742344) (lf 1106053)) (node (lf 2214830097) (lf 8855193839290336739344) (lf 7674728343549600366652) (lf 2214830097)) (node (lf 50033081278475) (lf 16107044908) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449944167) (lf 103360468844564) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3244363) (lf 7231970430594467725324) (lf 1006739467)) (node (lf 1400875) (lf 756688303235072024) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 123157516910646) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091627) (lf 1062954526829281322) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114909770817673) (lf 3195253) (lf 972885277557686292) (lf 114909770817673)) (node (lf 12550856883) (lf 10469343260) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320454294) (lf 131948911886371) (lf 7969903260431649685546) (lf 972878685320454294)) (node (lf 9224227824150620029082) (lf 9297942731852075089960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 882810539452432392) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 1044953873624399960) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 8117477194329896861704) (lf 4630683653)) (node (lf 352291) (lf 9150368766067990708240) (lf 8117540273311982485564) (lf 352291)) (node (lf 15906513099) (lf 1008926169741606956) (lf 15906513099) (lf 15906513099)) (node (lf 1908841) (lf 127556167467028) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3293523) (lf 8117477196528920117260) (lf 1155085)) (node (lf 59926403964941) (lf 1080947480969183256) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026183699) (lf 8855446063959214129210) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194287) (lf 1044940128856637490) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3506557) (lf 1044956066809085972) (lf 14161207443)) (node (lf 101717107957927) (lf 837755296893321244) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026649) (lf 1008923978503028822) (lf 136903762026649) (lf 136903762026649)) (node (lf 8121147449) (lf 1062957271447494724) (lf 8121147449) (lf 8121147449))) (node (node (lf 12550627467) (lf 14228676672) (lf 7453367409167124955186) (lf 12550627467)) (node (lf 12685107357) (lf 131952670539816) (lf 12685107357) (lf 12685107357)) (node (lf 70925010313305) (lf 1004423672310235144) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023615) (lf 6789032397843495747592) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 909804095509004300) (lf 10134560903)) (node (lf 96218610196615) (lf 113259361976336) (lf 8707836088069808390212) (lf 96218610196615)) (node (lf 15906414733) (lf 981880382318706734) (lf 15906414733) (lf 15906414733)) (node (lf 136904835899561) (lf 1004411579695415334) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 702640716170477700) (lf 3244381) (lf 846770192460890132) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 9150422813661565763608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 136353669906496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 972882535221231672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691175955) (lf 1080943082922860560) (lf 8117414160427787976742) (lf 3691175955)) (node (lf 35737953443865) (lf 131951865233436) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 8855446079352376918102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1004417079669555274) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 131955624009840) (lf 8560262125584258891826) (lf 51131384569869)) (node (lf 565315) (lf 1116988373152940076) (lf 565315) (lf 565315)) (node (lf 876647) (lf 846753702135431180) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 990866690986377224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098951421958) (lf 3506497) (lf 7969759128750899150860) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 9298140877041540218896) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 8043744282121173909550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 846770194809847850) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3178857) (lf 846777889042399252) (lf 13892968591)) (node (lf 3020234769) (lf 8265123213309972791320) (lf 3020234769) (lf 3020234769)) (node (lf 65426915254343) (lf 131955220676686) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 1004418178241675324) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 963877533110681628) (lf 8707664936990316838954) (lf 31337759285257)) (node (lf 1116994424628641944) (lf 9298239962830412316700) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555816989) (lf 860264503768612872) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1004423677142073424) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 9150269686876188377104) (lf 7969885253729721565240) (lf 1319063)) (node (lf 1026937276495052932) (lf 1116994970222805036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 972854491702034444) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 7231925392399170682888) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 8117414143935113560072) (lf 1138823)) (node (lf 4362346521) (lf 79169132527632) (lf 8707755018878469062716) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 1008919572671741996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927719) (lf 122608700391444) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3359055) (lf 7748479264659274694668) (lf 2885804043)) (node (lf 102816082649227) (lf 8043537104443686584344) (lf 102816082649227) (lf 102816082649227)) (node (lf 12396716473473078771728) (lf 8855419040162426601526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 1004406082942500914) (lf 16175177957) (lf 16175177957))) (node (node (lf 936836693155233932) (lf 3342709) (lf 909835981346619412) (lf 936836693155233932)) (node (lf 16308986035) (lf 981870486713892892) (lf 16308986035) (lf 16308986035)) (node (lf 66526426882073) (lf 138554572243056) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 1004417079266902084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 138546786959395) (lf 8707800044979138199594) (lf 1269787)) (node (lf 35738222026797) (lf 9150404808059149271080) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 1004411577682149384) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548160517701820) (lf 1062972122102333528) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1155205) (lf 3506479) (lf 8560226073697495678984) (lf 1155205)) (node (lf 1876101) (lf 9150404794865009737744) (lf 8707854098070271393852) (lf 1876101)) (node (lf 13624713357) (lf 1117015860944044076) (lf 13624713357) (lf 13624713357)) (node (lf 66528037642281) (lf 129757338238996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 8117504218126684389388) (lf 9887580933094851559428)) (node (lf 59927477723149) (lf 783709902341521432) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512453668770955282) (lf 1736768) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16040911023) (lf 860290895269298232) (lf 16040911023) (lf 16040911023))) (node (node (lf 945853788618670227) (lf 3408255) (lf 6936777503711955402790) (lf 945853788618670227)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187843240088) (lf 1080983771564343386) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8120901689) (lf 936857586962661446) (lf 8120901689) (lf 8120901689))) (node (node (lf 1286173) (lf 131954482479168) (lf 8117450195821876772914) (lf 1286173)) (node (lf 1564735) (lf 8265105207707556298792) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095471648) (lf 1062924286098661384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 7748263089678137262088) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3326265) (lf 990868890009632780) (lf 13355835527)) (node (lf 100617059360903) (lf 123154966773776) (lf 8707854103567829532742) (lf 100617059360903)) (node (lf 1062963874826322060) (lf 1135002771931004974) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1117020816129425576) (lf 1004418176765280294) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301739535) (lf 3375457) (lf 1044928579017981972) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1080947480969347096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237843) (lf 1135024762163740736) (lf 121510599237843) (lf 121510599237843)) (node (lf 1085498367919587536) (lf 1044936275599810616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893319) (lf 878301993096364056) (lf 8560172046994641551398) (lf 10268893319)) (node (lf 11511056563710617518104) (lf 8043708243428550230044) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 138003542139083) (lf 9298239996915272777818) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 972888576562495562) (lf 8255332443) (lf 8255332443))) (node (node (lf 121508719730829) (lf 1080987063388209187) (lf 8707908135768241799218) (lf 121508719730829)) (node (lf 1614019) (lf 12214255660) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 1004410478438940684) (lf 876611) (lf 876611)) (node (lf 3318163) (lf 6936723444023752441864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3195205) (lf 7748434228663000907788) (lf 92919001325703)) (node (lf 57728185999369) (lf 9298275985030361579536) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 9298167915131978907694) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 891817740988891178) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973581) (lf 3309929) (lf 1062950674377408532) (lf 1140973581)) (node (lf 7583670289) (lf 8855446045267516456984) (lf 7583670289) (lf 7583670289)) (node (lf 103367511432038939215151174) (lf 14631469146) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 1004423675799896124) (lf 16309182643) (lf 16309182643))) (node (node (lf 84626873552489231146975240) (lf 1080956277062172707) (lf 8707691958588081111082) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 92363272060968) (lf 67623924949035) (lf 67623924949035)) (node (lf 1567305453124927516) (lf 74773166194696) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615709) (lf 1062972121565462608) (lf 8389615709) (lf 8389615709))) (node (node (lf 1269911) (lf 702640711002193936) (lf 7969930289725995352120) (lf 1269911)) (node (lf 12027736550504854511682) (lf 14227603500) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 860261) (lf 1044957718492545036) (lf 860261) (lf 860261)) (node (lf 3195157) (lf 8117369107938839773192) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p35109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136e1f284da8a1f16bc28745118b5e14422e4c5ab0b9115c62d685708adb16b42b6456b8b5a15aa2b7c5ad0add171e2d585c68b8b16ac2e245cb8b56172a208c3e108210db61b69390a777184498a536d87ca4db296bc3cb25ad4ee635b86e4a76f04ac189932902994ed6090805d04c94ece0c093b191c62036493880c85b70984133862d05b5207e40f81f2a75f00dc1f853ad829a4eae99a83f0a75304b41f753a790b222fe47488be90af249c42b53a580ba08429d1c6b70dc14e861178120a73f1c341f8939d910a24729cdc12b07dd4e66402891c8d2f1a5c34e85f8882301943198410a72f03cc077802aa72b00742f58240a72717c40118264a7230f2c391816106854e3e2d187cf0b794e3617b82f914a14d8e9c69363153a0d345cd536386ae4d8a9c6cad9190e0d445d244d987ca13629c5c3cd01d64aea9c4c03b26de4e1e2f28240a70b18a498d801704cd4e0e0dc80e704214e06304865e903721ec40d537fa6fe283c17e8a16a6ff0bec1838b88a6fb08bc0c945c18b4617021fbc03d07ed4dee314865e9fb31acc35885f897330f2c0b0833e958f238c492c92712492a665638b9915360d3c54c4b9986b60d545cc4ac786ba0d4c1ac8ac69f8b40847e281d11fb14cce999937b03aa075c7d7537b9fae07447e153339f963ee40e9901e973f184c9994b4b8f561e621f7c3d7006e052c99a83ee89b31bfc26c4aa5973e2a9259fccd716962cfc1cf8b2489b304f426c537987c61a0c2fc4cd799ae30241d08bf6872f0f241cb537783ea07fc0c94c91807601640444b9f99220d5c1a68b9e99232eb41a88c9095a307f41058192954b2b44552834b15c14dd69b5936ea6e716bc2d5853ea6e30c94015829f036e0e629b7c05904cd4db62d685af09a94dae318862d0f790c4e11c8312a6d308a40c94cd7874a0eac6564cb396ca32cc1d08cd6a6cf1db41cb536587ca13629b1cac906962b629b0c61b0096191c03a935f91fe1fb646e87eca6bb08bc0cd535b87c2189c20653598c52098a1ccc3c907314d5e0d781e6a6ab1a0c05982a885bb0f3416e5073a0f241cc15890a6a0f30aec1569078a5030ae494053538c02191a9a8ca1114260bc450b534f85b24d3635f86bb0bf10fae1eb83eaa697147c28e8d18a6934d240be817920a14d26847817720b94d1e30083eea68b29d4505857914fd4d0e08381091f6d4d063d58752a67f3f9c138904aa67b058c28943ed806a0fb299dc23701460a72442c8dd1109201646e8804a6730d74386533787ae074c9679305266b221c403c86f100d4cce0218240a50f18cc94353318952172a997c7c307a54cb61eb83ed8c0a0fb2995c09b25f14a9630192a4a653048c3fe53278ece1ef2992c3e10b6216bc208532384664c3a3a3c7470f794ace0bc814a9093028c14d419d8de204ac38792b30629048e4968848823b048c0fc811c833306640fb819ca64304f426e4333878a0cca98fc03107da01c498ec7e710fd4c6e3068240a63300c41f653178c1a4c5601f8240907b24f441e531383f6083408d531191c2205649a88148ed3148449147678ed21d9c2fc530f81d60482986c1a50aad12262d880f709114c2e3b784c70ad94c2643b88e791d2239a983c3c90eea1ac43de41eb8b5616442e441e983d207d40f552f38bc64bcc349530582560532981c62100a6100a3f3c92f0fcd4c0635b86e2a5ff199c8fc497b84fa25ea97ec5dd0e1d202645d893d10114bee3c48692a5f300b408280c0a5ef1f4c43e43e987ae0fa297ac5eb0bca1032979c903125a23b2978c7890e1d4bbe36592ed8cce1a3a975c1bf02990fc61eb83f0a5d319a415b868ea5cf1e2c348480382e2052a3edc8830fb6200c0a652e587da1a4c971c881120f248448352e18f161c3a96fc61b25bb1b3432252db92061a3a96cc7db12361c3a96bc72d02da0d0a449c893125a21f296ac10320194b4e366868ea5a3074c06252cf8c0e00dc1f852cd825a0532965c21b03e616f440e893d11bd4b261ee86ef025a12fa963c90f10054b16449892d0fe14b0e0aa87172583060c3a1880f11d224a295fc4a3257b1ad437152bb8d6e0b72491c3c502a61c6419a874310aa24f449140938152035a048c093002e02422e6c5ab0b994ae63a287bca56f18a414483390d2b018413346918d2a174434852b58cce1a4a956c7750729001e003800525594ace424892d122912263608488a5630f3416d52af8b621b04246529b8012000c94d52ad8de20c4a94ac16106ca064a418c5b109111f8e3f18830911f23744474833a52a20ca444c92d11251f4e3e98888a557001c000861d04a14a76003800525394aa64968832a54f222c44a52a58f161a4a42fc7e310bd46363348667231922d63ed88b4a547002400092a18c36100247cc6470faf1f5c47c529f8c8e1764383529d86f61bc418a484f8fb6213a445c7d711154a6e3338420a533225c49088b2906f1f7c41b529791264a564968902905324bc414489b8c1a184c308925c85af0f3416b47df8fbe226a413c92d104d4a4e1ef83f6a5231874323528f82ce05ac015528d82d20594015528b82be057401552898dc61824372528780ca099a942c861127a24c2941c07d010600aa940c2bd055e462a93fd0910206403a93ec6d30da2484293dc6d10da6490293cc6d10da6477a93bc22707a5) (ReplayFast.packedGroup 6 0x54ca3b547b8356078209bc13b026e08429abc1e726ae06b415454798032007c04754778f8e088429093b0a8eb06bc1db81e0a8e70f240d78210a8e306bc1cc546f892233e2a36c6c101ee122aa28c15b28a151ae05494698cf20a9a331c2a7015a02a408f46618cc2179433154678072035aa32c04904a551563609454a8c71a0415454618eb61e42405c863101522860b2833e88f311e445088e4a8bf058c28a545d90b624faa2dc4dd09dd516612b9406a66f1f0499b5457a72e0b72a2ac0f705b9514e0d781e4a60b16640ff815f02ba4f7ca059304a8a31c6c19953bd89124d549de442d885a06e42b7544f836a0842a26c2011061206e40d81da927324e40ec544b8c020fc2a24c0490c3a1f72a23c1a50aa951163eb88eea88718cc032840ea77b03dc9de5441806a0fc4a1fc0c10ff6221aa1ec7d710fd50ee03482430c6e0a52a1cc22d0b95509e1e49426a86f080409053f1854e0a8c34193f0a86b233447048bb9176237c2e0543380b200aaa18c60d0cbd1f6642787d8a827068ca09542f835606b4015542d84860a52a09c3a9282550ae3fd890ca8531c943de54278ee20e5ca12c6f90f79508e43b942191ce1702a0fc0350189507634082aaa837068c1d081daa83315ec3e085bea82f1eb41cc54158346504e3ae8384a82319e4152540d8d6e03ac372940d0241503e3c8891b10e5503614592ba9147228c47a53b18b824ec40c1540b81aa078aa04c593125d501e16b82dd0d760aa2a02c2070325500e2539300a7830f4c9e08182a8034a341a253ff81ca11ea9fec7770ae14fee04393f9845e04629fbc16106854fce3b893f2a7eb03a409053f383660c8c1cd53f1837615ba49cc815103d206e40d8938a7df08cc0768120a7db1d941c253eb83f2081c0ca53e982c20d129f3c05904c94f9635a80ed257e047c2228830a66f4cdc2df53e38d6e1b7a997c22d265d4f86100811a8aaf06942bc875b0aad4f7e11481e2a7bb109c24453db81a6047a9ecc1bb0eee15ba9ebc81111a54f5607592b0a7a71a8c3cc53d1a622076a9e7c0eb277d4f3698485bea797068c0ed53c9a73a0fa29e3d39d0e214f1640c81da925f08cc49753c3902a202a9e0c80f10ed4efe35b92b0a77b1b0495845c98a6a17229c8c0eb01194e3630586270cbd4e0e25485cca69f22d444153478eb6155299bc7912663246c470532f8b2a172a995c88510451f763ee8822a63f07cc47a53198c0e4e7a986c90f0bc54c16066802a91d31d6c47452fb91ce16f2978c09301ae03bc16b52e5806e4e7a965c6b705b14b0e2d192caa5670f5c972529f8bfe4a7a950c3cd269d067611c819ca4ef0f5c98f50798a3e4b0a552c2b920f1251e01792b292470d5449149458c064bc24a1c60325f51da61aa876892830bd49c6493d8b5a4e0a49ac031268d24ce54c8aa4925f16ac998492d87824cba493c3d72631248601b9336909319c44244913856e4caa474c5a5261923761ec92a091a300dc982429d846e0a7214dc237053510961ed84248b7f168c2df43ff87b20ffa201c3d908050cd61e2833484a708d41294251846a0942127c235049d10861ed8420859b0f1c166431584720c5243dc3c124ed0f4e1e083d2897b0f7425e440187b2100225cc3dd097112ee1ee84ba8aaf16942ab44798b5211e2410c87b104121e643d887890d321ec434485b90f6216a41dc87b1075204643d881083e723a40f9481991d22062451c8e9114521be47488d0901f23a4407401590de0052436c86f10d9211e43788468ff721bc3fd47ef90de1fba429c86f10a51f7646e87dc91b7237446d48ad91ba22b23fcc8dd0ff122de46e88b69223244c48848a19226228245ec9271179246e49a8932919b24d44664863926a218a41cc935107123c649e88f08fc324f43f048cb927a232a45dc93d1175227e49e889e90c324f44304855927a2152487c90f1235236648788d89193243c464485d921e217246bc92111ad22a649088a8912f248444b486b924221aa422c92110891fd649087f4918b24bc46248a7925e229a421c92f108523b649688ec8fa324b43e848af925a22ba3d4c9430f5124fe4a387a8927724fc3d448f5928a1ea2479c9410f5123c649d87a88bc723c42f148ef91de178a476c8ed0bc5209647a85e2904723cc2f141f3904607ca410c82503e5207641081f28fc320740f940158fc200523eec7dd00291f663ec80148fab1f5400a47d18fa200521c0c3c307010e0e1e18382870b0f0c1c245598b4a15622aac5a50aa913fe2d384fe8a03169c28045038b4e140a23bc5a908ed11ee2d4847a883f0f6c20f442387b6108a20ec3db083912fe1ee84be8b7b168c2de538f844e4e3a9c4c28327114e16142938487ef0f7c1fb4c918506324299ec5af26794d9e1e49366a67719c499d53218dfe4c82967c3d7259d07ae11681eaa5eb016c97a530387b24c0a985c5ad26154aee1e692baa55b0f2495642d9879a0b6216fc3cd05bd12362d8848c8ad316b42b4443187c610c2243c5b1090d12162d88484891716c4245434187960d021a2c3cb06890d1e1e5834689ab0f9426a439b87920e6a1cac3c907290e4e1e4839289bb0f9426e44d787ca135a207c3e1081d145e2d785168a2b16bc28a45138b5e144a19fc3cb067d0d0e1e58342881b0f84206440987c21022205c3e10815)) (q (ReplayFast.packedGroup 6 0xf3417d82e51b8e3172a94c07300f2012c710c1771c41545e7638dd10096545a9c3c3cb079a098400b9386aa4f0dec5f6538787960f349c38262aa4b3b8c96f8ec6aa47005c1204e5187920f2c1e682a51ca20a8aa90c5ff0c0e3cbaa8fc2832999547642b881caa37243c3865519809601d2a8bc10300e5541e1e483cb079a098413180212a0d545604d80c0aa271f5c322551187920f34a87c68301660aaaa86c8bf11e9542e33488ecaa1319c42105421a8422162a83c5ef0649541609594db2a074e644a355018a42353aa6dc5ff29b553f628e8d5ca9f7147c2908a6c94df29bc4fb851d14f153e62ff873b26c153de1408edca9c716a407281f293db27b41a789eea9b71bc47024e698f76123c372820d091637f46f08de71ccb11a43698a669cb70f2c1e6863300ca09a2728c5ed003e09a21ffc61b07fd3936282805b081d39260518671084539163cb81df0779390644283f09c0b1cec3864dc787960f346248355157d360e22b81e295af0f241e58ac5827a1bfc1924aab8b86151242dcceb06aa323a003caab007e001c98d829110b6371c702485b800e2aac01f931b0522360c42d8e49041208340fd83cd079e39341948e451c0a064c017817729d6181ca7b8e5105c60bec225812113d5001e7028e5b1cca2aac6568e4110b6392410483c903f61edc1e6874f0bfe1cf473480071b06064c0bb8ac515720a6456b400790b639241e683cf1c9a0ca472286f129d61c3448a8123000e28de1a694db05c60bec51b80871589536e55c8bd7010e0bbc5164e69955632b4720885b1c921ec45cf93bb1ca239a401b94eb1c8a0ca4726879b056a1e2c6234e5b90b6371ca718e65155632b4720885b1c921eec3db94f915a653eca6d81131cb61b943a786d30e7a33aaa7dc85b1c920f2c3db8bdd06aa1d3c60454f995561eec1e6808729b62f2c50f82f3180e1b9422886e0a9b7399442d8e490f6e0f343a7873d14a60b9462e4ad387920f345694dc7955632b4720885b1c9208241e481fb079a360c0c9817715a72b4c55f8299155932b61e483cd29b52aae42d8e4907921edc1e68dc729f253ec5558e650e9e1cf46568c5d05323904a7a82bd1cd12aaea7d8dc71556381401983291c8a216c724820903f653f45cf931b1ca200ec3038d8303264ce40bb8a9aa9fb53ec7028dc710b63924104820d03f60a446c18119032605dc08189eea9f753e46e38aab1c0a00cc1948e4510b63924a7586031cd253d41578e40a9f3371c5558e0500660ca4722885b1c9253e4a7d94fd1cca17fca7554ff8086184c94954fd955653e4a7d8dc71c0a00cc1948e4510b63924a7b94eaa9f7216c724820903f60f2c6048bdd06aa1cf41a98aad1cca2dfc1488192a9f3371c5558e0500660ca4722812b0de2216c72487b70e621d3ca7b870d29d64ce448e8b7f100a0a440a581771b0553de702885b1c92082410681fb0c0e180c7288e69173e11241488e5b0242360c0c9810902ee27a2a78c04325252aae6e38e4d1556216c72481fb040638140f081d1079e2c52555c2bf05662aaaa77c3cb17b730241a68bea90b708340fd820306560c9c7268e451c0a216c6e381e103a22f6c7288b9f051a360c5fbc1190572040c4fe4bdb83a21bc409583d711a21ff4963812311060c541f6837b155739a4a7a8e4090b738141938e45065639341e4820d03f60f2c1e694f106de0dc4146828f1b0653bca7a8e41055a0dec5ed8bc915562fdc5f682ef05e2087c0bc9493143a2fd442d87c9024212b4475848f0b822fcaa7ac3c9079a5042a79c2ad06f62fe2a77ce651c9a1ec43dd94eea9e300fc1958e4d0f621eec98d93bb1cca53be3708e690f361b34a76c78b05763112a75c6f1025653a418988510246201448a814b06b61c32a74c34f069a539a99cc6f1025653a418988510246201448a9339029553a61a8835329cf052c9cc870ca9cb12ac08f54e39c921edc732874f04f61cf45d652d38bfa4b4aa70c09b0189537e1bd8314a9bb182c94954db81520a8aa6cc61b0096100aa6bc61b26a5535637a81330979534e378870ca74f4e9c28154d18c160fdaa67c373032d53361e583cd2997016413054a58a3e5292a64c3c30eba23c2a63c85510e1531643c893e892f531424b8cf5092a297a24bc4970922295aa62ca6119ee124c68b44d18bde10342688516a84b196437046fd8dfa5092a61c75d0f21530611984ad0b9552fe11984ad0b9952f60fc8830a97707fc2b854b982c6065223cc22501be11e42e041e781a608ac0f354b7809200c403a94b5a63a0faaa59c1bb0eee15b2a58c08100f600aa1c1c1a30eba0e0aa57c72b068d52b638d815b066952ae1d88299282952a61d883a917e9529e2bd81daa94b055438b8500a947215c432549f8152527aa50c6d512221ea2a4fc2a9293b179c98a549b8b82524c42d88eaa9334a3401583190685525e2bc8d48a8df3464a378d1ca92b12445ab53d1843606942bb93d10b7951f61aa947ca9270d540a987190669524639d873f2421523e28f8d3695d32ba4a23d34b1a1141763ad9446987707540eb905c964f523461d8577164d52362ba857b163d522e02c803b011d5206a408bb0a91305b428b53b184424ec254ac5751529521e3ad9336a90b08840c15483a90234342908ae6a903146c28e8aeca8ff054c0aa8be4a8fb) (ReplayFast.packedGroup 6 0x1fa60bd814a8557040c0604007800e547c15587e9147a00bc0168dc2947b0aac3f48d77006635f23f4c2ab1b72363c6dc87e90d0a54ec0038e5b0f7608340fd8a3d1b16110c21f84390b963c6c24586df0242125a51ed53b041a07ec797844b024228f26c5cdb90fd21a14a9d80071cb61eec10681fb1b4237847868d8b1b393686342953b0f7608340fd8f131b42362e22586df1b8e04846fe8d8a9bc31fa4333861b1b720aac6de8dc70896113c6cb8f290bfa09f4366864511f6241c3c4868a9b8f08340fd8f1b0c2604846fe93149b7b11a494d92a7254536e6a8f80068fd30aac003951f0fd236f46dc8dc7006200b46ed4dc79b2e00d46bb4db9800e547ca9d8e5b0f76112421e93130dca371c6dc8e211aed371ea9d80071cb600b46f54dbd9c0200b46de47e9800654ec0038e5b0fd2112c21f84571efa3dac7d48f5108d24a8c4468897084219c47288e968fd3001ca8f87e91b1f00c401b8d7c8fd3001ca9d8e5b0f7608347868f2f1e6a1114228848d1e263c6c23486e50da633da155d53b000e396c1558d8f04d61fa4732951f050237846cb8f0d1e5e546476088ff0fda371a6f0c0072a3e54ec3dd820d03f6112c22b86df1efa04847d48dbd0da604246f04e658d0a1fa46c782ab2a76001c3dd820d03f61b84a8f8dfd024239442258f2f1cf21b341588c169bfb1eeca9d86850dc2001ca8f8a3d0d9a37f46f086690cce54cc225843f1eaa04246d04a3daa763cbc51e843f1ecd37f6003951f0f7654ec34286e104d6396c2fe86cd1bc237f434789050fae54642258e7f1e7e04246ce4dfd879a379e17282fb18b537861e68da794a228d41718a2a947b1eec0038e5b041a104c246953b0d0a1b847978f4d1b72112c7bc86d108d2042453347e99b1e09ac155953b000e396c3dd820d03f63994a8f81190dc21fa47978f4d1b723ea46fe804b02060af451586d11ef210cc7b3809d01821fcc3f380728fd31eeca9d80070dc208340fd951f02320a0413587e91bc219a43338da70d9a28f26d3cdcb2a22379a51ec0072a3e0af45158103020e365c6d384331b411fa63dd953b0dc208340fd8119000e396c1e68f351ea236f47718e010c36012c08180730fd21fbc3fa8901147a1b4c7be84331ed6027406082e7146528f61e5864914a20d3c51e4de19bc217f400386cd0d1e0ac415e8e511b953ade3668e81857a1a3a73fc61b0bfa4b726f0c0072a3e09ac72d890b120a1fe43eb8de11d0217f436682bd1d0a001c72d8d9d1cfe040ca8880c1013a3cea6f0c5fd25be3782742c61b0c893a0648587f912064aa404d82b70536030436682ef180d39a6763890a9ccb0aac734953b000e396c3dd820d03f6547ca7a81191cf23a4c6c38e7f1b96040c224843d09163a143728e651d0139a66c782ab2a76001c72d951f1cd23cbc7a68db91bfa112421e8103055e026c7bc8f672a2a11a433887f111121082734cecd087a1124003951f04d63adc7344ecd800e547ca9d8d972a32376c08182af11fe3b1e3fc95149cd308340fd81192a76001c72d8ec71aee37ae6f581091cd13b1e3dd953b0dca001c72d8e21020601cc3f487f5055e545275bc0072a3e08340fd81191cb63b1c21e8ecd08923ada766cd7700963782763cd9700963c3275bc7bb2a76001c372951f1cb638840258f0d000e396c79f820d0f76122c0fd84530b96125a710c20d0f76122c6ce8da71b421b4c083846914cd36ce372811f0da6041c5334d8b8212362a6c7d387000d362e1e6827d26a10aae003951f055635f41558d8b04fa0aac6c5800707ce54eca90892710fe1f5c44387fb0fde396c6c78e211b6639fa710ce51000d36ce0038e5b07960f346d986450c2a098c1348281008a3b1c71080749b67001c72d86cd0da63d4479f843708a23cec6f080a302060abc0604d8f8556362c1f3953b2a42249c43f87d7110e1fbc1e6804b0c3601cc32282f3060e314a6c5d53b1c6d0aae00383e72a7654841e483cb079a36cc135826104c6541c00f85ed0556362c493887d024609f475b8e9304f204ac76e832b1d9a3c026c5c3c9079a001c1e5826b04c617b4130801f0556541c1f3953b2a4236e46c58d8704f604ac1f88d8f10fa0cac0918d911d9b1bc4a6f4db3800e0f9ca9d95211cb63b346dc8d9d0c360fc4443887f0ff61f5c32286cd0da636f46d394f5086e11342288d871b4236cc6bb80a3055e4b42766c00707ce54eca908e5b041207ec1e583cd124e221c43f87ef0fae3b34022804b04c209a47a682810c2a064c763864502ee54a47a3c2f3060e2afa766c00707ce54eca908e5b07963b347a6892700ea01cc441887f02e205dc0818109121e1f5c7638de11e7e0a041bb8451089e1cc47a88f470f124a7a766c00707ce54eca9083cd124e01d4039887f02e205dc3eb951729ee3b341409525974a0bbc5c85517800e0f9ca9d9521124e21fc3eb8e5b0796545c14083770e62535c0818dfca9ef001c1f3953b2a421144a9294f7270d549672d83cb29ae5494140873106ed54ee00383cb079a0a149ac5539825a052a766c1091d9954de1a68a1aaa6b321c1aa8cc8aa6739e4a888f12aa6300c41f8931d00e554be36e865aaa5b05c41f755199cb63c3430d82811d8209aca9094ef8e7a191a6e3c7b700965464039874f02e20f2c6e394ef2a570d541ad8bdc9b8f))) (q (q (ReplayFast.packedGroup 6 0x2b345508afda7a61a6c12ec343068a0c6c12e85f895eb1aa424894a095c73e842d587b50e9e3b842d78afd13f22bd458049f98b5616b454a81fd040a15d40f180d3157627e417d8ae295fb16ac2d687b50e9e3b842d78afb15eb1cfc5364a95952a2bd457b857b15f92bd62bb8579160529b62a18f9893b3276453685ab0b5e1ed457a8b698e9e150a57ac5af13b229b477087b51f321d4c39f8af494b73c4c44349d993b22da45b5844d08823dec7b48a5b1ef6083c2d781fd0b62046c03d840b1e9e11a46784b6b93b254fc7998b691bfe3eb45b584351ed2550c1eb83ed110e1fec01a85ab0b6254bcaa24b6b8f7254ea5b4c9d90f72113c22c953a93b316ac2d785ad1f422da46a789d916d615e45b68d5893b316bc2d685ab16d2353c4ec8e391f4208140df93df01a6296c7bd8451089610e47d68f331ed200dc30283f10a92221c7c588072642051caa5c12b1d712da671c8fa1040a2da49ef81bf0b5616c40698a5b1ef612bc228844b08721b147d68f331ed200dc30283f10cce21f444388811112201c48381470d1600442ba842296d33e845b48b6d94da2b443d7879916da020404393d304812db62d585b114b63dec35084ae96d32da42d785ad16d9552608c84aeaa7f1ee422384532a773dec36f953b2a7d551615e818eaa83113437055338d421e626aac6a10dc129b6aa295412a6616bc10285ad14da5524228844d0d424f7c7d08b6916db35542bb8b6caa93550caa04b698b5e16b42ba857b16d129b6aa087b92a665514aa485ab0b5e29b4aa586e0aa9b4cd40a3554b8b5616bc1028451089a30c46ff93df017a2daa462c8c510fd5516aa2954094b716ac2d885af14b634242498cf0aa9355043dc954789561b92aa2c7b90dc9550e3dc86e0aa8354cc2d78d0b0b5e0dbcaa08303176155062d78cc0aa7f16ac2d78d08aa7716bc2d8953b0b5e342aa9ec04924ed54ee2488cf0aa6716bc573552f81f612baa23c7310b5616bc2909446aa3f016404748fd921e23f2a8bc6c50d494a462d785ad024a04b40958df31b9e1bfc26e4ee3aa2e37fca9786011dc6374c1f8887f0fae1cf49484ee3aa3e37643008ee2aa5f547c6ec860104f6374c771c3271b8a373c01b86f102560fc443e88871106048c4038ee2aa430f94990551faa4209eca8f5529865e0c4aa90d5170c020fc443f87d725221cf4a8fc32b1ba539063228e4100e554666f284111b91545e01b8dc4a9af016c20552918c0216bc2d894d71bca10449488dc896c315d45b055118eee06ec1cc55078cce181476354fb894e4cba379c6f30eba0c52a4ac3b926cd2d36a4a8b4c952b2a3454a8a8ea9ef0da41a2532982561bc40a59329062953a6a1e8644a9bf18043a082750c8d4b7613e92dca7c307d49f04a6fa9f629ba702c5ff1c0952261bc82a8a8cb014c12853d78e96197a9c3c09d025a074c2a4814d0ffa2224457842326a3177425f47f7a58e1fda970c9431212243c96fc6ef128922de45b8850a5a3003420152a78e76148a951c1d125994a7e3c68b669efb1cec3204f79820a031a0c7c09d018106260c7818904213dae30e804904a13d5604e8f549ecf186c02584009eab199c2104a3d8c3628f27a8ce2103a2247440292cc9e9b0cdc1334f3f8c3a519279dc8290fa93ca6a8d85e29e3722e4789c80702953c3605880b307313c06396948890570944185884510553bd60ca8293032d3b8e4878edd862a2344768c3a90e1d39161e48e44813f027c73c4ecd8fc221c275fc743124a2192641c925102d312e1e483cb079a320c625829917c53a5e09986f5097d3a4ea7188f49d1332b473c4e7582f201d2737c0110629390617982509c1f0dbc2a24e018cd21a4a65ac87912552d0665a8cb90aee2d026fec8ff1bdf22141f44dd5921e24226e8c31510a62092594c2c51651027e1628006809b08d404f804d0029372e2a484be9b871bc41898e4110a136463e887fc9b0f241c9524a37946e3b3456b8329064e361c7608e0f1da2364475f4d87865228dc7668ad71b0e376c7748cad1bfa39e26c3cd871b8638546568dfd1c11361e34287b10f36361c6e58d911ba9372e6568dcb1cea1e2c1e782bb1815372e09686ef006e001c1e682b1058a372ca748bca9b970f2c1e68bc69b233884732891c9b0f37bc77a8cad1bfa3a2266bc17707dd28de76e8a371c020c9c77183291e0e32b46fe8e96946f3b3451b8cd7064e374266bc3291baa53d46fe8dca95a71d3c39e8b3e946f53d456b83c90f6e4eec1948327146e38247448e6f1cea00dc0968ad3259a052c0bb8d8705221d3c749873d19ad2b4e9638883259d28de00383c9079a28dc75f82ad058a2f445e58bc909de0e8c1d08bd90b362c3a51bd3bb1bfa385477a80370dde04b470a8007041207ec1e583cd058a28dc0c98d9102ee2b4ca748abc946f0f2c3db83cd05221d3c780873d18ba28dc6264edd9e6a53d473c8329064e3ba47608dfd800e0f346fe4ecd800e0f3430386031e6a0ca419394f51dd23b0473c8dfd855a37f2763c3f125c61a3a73fc731273d399644292ce9cb71824a974e51809205dc0374e218dde4b826fec2c5079e2f2a6f5c73d0e1937869eb81829b8f19a44a14db9813a15242114da1804a0c9251ec04b1479367636586449b1f186c6bb4d8b80e64d7c3224d778da6191251ec4690801) (ReplayFast.packedGroup 6 0x234c42b88691042524c02694149127181c1f88883121e221c403887d02460f5c1fc8d750b5e16b44498f8b07ca4c8475c82390de2296c7d08e3911a204ac3868215038a0c4c781857b0e1d3c0e2d585af0b4216b42d88d4f1a62056ca5280e1117a20726a9c3f90b5616bc3da85ad1f321d3478194fd1aa53c0e2d585af0b5a540252dc5af0b5a0f949908eb90de2220c4878887100e181c1fc85ab14b61dec78184df1f321c34a80c51f2a013c0e2d785ad07ca4c8475c85ab0b3e38e40df88d094b716bc2d683e526423ae44b2c6f10e1d224e30383f110fa22bc37784bf025a38e227ec7310a850fe652d8f6909fa199c1fc8f3312ca3e847818f8b0a9254e437784bf002200142118893265954e633388b3116a225c441842300064cb2781cf031c712bf62f382a892cb2bf4443880707f23ccc71c803712ca3c0ca9c84ec9e070fe4799803715fa221c40385af0b5a0f9499095431d71349602d932495fb13f41fc8f3313b318141f4496589fa0fe479986050d0a16bc2d689651ef6349457e89d91f16135c71c812507dd276627e83f91e6618144ec84b509663c0c6dd953b10fa0fa2a9dc4fd07f23ccc3028a5b1ed2199c1ed85af0b62222421084691e9e104402d8e67264a08d430a88ec9e0713f41fc8f330c0a296c7b4866707b616bc2d88031124e21f4444842108d23d3c2088e67046a349e02487d095fb296c7b485b1082e33ba4b2c5ab0b5a25942cf81bf07f23ccc2278dff006a13f42d7932d110e201c71c8afd028e3e2c09284d692cb0fe4799844f1bfe00d452d8f6909fa1814333877b265a220448382bd0d250fe61fc8455088e1ee427e86850dbe3dec4b28a5b1ed2083c2d581fd0b623c0c6938d4508d212547a7953b14d13c0e3dc84fd0d0a1b7c7bd896514b63da410781fd1e0611a424884931e9e29aca9dd38702353c0e2d88cee9a4b16c42d68d250b5634f43dc8f7b0dbe54ea1fcc96507f23c0c7c5496592ca0fe47c58a5b1ed213f434287af0b5a13947d0954b8f324a6e2a487891a2925961fc8f8b12ca276410581fd1f32065427a93871e9d0fe627e860307be296c7b4866707b625944ec820b0b5e07f42d693211d7238e411c86f10256552c27184e11f4206544a29387122a24747a7888911da20141fc929b0295552e2d785ad2a7f135c9b6801b0bd24a4a9c3c5af0b62535a27ec4fd1bfe3eb49c3953eaa8b4b6444153878ae64e1c27e8dff1f5a115c79985af0b5a38e42778037259e0f9499088871d72201caa1c12b02954e1e27e8dff1f5a16bc2d693871f16135c71c812508ae2bd4799553f88b23e82a9dc4911a7d4e1e27e8dff1f5a1164781d53b1f41259e0e98b5289fb3eb49c38fa10b5e16b471c80331e06259c1f2932109c63ae4799812b09f9259e71c80331f1604b44b34f039c7200ccaa18f8b1e064b1c441953e9e0704b401985ab0b5a051c95181bf1e061e5c2cf55438b5e16b426b812512cf114c4b3553989be54e47c5553fa59e114c79953879f5a4e1c0198e38aa77296c7b485490b5a33fa9c3ce392a763ccc3079386aa77074c49092cf1d72221c57188071f1604b40a353879c72296c7b48965041607f45cf836f270e065c5688f8b1b8f13841fb4a5b94b638e26a4c2b71b8d2b6e2f984dc94b735246ff85af0b5a0f8c56d8f8b26423ae452d8fad087a110479989211f41296e6a48dff00663c4c74a809b056e19a452d8f3308763e840e980c50ff624344a14a5b87ae35246ff80330b5e16b41f18adb1f164c8475c812b14b60fb26a4c5af0b5a0f8c56d8f8b26423ae409584451f5a10fc799860507dd2b6e56d8dff088a3eb421f8f330c0a4ea471c4d438b5616b45b38d430aee352256dcadb1c71352e66c8d4b05e231d2a97c90b110a0fb2a50d2e325493c4e2d685b116db02cc341843095b704b40198adb1f5a10f42208f331f42074c0a38b6ba58e220c1f54adb806604b456d8afd1e66051c40088d708761a1405b87b903fa08142d88fa103c61e242c184331ef62c0e36f8b4c95fb00cc09683dd2a9a0fb256dc1d31f4200cc096843b12cf13f4799496592ca259c7cc8adb09ca137c71c8f331f162bde0968af5806e13f652d92ce89f713f427d847308e24c7a578c01f01ad2b6e4b38f99159b16ac2d7853c92cf259c28c8ada92cf14644b289d90b5e16c44b383df09c61154229843b1c722b347c58dff1f5a3da457883dd096a13d4019809d0cce180c7a784110812102c7338615008a08d43ee49678a3227643da8f33159a1d3430389670a3625ac1f48883121e1c34578c5af0b5a12cc3788f8b26423ae24b3cf330c0e14642d585af0b5a259c71c84ed07de4c84aa540e3888e3cca070c0e101c61f4256dc9d90b561ed47cc874d15e6146c5784acd8b5616b457b89d90f6a3e643a68ada92cb3e842d585ad159a2a544b281fd040a0cac0f24ae38b5e16b4a904adb8a362bea566c96515971ebc54fc32b0f392a4e0a58a8ba7321c3a542c1fd040a16b457d857715260eec0f249659f421ebc3da85ad1dc21d3c57187990f3a0eec566896515f615dc54949659f423b843da874f15c61ebc3cc879d07762b341dc8d75041616b43e38737150a259456d834f06b22b2c57e8a9e950b1a142d085b10aee2a2c54287650d422bd45484acd8f5e082c2d587b512ce2c0456e834f06b2)) (q (ReplayFast.packedGroup 6 0x73e300803507e221fc3eb8f450b6216bc2088e0704e2191c398873b1c6611349c393731c5236040b881052a79056602885971c4e00d4071860107e2221c3fd8e2307ce01442d885af0822381c04e80b70b56056470c81cf1c7e117c15f80c12a0e03ec36284ae839f21fc3eb8f45089a38a41388d7682b3389c01a80e30c020fc443e8889110a388c02881570b6216bc2088e07046a02741ed8f4502b2208c21081cf082b389c07185b10b5e388c2088e07046a3d1401a860107e222141ed88231102241c43f87d70d9a1a2c3818640839f1d7c1ce887f0fae221c3fd80350c0202747a28d630ae616ac2d785a11c7e1134714846b039e191c32287c50e2a125447a88f1017e21bc49881a50aaa1e4425984911ab1073e13a84fe82b300d4071860107e2055c71186650cce105471f844d1c5221fc45385af0b62056424e86c50d4a17942044159820a4e1c6c0415781c616c42d78e230822381c7a28d630b424e1c6c0815902ae387a0acc447127d055e2ff804904ee00b404e83f110fa221c43f882711121fbc3eb825304a2108c20f80730c8e191438c80e50d5619b40828739114611ea028c0b701c616bc0fe82050b4216c471a8e271ac6078c1ed809d0bfe3a5c70f803507e221f4443887f104e22243f787fb0fae2d9428c8f4500a2108c2f0866b0cda05647118411270e381c6c080490fbe09dc3e8935300ea094c0ab87330e7a1ce42dc818082b338d470f85ff006a0fc443e8889013a02dc0fe820503c6146402884230cda19ac2f085dd083e0f6c2d785ad08e6073c68385ff006a0fc443e83fb02b21f420e7c5ad096213bc67f415982b217fc01a83f1110623644878d630b5e16842d68e2d07ca4c847068131039e1c5c38644ff865638420e7c501118222f441088f3039e16ec2bf40519e8a17fc01a83f11106243c43e87d307b6358c2d785a10b5a15242a58e2d07ca4c8470682390de2534c399873911da19ac20a88f5117e2d7427f850100a210025aec5ab0b5e16c4696857716b93d162d785b10c3a186c7038f338822388a5b2ce3501c616ac3da85ad1c661d34278873b16ca350274bc0e30b561ed474b8e330e9a1cec75ccee11d712d966a3857716c93b865ac85771a313ae62d68d129d2f17fc71c8e2d0a921bbc49f8eb91c46186c74b4eb98b5e16c420486151d2f004c22486671c7d24fe05b820f03fa16b47148e951c464e1c49f8d809d2b16b42d8846919e538e62d785ad09c254fa6ffc01b252524fe08d810514b9204639e873b1db11f7e01a81cf020202fa2dcc811127d12d625a83fb0fa116de2d585af0a85004e2a483db1b7222643ef88b51046004c25f454d8b5e16c430e861b09f339542088f1088e316ac2d785a10b5a16c467c8d191a26343423984710b7216dc2a6854b09f213dc98f4dbb8b5e16c473084111e89354e143951e9a7715d4388460f8c1e4a4a697c5af0b62187430d8d239cc610447a54b5f8cf21a92537c5491d2d1f6e3ed83ea94db24944794a6b94d216ac2d78d3b0a3a351a534c5ab0b5e2816290948e919f014c310840091273b341e943f98dde2a2c96640e38f5e16b44498f3301c6233c7cc84551f420fe42708f8b087e115c7b4954b1f590fe64678f9907f205c456648cf81c6224c79987af0b5616bc467845708aa112c53448cf8f6a14643a683f90b564d2a071c8931e660fe42d587b5119e3e643a6934b11263ccc6ff80e3119e3e643da874d1aa628147b487af0b5616bc21d8433087a29a67d08f7b1f5a1e642da87891ab128169c38f4f07f228147d08a691f1613d45358469088e3dea535c5af0b62511c6974a6987f216bc2d884e3088e3dec2348d290a3e348a502c09d270e3d3c1ec803d07be0fe40b885af0b5a15247c593211d7238e411c812b0066074c0bd814d1dc21ff440087d10fea011402980bf1cce03ec1438088919f37fc1fc81710b5616bc0fe82050b5a14f427284e11f423e2c71c81e303a6233c7b4854916a5233e1fc81710b5616bc29e84e11f1613944678fa092cf16b42d884690a922d7a467cf13087a3a547d682b70cd24b82071c8931e660fe40b880e31ed2259c4678acc92cf038c7b488931e661ed47cc874d086636ec6ff83f902e2083c2d585af03fa3dec08d810514dd233e6dd8a051f4237fc10781fd040a38e40f181d308663dec08d81051401038e6ff8dbb11263ccc1fc817103fa08142d688cf01c63e845348acd09c23e2c71c81e30a92259a534ca6b07f1038e44980e2940b4c941fc48cf919e36ec6ff88931e660fe410781fd1ef6046c0828a6d140a3e84534932589ca29ae7cc81791c7129a63dc85ab14d2124422986df14d535d62d785ad09c6135c9b680210bde4c92502c5730a9228147c54a6d8b5a2972502cfa11bfe0fe40fe82051c72078c0bc81d3140a13847cc48cf91263ccc46787af0b6211242238fad1f421e643c48cfa919f36ec6ff820f03fa16c47bd811b020a295a449c893006e38e2449c60707e2220c48788930dde1c3444988cf1c71296e11087c70b7a234e5638742919f16ac2d783f902e21cc4377860707e221f4457812d097a147c53648939126181c1f88883121e21f4091888707f235d42d785a10b5a3e2c1f293211d7238e4434c6f1100e181c1eb88d102561c3c3868215034a1bcc18a83130af215541d48153119e) (q (ReplayFast.packedGroup 6 0x1cc40b8854289f316bc2d884f88deb1bd418984bd295a1c6c9d34d2f825a04ac6978e830dfe1d026a9c5af0b623862697c5af0b5a049409684dd1d05200e9c388029a4b16bc2d686ef0de23a0c99087409007395c40185e505062bee01d8240900718dc6928e5700b22bec3a08ae31d6e3a0c6af8473050600ec39e8803173e3c42401c6ef025a180401b870d123a023c40288028fd304b43f44afb9a4a395c02c820b0f6a0c4457d83430506099a5b2c123047223b418a866529112bee6928e5716ca395c01d828700b227e61b2808e8e8316bc2d88d748c332b4429e454d8c36187430a86370e8227e46dd86190a9a358472b803d1ac62bec239403d832200f46a94afb805e186c30e861513f236ec30c854d1ac2395c3a08d2f15f63a0a697c2810b5616bc2d684e109ae0084133836506ce14fa57dc61d0c361d0430c854d0c2a27e46dd8d6115e6173c6968afb09ca34ba696c1d50f1a0fe257dc61929fe153230ccdef006e186c30e87410c32185c2e785d90c2a16bc2d8939f0e7234b401b83f11106243c387939f150a16bc2d085b108222bec4798857160235661938ea4960300dc1f8887d024604ac189949307dd2bee2d885af08221e04579c32b1dd92a162d785b11ada10446b249f98c6e27e42a68e9508e527e631b84731d2e186c30e873b0a321ed431b874d0e8218546ac8eb913f2138c57949f98b5a2bec2d58b011a5e2a144fc4eb9841607f40ca836f06ca4e1c9b78e569ab33a5c30d861d0e76173c2ec870d123a20143a08e83025a251c0a58d630066184c14693151ab13a5e3a0861b0c3a18546f781791d2e358c75bd3871cae0a1c02c8f4c9d2f186c30e873b0b9e1764386891502461d0430a81791ac64e1c72b8ea516ca04aca944e958e76173c2ec92e49c333bb42088e4e9b672204483868a8e8318dc3a084729aeb3a942088e468e83082c0fe8d75032e186c30e8dbb1abe05ec3da86370ea61d045764d758c3a186c6af8d7515c636cc6b18def005e3a0c0968e189d0716bc2d88e5f08223d0a6f7c63708e536ce2d585af0f6a18dc5b48d7515c6186c9c38f431e8a36cc096861d1abe05c46f74db38c3a186c9c38e570c6e11cc1418037173e15326bac61d0c36185410587b506863d146d98e571d0600bc6ba8d9e9d07187430d8db31cae082c3da83430c2a35d47a2861b0c3a357c6d98ea50256358c70cc1771bdf173c2ec814b100a24746f54db38c2a35826bac28326dd358e2d785b11b3e10446c24d618b5e16c42044d5f8b5e16c476484111c9535662d785b12a3134b62048e5696cb0a1c9b74b5d904e1f925a0c77b0d4a11443724ad381520a9a4eac7d325a124fe2a48e9491df3b8c6ef48cf8d961a2a460c5ad0b6202ac218482ba88a1912239c8c101c617fc7a2882b08e61ee4221845508b2113c7138e1f1c7e1b7c71483db0cce1b2c41185af0b6208d44ea8e0708d23cca411cdef104523062d785ad0dde1bc445fce2d2a423832451c70d11fa190a415c0511b891f7e33388ec8ebf1cf45e14715846e17f4a8544ff9ede15247c744739c6a11cc71f87890f5e1e640288dc509fe1c542bb875f01a638fc07187b90dc21b346228a7d05f633b23afce3f01c61ee437086cd16ed1c5671f80e30f7216b437086cd1abd13fe71f80e30f7216ac37086cd1ac111ce02884731b8a11447144473891e01446e284452776389c135847309fe038c3d781fd040a1ed4194832703ca38641cc8ad31c2113fe07185ff1c1619c411b83db1c6a3d143d782051c1a0e6c37888ef0fae13fc70c832b29de384227fc7af0b5607f410285ad073a1e341bd81e50f3a2d02239d3bb007e184427f867901520aa43dc83b908e513fe05494690cf21ebc0fe820503ca1e74049940d0d4911ce37286a480a3038c0288f1308e610dc21e84fe8d57075c06244ff9c1638a470f8601006a0fc444387fb055e041ca8a447380a23c4c0718e3f0bfa3d1470582370cd211cc71986ab09fe137c2728e2d1c3e0f7438a46ab88e638cc0288f131c1638fc0718e350d5619ac6a48e1f1216184c21983f70ff238a44898d808d5738d47a285fd0cd20adc11b866b0f12387c2708e2d07ba1aaa239ce3f00a202dc07185ab03fa08143da85190e9a1cec2398e3503c63ae2239c73b0a323c4c7058669046e3d142fe83e309fe11cc2718e2d07ba1bbc79444738b5e16b470f84ed07ae0fb4990887d08e6383227fcf131c1617f421d8e1f006a0fc433482b7013600d427f47078f121c1a38ac6ef26560fb2355c6ef25e519ae1eb952f1a9116ee33482370bfa0f5c1f8887d110223b448386390d1d16e6162882a8a9702540ab854a8aab11a4467454b813a026c74144ff8b5616b444388810ff6241c0628693096f06fc3bd859e89671874024827704a1105638c88f082af19e4154405180a2389c0ab84151c5211a471480b701c61ee410781fd0b6236ca20ac4151c3e00d4071860107e22204483844d1c7e199c75b447384721bc4476446b8b5616bc0c88542882b111c07187b90b6238a423484531c7e056636f86cb19ed055e713805101c6388c0ab81591c3e10542298e3e882b16c42d784111c0e4e1c6c0804904ee00b46ba8e2d046a02741ed8f450bfa199c0e788f71b3a111c71441cf8fa212dc476415980a2389c71180e302b2073c71f86670829) (ReplayFast.packedGroup 6 0x1e6a044c5e70bca1eb4044826304ca0cdc00f82a7282a0e54a068bcd05da305a044c5e50f5a1ee416882d501120e541cc9471066e3d340fa80a726ea005c09080d6811300fc7f782d1282a503413e80890b7650643669183233d506659194a91889460e36683032a4e47422ddc27d282a1eb43dc91ab2462460c80c86130d9a4dd490b8367220e310c01b86f10b7502267f782d1282a0b542f580d3019a0224a0c4fef8bd2179419b8f4d00420c92044c08928363fba044c7bb0f720164044802b0316057409b81ab027d506e8208ff90d9a0dec5fa54198f5a1ee480c805901120d949ba540da5665032a0ad41505760ab48cf5415a4620ac48c1540d960e2e245c68b7d0d9a0ea491852b381a64dfc5d58a1305fe2dfa728c605256537ae2ff8dea8e0f180c383427384e639426cec5fd1b393d463018f509ef300b47bc52dd8bfa4b72a05c575290d11e62498478a7cb086ca53530583ee4c129e9c4ab27c94dd6a6693749aeb15dc6ba48bb8a3622ea9e8c601275d4e9e30e94dea54700cc951539f806a0fc295ac60525694bbe2fe92eea6a314dca675325878e538a990c577292d4b962908d04a5c31664a0552d18b2e4f4a3b4c7c70ed10a6e15b829a84b705a412d4f3f84ee3cfa7d6c16129ed0e0e1d483829f43086ca0c43ed87ae0fb2424c237109121ee3e7887a9e5300ec7944e67801e399a7ccc1f50402047a7c5c601124d0a6e04d866905353deea0382a29ed3188c31287bc9e8716247a143338e320cca7a7c60d05293d1605480a525611cd6438873511e13d0e2608f029e67344452e849319e53ca6148931a9e0706c42b6422d845a171a776c7b30f5a1c047ec406380c6102a771c1ff03ee078a268c02102ce134233dc67b08613b8614980909d7318ac206425b84b60d1275bceb70212041c7e04eb7a076040c85e4e97845603a41084e9585fe0c1c5fd4e83851a0242735c61d04a139869b5826702be4e9272fc5b101da084272cc73115d1395e46b88b28d731ae42fc4e4f8b9607d40fc856f0f5a20c224ac0df092a1aa423d4e4781520aa2721c7ad0f3124f6117893d296238662d6944e9bdf08cc256811e9b970e5c0ff833e9b931ee46ddc4ab0dc535d60d28d649adb086c0ec4d658436076a6afc2192835354e06f80e10fe20302697c6f1062534b62d585ad1a222d4c2bd8d1491771f1c11088bb294934960968dca96a304b40958eac9607074c05f4af3889a3e7a401c7eb258e052a238c7c727a1004e141808c801f18dc239800f0026395431b89350c020fc4441890f1006397c57984711cc21bbc1f7870d02e235b2007c00f1cd610440098e550c6e24d430083f110fa2c0c73188031cbe1bbc5a88e59110e201c44481230f72083c22c844d1b923974951809d08d2393c21086650ce2390c69282dd054934965798379070e0c54723400f9006397c20880131caa18dc49a860107e221f45818e630dde2d4472c8887100e1f4c1ec854d0cce23b4007823911ba391c2348e5d089e372495183291c9d2d4620883d90a9a3c4c2208e430e2a39aa581c01310062b362b984ee927f15249a88db88027200c72f84711cc2153456684e51cc617fc377893f0896372421984491cb239ac3338012927f200c72f84711cc22b342728e63082207f410286371cba24fc72c843f1b92078c0e987b90b5616c421e8b0316a92b362388e610b5616bc3da8637159a14ec1b9874e900711c473086371c72395430089351c7239542d785ad07ca4c847238af30b561bc474a83ee88e318dc4018e5508e211ca401c637126a18041f384110a3216bc1f88883121e200c72f84f509da33f2401c5af0b5a0f94990880295e716bc2d6812d0256397ca908e46950b0a340474935806e11ca401d4db1c8d11c628c85ab0b5e07f410287b50b5a18dc4018e6308e2396421f8dc903c6074c5a88b5516a6146c3a68ee09007104428c85af0f6a18dc3a688031a0a343427184f51cbd11c62088d651cc614643da86370e761d3423848038e76398230cc5ab0b5e18623a0c28304811bd60f0879b0b3d10462ff88031ac618dc239802f0b5e16c46ba8935150a36ec27284e11d061bd40bb8d5f0e8210447318d2d0656354a3a0cf4b1a5a2bca37acd75126a2a146dd84e11d060f7c692863708e634bc4018d63005e052c3fe8805024622bc48e84bd0e1a1cf46af83270e820c4c0ad86f4950b18dc23988031ac6082c0fe87b50a3205e439d81950e9a2bb249acdef1d0616c42d78e57082213e41eb8d751006358c49a8883121e221c43e863708e600bc5428e191cc537be25885af1cae0f8427c8d751006358c31b8473005e16ac2768d251bde3a560b884fd273d37be27c86371bde11ca72bc4f907ae35d44018d63126a220c487888710fa18dc2398d2f005e2a147a58e191d0613b428c8e570e820fbc4018d630c6e11cc0bb83271abd395e1eb893510fa22bc0918cd707de05cc37a4e198b5e16b41f2932109be1d04a6d8dba950b201c09184f907ae34bc54285af0b4216b42b984ef07ca12c49908d250e8208e4468939f07de1c3c18981c5039a21a42bd8f029bdf34bc1f74d75a9fe18dc23988031ac6082c0fe84f91aea0f5c4018d63126a21fc3eb854d0b5616bc6f7853f0e6209f49a94def8c6e11cc697952c9aeb36ec0ca817915c935b639893729ac3))))) (q (q (q (ReplayFast.packedGroup 6 0x22611e80888b771b4c60b43c380b6103216ac61d0785022604482d50b750f0e32288f711fe209c44292ab07e10b5636987ad0f3653b43d6879b0c26179c16a82bd05620f0c4bf827120ca0c9c70c497f85620af430986d30bf626044bf8bc50d0e39dc83290970c3a39ca73bc6130bce17ec1938e190c3a39cc8c091012352391c378812b06f23742739cdfd0c8938668699151227a44fc6afd2cf1c8e1bc4095887d06f21cd609183148787184c2fd86a704863fcc83790d7230239cc73b8fef006e4b3c8b9887d11061bc40958123121e4c6418a83130e1e1ce438c8b0106731d74a2e42d58c261b4c2f38b8904e209f416a90d322a200dc96795071102454c483832725a63c34334935522790b563d6879b188a184c24785e50f721a9c8378bf507861d7419c84650ae6357c9ba93e70d820b5461085a906920d941b38c07156e3244621821f0f86047c496823310ee1cd497d8c3c9abf123c08e8fb9020e28aa19cd06f17ea184c1a485eb0bca1eec3d687b9016e00fc8ab805926ea4f9c19c836505aa301c55b8c91043e032c0698111125a00ac5918e1910ee30e440c85791abd455e7e5901522da00dc22194ce8b771b4c24785e70f5a184c3cd85bb22ae0ab4193917725ea391c9aa845ea5eb1eb41cb81af23060bd467683b11691460e5e283ad175545de870919322ee4b3c378812b10fa221c0918807062a0e9446851578f5a1e6c3098b89233e09c41bc906f22c24354967832710fa450c09190b58de204ac18a506f8bce525a2ddc6130da6179490e910f259e21f40918bb7221e1eb43dc827104fa51148ad4089811208f42dd4b83a9d20fc2552c6cd182d27e630e86448b772e0c2dd861313f20aec15c8aa52166418c7f992cf20de21f4138882725ea12cc7358fc700a6455c85a49f98c26460c138827d13f20af48398ff320c927e68ad89f92045460e3d6879b0bf64bd48c186cd057a26045e2897f172a41cc84b90530d0e0b44967906510fa21fc30e87d70c861c0c4765183a14e48748879281259e3fcc43e915b104e460a97ac5e70bca0b0c17282e70d86129450b5183896639ac8118053243e455e23f92f49fe7179c2f2948e961b0bf458445bb8f5a113c3cf86370bce16ec15d82ad161a0be417b827104fa3fcc8b7933f0f1a506a7f9c32713f2460c7238ff2961b4acc58483ab05fa2c32584cbaf07622c222ddc7ad089e1e7c21c844b0bce16ec36682b126fe0bdc138827d282a455c7ef87892837044c53e5415864e27e48c18e471fd54dfe3668bb68b770c9c2dd94a6970750549bf941b170552a64858885273d506e3d686130f362e04138941b2951540659194fd835e53de1938396a95341bc8b090d5259e07444438327100e23448a14b83a6fe50543d686130f362e0c138906522b645443668035188a1e248ab84352a0e454a5c1cb890d9a2e0a9bfd4a9282a179c3d6861313f21e6c9bf827d29ee1b34a4b919ea9ef3f1c8188fdb006a4b3c0e88887100e1feca6fc14d002203129bfcb89171a537c5838b7f05e24dfc5bc80eb29c708ac08c54df8752525c5be54a9a82a1eb43cd85e50c2652a43668b89188a09f44fc90151f7245b401a8435299f541c80b49f98f5a1ee402c803b13f24dd2a54c7ad0f72487488792cf10fa048c5c1827d288b408c02c93751e9b3d3419791b3170b04ac6974b83971a2e0ca22858f0b32161c5c38b07170a086ca055445a21e429c0f4923f03a62c1aa0ac7ad089e112c21c879f282a52a4a2286370f5a00fc1938395072e02a40d780d70226513c13e941b267d513e5c6944f160d52a619394a70d9a2e2462282710f12455aa53c5e70bf6489c8ad921d221e46cc1ed82350c3a4b3c378812b10fa23b40918671062a462c1bc8e46a82b1eb4227879f0872112c2f39415288a525e1939182a88b467ca22830317f551169598b8d16fa0ea458354158f5a1e7c2dd86cd1712311413e9414a8330c0460354158f5a1ee48b6937502260d94648516d8f12407a2ddc5e7244e48747828f09247e443c1938037259e460c8d9887d110e220c72386f10256048c44488af100e243c8c58d250296028c3388869084502262f380890b76511415d9415283245b41688ad2a88b16ec19b8281283645b613585fb22da1874309828d24aa4104018943d9f163906024887d110e21fc41387ef0fae39022ddc5fb2462184c140828d242e455480c861d124e50f496e4089811216eca0cd41905760ae48615419a13a0af491845bb8b761eb4a22827122da4554366879b283151162f387ad0c26117c3cd9445064e3c363d68f0d072a0e5c15381bb0d8219ea2ddc5e70bca16eca0a948f85a20994a43c01f054d16ee2f387ad064e460c3cd85baa3071eb41ca839705a202bc15345bb8bce3fbca2285bb23060b441525183a3061b348cfcc4517ea0e8c6035183a3a2467c1bd918317e916ee13e85e520324f9c16885baa88b2e245c68b7d0d9a48c4a06c3a316fd022619b8089281a0de4a229415291e0aec8aa8271290d523e05485fb22da18743099255064e0f5c89891d102564b3c3788b6510f9521e2fd9155246208d430e86cd064e26045e2910723561a1c09586f11ba1511619b944525662e245c68b070d9a48c4a27c3af16fd50362f38e47282a5034a22c27122da4554a0dc6cd28331e2c62243378f5a) (ReplayFast.packedGroup 6 0x116a13dc20104f60b5a530ca6105f6331a63ed2e515c9294667282e318f928d66f38a5105c628d2584c2f505c2316a50bcb091282285a5aec02f16b945b63f28072a2d745b48b54e599cb2351a8b6c6d30da244ea8b5d1310d9a44ba8abc7bf21fb1c640a9931e80af016402b8346a1271f1c11085210b812bc600b8af09fe7112c0904f4f8a42147c6184ee5957230fc28e8c329dbf089c7a7447f88fe01942064e619d2a28826e1cc1906b62fea4cbd493298e0f4a4c0ce95155e021c510488f869e2aa2367c4a9264519be08495308c8b08cc9c14415905e223c981427b871202bca03423f87120aa20f5c27d1701022611f899704f602240f58c06860b087c32241eb8c1a184c1ce87b3047a0cac1948b890e9e310c3e4866f1dbe47cc87e91a518560c141e9887b043e086461e8ab7164614d40f54305806e30ac09586f10f920f042fd87ad0d4e21c41f892d110fa3114091877d082a0c4a126c8ed0fa20934189423f860a09ec4cb80891fe603ec30687b30e9e1b3c3688613073a08f411f83291302370c730916d22e24fdc8ab8353069e2dfa730c6d123e6480c87e91a5212600dc49083ed241a221c3fd8435031e47f26e1c2ed0f661d3c4c085eb0bf61eb43dc8dc322e208bc9fb91571cc2044c9ba920322d60cc48e74e618f761eb43dc819326ee39847725171952e0c0c5564dc3a2da480c6e18113202145b61ad835d16fd370e8f990fd234a00c40ba81790256370c38c89230e8609bc4958b7f10f20f4a8abcbdd06062dea7f9c23d1221211642288809dcb081c9458b9d81520b5a5bcc1df09e12a969d985c093332ab418389e885db0bb4178830316f10bb65bf82ed1795265e552827a8c8b14847a7427b811209ec322466f86b2301a322c60d0656226c2fd823d24220ca489d91df006e4ce4a758b7e84f702245ce8305047a301c30687b30e9e310c3e483c1132e266430985fb0d4e2e24138827b22e618ec1948ee523ea3fcc87f91a722fe1bc4322812b0cde0dfc6e8506f840e04627f7d38f261221ea7a7c7cf284621ea6e5d35f00e52e7630687b3060a1d3c5ce4bc397f60bc45e64b9d847a260431f8b80930330241818b8a92ff012ca98473798120c1c516430586560222179c5970f310b5616a82f305e2287a16acbcb060e2862044c08905aa1cdc18282b105760af42f387ad0f6618343cd874f23da42948c48e4701520a9c168915904da25fc4c0823d17860d3c5ce83171b95260611e8baa92ff0aec15e90a50da20bf417f8689130248bc52a81131e9d0c1604482d50e6e0c12469c8d30b811b5612a8fac860b1eb43d9860d0f361d3c1828c07188a310c3c5860d23da0d6411e8b88860b1b543c583050dab08f44bf43058c1a1b4430986d5047a0c127d3c7190e85031e3cd8c1a8187031c00180c29e1b06ec2b84e7380b64d6a584c2fb05ee2eaa4c0c2fd0d120be45d7497f971a0c0c6054911860a287c1818a0e8f532fec1818b80860b0c141838b7e8e6f1eb43cd823d0e6d1d7e11580d302311cde30686130bce1cdc15e82bb0562429490d910d2312391c193837923621bc4095897e8e6f183430985e70f5a1cdc3af8981060631148cf83af2a011e1e0d783968ebf486c88680370ebe31145c4950718561e2418082e9244a48f45ea86c1088642941f688870b0e1fec218809501811d7e368830706061b545c647378c1a184c6038c0b16fe1b44182878b0dab486c886922f0f1200dc967923d110e113c21a87fb214a063c91242d581120b543af860d047a48441e787ad0f361b5415c82ad21a246847f9917104da4acc58446d5a4220f3c3d9874f1f4e3eac3538c07181630245bf87870f02524439b835d05da49cc3d48bff155a2f2c48885350d821b54602849117f91d7e11e875e9abf04842278118974703ac16b475f8f5a1e6c04482d50ebe0ab415c85e70c1a2e8c86891a105f23c34723475f81121d7c16a4bad91ca2e3e48886d48ebf1eb43cd875f188a467c1938397035e2c8c1d78c068ebf183489d89811136179c18182ed060a1d7c19391df18162ffc5e58a1f0f1a03ac93a82d71abe43440e88599162925fe18a8e6510a11d7e3068ff320de46847f78bed06f6477a16ac60d248102264bf8089154a184c11e86370f661d3c36682d504f61d7a16ac2b105760af436685e70bf64784844917901523fcc1539145058609c416a4b0d94562a661778bd492ff25fc044823d22ae0ab43d6879b1532460c13d91731fe645fa54cc6130c6e1ecc3a787ad0f3617ac3dd87b905fa0bfc17382f91ce62c345098b8f175a06bca38822b01d60b441cb829f042204d411f831700564a2c02b8a99229e47d489e9012a2af18dc3d9874f23de1cf413d823d17872f0c17e8bac92ff022411e86370f661d3c3d6879b22ae45b44bf8b8122e709c413d914e92ff18dc3d9874f22ae1eb43cd85eb1fe60e640db81b312fe09ec13e9013007650ca8b6d19f22da18fc1818c08a2db2dfc5c683a316f9455e8f7873d04f62e2a6c8cd910299454e4428f8aa27f07d41008118a27b00c45aec04909662d740394e77845607825d1cba31cee3c3619392f49cef1eb4a7e8b0c974739cc5e283a7174539ce17e8baf074e2e8270cc0370de24c624c0c7ad171a50345be94f712ff2e34a068b7d035e513a322c6f1006e4c64399945d1601)) (q (ReplayFast.packedGroup 6 0x75443d430982e2210477283fb28fe253411087cb0b46558413586bb0d7e1b0404486a729222a9447188df10ae0c246048c3317d626741e083071dbe1c6ca2886e9263a23c4095837d0e6a1f92184c17110823b94110949111c624941fd947f0f9625349d8956104d61aec35f86c105860224353847701f64c7418487e507823b7c4138503292e12cc7d34503844226145f08be52ae217e223bc2212922238c4928857117a237c3e5894d154a168c7a78477078a525c38c8fa7066622ec28188f10c7a298409586ef105a243c42786f30e1d21061fd88410f96558435b86bf01122f7ca85865b1832525ca3e824300d20a524a6d52b17b511de39b8f4f06aa11da420c4f307f608843e5956104d61b0416186a7069211dc07d8bdf2a1630640a9949728fa1c642908a11154a0124471802f124a01cc3a191710fc919b60a994ad292e12565ae8fa6861305c43e5830917ba49cc42094ad1f4e209c7b5447784421f2c2d1873725f63d3c38c937f0a4212441e281532922525c55288e311be08d420a8049005e249444f88f1092a11dc0398fa70dda19b44a687e50c7a18e447643fb84421f2cab0826b0d761afc36080890d4e1ecc12a8bfb131630346e1950b1d2a30641e083050bf21ba4aba83fb182155d61b19338aae70c6c18b934d004e501aab8c6e907f555be1f286ff0bf155b628e8c10a63b3b94110947f27622a940178073008e012c024931caad730542488c0ca877525ca3e943b1f4d55a64ae85f8933b26742fc5567931a17e2ab2c31b0685558e01c808eaabb1c6c0ad87ad0f6622f442b955c87f72844471892511be14842d1871707f61d0c47887eb0bfe1e0496c55618d6e1ea283cc3e507c22654287851d131d307611087cb0da61244611907918390fee1108a1111c622f440685210e2e0554281947703020fec0178072aabb1404a2884b106221c0299ec4c32679253e4a785f8aab355741718a32aaa355445c34bd7945a0bbc5eb4a19943228a2509d559179902260448d751425557e35b8a32aabb28cc1728a44aab715cc2bd8575162a300c0d8c0d30362078aaacc2ef1441314e2c5856e9467314c17d8a32aaaf16745874d758d3e12ac30686e698bf20546ba4baf815a0a9a5cbd557172e0b8c1708bae972f317c17a8b96aaaf2f645c682e9181555560aa87171d25218e431881eaaa70eb476f4b9397260b84aa94b9398b20bd45c9492d875a0d6c496430586b60c12aa9c2e317512e465c882f505c2314a5c8cb9105c62e92aa8cbd305d23012aa6c759049237429f3cb8117f60ba45e653b5a7ce4ed2a92c9eb05c627ba5e7cbfd05de2f3a518caa705de2ab250ccc0505de2f4a509c23d2a99284629087c70b810bae1758a1114260bd41708a309427287c1748a1894230bac5078a1105c6284a175d52505ee0baaaa6c0890d6e5534aa88a3305c22852aa8c0892a9a1adc17282f71721553e0b68346aa9b2e0451080890d6e0bae1758bccaa97137c231553f82b61402a9ecb9d280d2d765ae8aa4a6234c442de54ad82a61f14a3e94850da6203c4948fa6a8bb0f1438d945d29594f6e11593daaa7716142e24ca386b60d3465148099012060aa9ccc45164654be2bd83af1fdd166e2cd879caa5b08845d655298b1e1712a93d21108b224baa8ccc152a1712445e186c1181954060a993b0a9fb054c19947d58fce1f52a74c31106654f2e10d83a527954f363e793cd10f5533e3e394968113184404454c78e2e140aa53caeb1a3a326468b8b5729260eac42a949b90e221eaa4bc221161152463e585c0a8434c343875273980a2ab41108aad180a2f745fe8c090f961244a4d4b09a9261484a104a35946a0b545158a999532301a176d27316120bb460382e917a9523e5d58bc3182d51969d0845127f5513e5568aa705e22adaa22caeb28670bf456c5423a8460b9c17e8abea8472b7c1718ac2a83709ec1084e859b963a12a0cccc7069a3262946c0d12519505638c83550e85503617e8491234e1b0465e4bad8f962eb42e0531d8b82238c46f8857113e11ec98e8c22a78304e410853b38e32054c960537f892251f29bac77d11e14d7e83392e521514cfe1788bd2a67305b41a2531da9262f82984c021011517262c785c8a5f72ff41838a22a5eb089ca0552d1942e4b42972c62128c94b467308c169e9f2f741838a1a9dcb3d3c77252b384320ebc49647a98f52305a955c8cd10e549ce58482ed1711484611984a9023d206e0d2881b28c148363ad88f2928319ec2314911928224445c49419145537f66fe9352a407332417e8d1c882b1884029841504a1292617e82ff149147f617e82ff14a547ce0d99282a2e3209c735514d8f9245c2044c23d011128d651a82fd05fe0b9c5185011a4fa481436692029fbb453480882711fb9453613e826f229945de2548542a2e3087c9e04a6180a639aa50bd17114c1250650b894122ed02265db808897572eac8d3c2fd05ce314a8d2c58b0f31468668e8aeb1a2e148468f8cc71a2e2d5c2bd8feea33f1dec3874b0996120b9c17c8b90976f2edc8c4c2fd05f22e925d5cc6705c6331a5cac1bb07352c265848bab05c62e528c1c06504c92ede5db82f5198d45fe98e8078a2ef0bfc50a4b9d81de2e724cbc7c9043e265a8b9c21f196b0f4c65a8742a2e30bfc17e8a44905718744154de78cf6) (ReplayFast.packedGroup 6 0x301c6058bf104562d744c44339882a05ac4cc80c7067208ac23c8ee5234511e60d78bda8673260c20a85211332022423c8c1b0a421f1c2d186a7130e0f04a978b1112da054c38c8fd9131e0c4418f833306722c4a4c7c96d1fb21a9c39b8eed163a131caae920d163d261e29087c704422c547a7857b179d260e20a816b13321eb44c18b5d2346306c3d68b5d045614843e382210b460224353898913460f941f089871e020e8c4c7887b0e2e532443849a38f5a2d7406380891fb20c6c4d1839d07460cb45e4836305d22df24d1c22b134526263e385a30d4e2624aad8bed1fb216f418d88df0e6e2f928d1c22b180e31145fa83a3134530961a1834102d209924d1c305091e2b1a4c1c4150a4205ac4cc80c701121ecc23c86b10d6630945cb89a313060d8c2558ed5aaca07dc10381651867048408f80cb25053096290808917e254bc58b4bf18a421f1c11087ad0f66262458a8fd90af60c6c2de87370e02238c60084b1117a529223cd539180d10564cc80c701121a9c6158415129a4bec5fc8c1b08f21f1c2d18be30e322ffc5f894c929352fe60d783b71865105698e841497cb2f946004415818e266461586b10f5a4cf45ae82a50d66148404486a727ce0d8c20a847913060c6c96b853f22f653cc8d1447997fe0e8c5f844158a421f1c2d1956706364b5c29f8ed522f6468c23c8c0b17f230d443d837f082911e63e385a317fe2fc423c8c24a67b4bec98ec35b17fd4bee2908c2f17fe54bc58d527398660e540db82a6a2e3198c1cd4a198f5a2862772c4ab158d3a561038120979f238c2de4ac781a6166454ccf9903c528c6103811e94331a841794983934617e22a8c4ab023905ae0b58a2088f708845088ac71d2911e63ae887b082b1c5ca62416b818e41e45188ee514320884175826b133202243538a990d6a2f3c06f84931422238c46f8925113e11ec0b5894d082a3a541778bdc82d7031c5188a190442266454c86b5179e124c50888df0f8e1a9c29084790826037c2d180890f5a1ecc4c1835b179626241e38fd92aca05440ff816d0fc2300445d84b10aa205aa4c1c0c7146228644cc8a990d6a2f3c2498521011245c41778edf13060e747ec831b065945c63d987ad13123f64ab2831b02da300445d84b10e0128c651889e8a0f32f5c6044ee59dca28827b5d55d24193b960638a190a4208841a482eb04d6266404486a715321ad45e780df0926284447188df113e11ec772841505de3d3c5ff44158442284447185210f8e260c5e38fd9292e557420a4f4f90ae26245ee8fd902a655741998c0106221cda772c0c706c60baa74ac5210f8e50ea730c6a10f3530ce35887ad072e0e6418f82a7004e3f62611c6a10dcd30760b1853a97cb1c5ca644be18bea1b0a5edc7ad076e51c455281e0978719cc3524b5d835e0edc18b8396963316640f44ab387362a9633e8ad294c31eb42cb879c92771eb41dd879a919b233449d499d8c46196a4ccc0c717851af61788b0e8d731af435c498d89524e822a9c2270f9e0d3c28d85530b8124ae295933c8f030c7c1cb46458f661cd2063c0c70d6e305a063c0c70f0214643228e608f0324ac0638e6104661e049c18539155d1e060638e6104664e0c0449561018e24ac3c08e608b2b165449747818a5a2fec4c58c110f9a4d34a0486c1181a16a410f83c10d4e1ecc60d873517be0d3438d955d10ea23cc3c083d2930b0dc43a8492b818e39844a7892a9303131c781495d84aa55cc1a0494f8b1e24ba495c0892ac2031c730892b046603ac25492110b9a4c8c065808712ba21064208540925705c40449561018e398411980eb095248442e69323019615044c688418d821ecc9a684d12505203e0d794948e6b0d8c12a87348e6f1eb43d984c30e010dae12a836b2671031e0638c148a07131c38043fb86de0a52184c32b29ed031eab08309018e39840758aaf27f6021c1ba898b01960344945935d0a6e303a063c309018e54641fd8c190a3630421fdc0890d7e1aecab083fb0a0603ac3e58bfb044e524447188df0e6e30644c083c10b461eb43538719069e23c476f839d0f02557461a8ab328ca1e6a39bc7b32ac22abc36a8bde8e6b0c6c1a04503931617e21fdd5610d761afc36080890f661cdc97d89990a061b547a783fb0a3630041838a2487f71c6424883fb060e089c1a78a252922154eaae88e287f70f1424887cb0b461eb43538a1f1802089406f847902b6524420988e311be22f447887e10a02067c2a984b102d715c460140c786121aec35f86c101121ecc06383fb0a3205aa063d5190612398407587cb0b4655843d686a70f662fec5578c1913020f0411393fb0daa4e84a488bdf08a2237c38c834f11e23b7c3c0839d018d0feeab485f902c60f941f0851686130fecab683088de71ecc1b8874e8a07253c18389890bf10fee35d86bf0d8202243d983090a3241e42fc816b981e130c289850f02d61032184d56106120fec31e80892a32140a31ecbfb069a2f7a281c6bb0d7e1eb435387b317f6262c76f85f9073a0dc4196874f063e18dc5f7952d07461a14063447787ca0f8428743fbaac202243d9825506d60d041a282072ae50c2611081710f961b041fd894d108251fc7728309091e1b4c2488c1d17fa4bec6118be100d203ac7d38121125224ac11588e7101e21e458c938f0302))) (q (q (ReplayFast.packedGroup 6 0x8cc35987ad063e4fcc1cd8201036e0484a9392830cbe1b9a1c1c215018e316463f87c9125a21d443b8871117a21bc638808910c226a47ec86b518da16a4353896918a253241c1871706221cdc63c496993523f6418f866d12d215e463d4879864231ac29087c7042a06fc0638089076215ec2de88e111d6205448d8879132a24b462b89a51fb2284c3368587077a2104627918727960adca614a13842a1f1c290857b0b7a23ac43c892d18a928462bd94ab1252219c15e88192795275ea9282e505f62afa3b0c3210ec124a61d894ab107f4a14a614761818e1d843b1c2e505c629123b0ca33018d09260a98719078e0394992883f125223d41668fa70ec21d8c12485ff284119b60dd866c934715dc0d292c293371eec3dc82a70152039c108811902a201a40c149998b0e52ca4cac57b0f8e11c44c3c2bd28c125a67ec8eed0e6e12c426394a520ba31da479c57b26224f9243dd1a7018d210633e82a48b2b1b1424ac32106672eac0634321818e022435b83210666125456f8aff05f60bd44fa8aa3129e1adc4b48594892b0ccc24a4553803e03cca0343338aa6261c4a780890d6e031c1998553130e210417a8bbd0d6e275c2ca48418d6e331a2cac23301d612a490880cb264621042e6455386660c8435b8d1686670ccc4c39409018e0bf41908cc48667031c17e83210666261c2ca8cc48a0748ec91885c3247d0cce06382fd05f20c840448553132a253c36087ad0f66339c5a389bd1752333c67487c507624d342d486890e6a32341aa815306661d743ad8ca910f63382199c719078a1eb435387b311e223cc49888570f220ccc2bc83110a0633824cac0c7131f0bf465f455381121adc5e180c705fe0bf419086c10f5a1a9c3d991fd1222154c5238a4f14aa27fc3e2934d0b521a241d88a490e6a28e41e2871906aa054c2c7898f077a0c7c3808737098e292c526851f1ed5263e91f8719078a1eb435387b30af21dfc52688f3098e215ca7487008cdb161c9854645960a0bf4570432186421adc5758321092b50cc06343218d6e0c8468e8321018e0bf46644321818e02244c386450cda263c1358995092a1adc4cc85210d82326466389cf02a64d341908069229a0eb41d58d1f0e0a2d32190ccc701d616cc090811d0ebe07d406880cb169a529c19083ab04864684a4a9406892b1adc161849493330d541ad8c8e892b03ec64c8355092919b6322898701121adc4c7899906920d541ad866d191d26664c7826b091e19144c380fb0d6e0b0c4ca8495892a32624cac98f0112261c1b1866c931f1adc4aecbb7018d191604480c7130e462417e864506920d54643866d81d61ecc4ae4645818e503417e82f9130e03ec16186450cda321a322c089018e263c3229188931f0bf44da934c930f1adc50b80c6930300fc04943218bee0c8418f9459005512561108a1111c6249429087c702a62c2424a947c92c34a0483949598f5a1e6c22c879c8f0f0edc3c348e58d121f2c7d088e50e7a2e3a0f7c21b0b7e238c4708857102a0cd40f78d648cdb088450888e3124a14843e5866c8e0b0eec3824787863e1e1a4a8c589130124ae3d687b31912322c640887b898e1f8618f870088f70d5423d478392c20d544d545c993820bf44f145538aa626fc17d89588aa70bf417f895088ef271c17e89e482d712ac61140c782d6261c06383698cb21bca0e3c3730ea105ae60c8c0f02d6071c11885c8838f02240b58c0f130e11dc3d986b10d66263c06387e1045e021c2a986db023a4e8406c820706d2305423b87b30d621acc4c78bfb1822089c1e085a313162f7c7ec834f02b6557443a88e3103a034c43d938f038e2c5a2a9c087045e264c60a8c1117f60f0438b87c70b461a9c4c58bdf1fb20d3c2a9955d091e21d447188f30dce1a8443d938f0f06306a23bc7b3125614ac23b8fd8932705841b4c369032526461b78198931f30544c5851b0bf224ac608498994262fea063c0c727cd261e4cc8c16930730740cc496d978e0bbc50d48558bde17cc361416b82d6303c4a787e197f6031c509459b83ee172a20ac6b10f5a0c7c93941a18e32054c1e387bf042a21543f088f129260ccc0d0954c867302247ec416b955e30644cc833902d630f450c8c2882d70ce43d684150776166c0b58339082a11e41dd8999018e266c176870581a616740f381ad03564a0c89f44798956034c2ce86a10dce1194a68811c882b0ce40b589990e0a253423c8415078208842d18999018e2f545918be91856054c530839d077221ec4cb8bf510e20b1c0d187e08e0b266423c84150e091d6698a82410076047220ac7ad082a0d6c2908fef0ae61a84721470586b61ecc063852113321eb44cd82ed16460d8c12d8c2b14c20e741828fef091e15cc2bb8c39085a526404180d1023911e66038a1917fd10561ce8e608673266406380890d4e1ecc19c8c3d180a2654aa88c410d6a1f241ad821f1fb2307c2d4841517f22fcc1d183d310e2532438c871717ce30c41b1816d2ac910562d486e9180a087c1ad87c9078231045e9899113261a9c59083af07a621d443b887110ae20f420a8be702a61c644cb8333264a5324478824903421d643828dd0882b03943d686a70f660d8c18d9565068205440ff8243264a0b340d1829707362fca19cc16b133202243d682210a42105419c835b2a56) (ReplayFast.packedGroup 6 0x28fa4d9c6d70b2926be4d78f4713de0bc44f549af95be27d41778ac2935731f468049a98b3e379a4d2c1f706891da636987689347075c506499d90320d1a4cdca87069e2a0a4afc783069e257a4cac9c1069a26c24c9c4ab08bd2636a058cc2930f1eec3dc8135278125fe0db91f292e71f341e94969851a0a0c1a2492d8da249d223fc3e108fd24ae5a38ca9075233a2494c3a31671239691886cd245d21ee43d86d30d9a410243dd03f0da2412a23fc3e308fe03b424348798f9232d2074c0e900cd21de567834f15bd216e651885a90eb1f248b942cd8c0a25fa030c061059921be025804922c521062628512907b089c10d8221150d096e12d94988ec7147c67e47618aee33fa39bc62b08111b560fb906e88f33b7c23c46b399da2d241d48caa8cf7520c574466d83ee3a52331cadd042a2d1a2fbcc7d1cb111e623c8d168b93146c63145958c1226721c0c861070116363029530892b1eb43d985f70e02132c015447f8be22f82166c7bb0f5a1ee4166447985e23192052c0a7014a0842169c7bb0f720b44169941a87f7017c20643218cfa0a9a0f7c1ef064225721c1c119067303ac176432183de092635b8b91018d07be12480c7142e05440f780870d9e02240a88087045e09240f7899d13260dbc163829504d203a44c642cda6d609a20f7c151059a0224063824903de0bf419089e107050c8604380eb27421afc9fd899d07f611fc24784510f661b541908383067227944f189af08ef0d3caa943218a32517c68e851b1a150b360638249175507be0a88087045e264c166815103de31644de838283df05441668249018e0c840f785c90707021c07593fb06de08bc06880cb082907be1c187c702a2021c166832101d64e8424793fb016e0dbc1178249018e0224353899d0ebe0a5406880cb048610544df8477135625cc1d8857b11ca1c640f74415a516064a1c1c2cd0642054407593fb010e4e8422883398f5a113c3cc4321849221ec62d42e186520e6a166c249018e0b0c5d542c78c4618b414a42498492031caaf8763018d092612481508533112c277415b8a36056c4d142498956021c117836f280a4e820a8c0c702a20c8456082e315b106c60fa943682a3054424a41a1862e52540ff834282a30544063838305c633220a8c15114320e0c06382e3197d05463b084ab0342031c3b0838305c605445a180d304562a620d0c1a1018e0e0c17181510b322d0a0d0c0c707060b8c6658151018e0e0c1718761034212b49978b448343031c0d083a705720ab41ce838305c60b1c0a886b10ec20c8404481b1045612ac06986630a8a41da0d8c973166e10547ec41a18492054435a80c707060b8c3b08089095606845a2822b01a6047c08e80e707ee19ec22e41a18492031c1c182e3058e1d8419087ad085a4fc40d08379053215148c283bd045606c2163c52119a906862a380c705c602243d681a11fb20b1c65242498ec212ac0a886b10d661ad4063838305c60c8404487b30492167c1158bf901a6198c08f811d040e039c33d8545078614545028ca50532466c8ca919708d232f2124c58d168905463b08151129e031c1c182e304923362163c31f17290926063838305c602241908595042a1d840a894c10ae61efc12482330d6212b433182c7136e0ce2163c86f194d0926a5581a31252219c15e93c483430f941f189bb1e1a26ca0a8c089018e0c841c182e30b2a1ad43b087b309560b340a88ccf137a2e4c7ec847901ca16a46748215037e0f1c0d0884119520ef414c94ab034645e4433836303e6054c64641a18b521efc10a83c70d4e19b418f8ce10e6e06943ad955519b505463b08089018e0c841c182e30b2a1ad40a881a1138e2e5c6688fd901ca270c4e285210f8e168c10a81bf078e1a9c1638841195e0ef414c81a322f20d8c1248c92858f19b418f8ce30e6e268c0aa8cde834314843e385a3042a031c17182e101121eb4508857b0b7a238c46f88e11236265443a8fd90f5a21d40d0892b058e0d8c41e42c7974219b45d341a18dd2249442b86a71f4e53f4a49955d0bfe08e418882c703421cdc4dc41518a421f1c10a86b5018e0e0c17183c701121ecc1a4835510ee271c6688c931fb2039418d956502a23bb44d184c719c521de06382e306921f1c04483210b2a1d843d68a110af616f4470891b132a20f443ac3e507c626ec438c5870ad120f63d984ab0d663f64495883d063607dc10381651866309241ec7b32aca24aa2cac6b10d660e741d283b1138e32bc20a85f8859b1d8425580c707060b8c19082cd19a911e64de834906aa3b5464642cd842a1ac435a80c705c602243d686a70f661f1c2908ccd136e33640728fd9142215ec65385bd11c6237c4708479101a20f448d8995063e334c0dd839b052e2b4c4cd82cd023a07dc1218069068e52140a98c8888f31eb43d9834906aa322418d956503fe07dc8b8438387060c842ca8c6687070c8463483830ec20c844388a1908f22cb2438c3830ec250241908c650d42031c3d6852110e20d6c1d58fef0ae61e62438ca1918a90e0e190838318d120660fb8a3087070e0c3b0832110322cb41158ee490330c8463043838ec20c84063887907062064a6047e18f5a1ecc26687e0903315cc4a7858518ea08543df83b118aa31bc49681a510ee21cc40c891b130e076a437c5f7095a)) (q (ReplayFast.packedGroup 6 0x99a5bbc8a91101291e25386e4916f0a249bd41338de204cc69788b7097921ce1cb813f0eee1dc426a4817875e291a3d1ced91dae08420ecc6090cb505fe0a981d9102e2054406885710e605fc1e9826f0f460cd238fc71f0e3a17e25bac37306de19825b8c7210a521d325aec18f258a3d525a3c1550a3e531a59dc0b703c12cde348942b01852846390851480f3134c2b8407780f2000403b4581a59e28442c04b338c0e23443788a8a965b0104a6e4b218cee10c258fcf690cb5183e230860f08b91cdea2182dd0d821cda589c02b272e016416e4b1182c2064a584c0d325a12c0e1f183df0bea17ac352845a80bf017c2074aff931600aa57cc5e50bda1a92574c36504cd2b86207805f10612b7e02d808c817b085c1d880bd10352b5633a86a4959f1eb43704ac38b2e1e8255fc37327d12a8e3d686e29543193c32a8766829f19643724149829e00140a44a9980961b342fe827d1d0927161d18b76925727144954a918f961f046764a8f9a3633141d78b5484e700bc1394a878c063882541c0331ea11cd6393873494c30d54a7e4a538d5e4ffa268c72509a125463b789508f0f1dc43c34a4b8e5a4ce21eec6332305073e1ee81ce89f716a427d4a49812e354a25ac3d9096927b611c8dd086a727b4524835306b2321a524cc9b0696332251fc819032d0dae36b836a94734b8c1f44a33803600840474a318076281250ccd011a0a146c67e4a1397822efc28f8aa09423235c440493b8c0e00dc49d4a058c2209024fbc7fb121a1a42316c0eb0231098e316826293db2e945dc834f173527aeab58c1693cb2dfc5c5834f16f5271e5bf8a9706b62e2a4dec505027d2616226879c9307028ca84496b86f62c4a4aec3d1180d24ee9e383f08fbb014c3ee488f81362c0a331c2c50cc52196945937c90730d641a98bdc8fab18b4132478380624c62331c2772279188e37786f11ff5162e48782498dde1c3a030c061049201844ae436b8c46182432e43338a8a14ec0b1851684b72ee45da851b1761018603081ef0f66261205ac927006245fa030c0b51072502412d8061016a20e4a04826b01f61eb43d9811d094a0ccc1b886f30f361e641dc84470b160b0c07593fb0a7a0dac1428329280e025400f935b018e198c15e87831f5e3edc7dd8fb11f6a00dc301833129d632223c1c7d510ca4154854907d26be00bc1ec82390f0521962c687d58096012483446638cc640d47f38fdb200640c41ec823500a64b9401b878382563cea331c6630f0642cc92391c3223a45848fa802d07b208e409587d48f07198c30395308cc7012c02491648b17018408e87ad016a502441c83330f32162c2b9879b073a1bcc31b893b06e212ac247851908fe142435380c70f06284466387cb0b7e0b9c5d688e118ae2cac15e8c5e88ff1b549be43338a8a0dbc3314061816a20e4a04806104b7021c2a28f290de5018606580b50f5a0184075825b0de628e43cd4061940a02d4721844f00c2096c32c8332858f00dc98c425b816a281441c94090cc61512030c1b1058e034406580b5107250243d986f3052a1b9c23f825b00c208bc2a2486186e2383a41ec6ff1379198e11786628fab1f5413948398f5a0bca3afc75f16862fec1d28ca48f070b8c17e8c728a13271c2844763929a2ab23afc75f07560e845f7475f962e0e7c59c4705847600aa331c983032516564a6888f1571142641e866287a327ac591839f16790e161a7835b159d0b4e57287631a0905466e18aae816b1eb450980eb147e114422693fb016a0b4c01381510de61e7414583b9280d0e063c1896a85a728fc50980b5022e01f4075845127f6113424786a30d42502434287ad0d4e1ecc9a687350f3a1c141ce83b9070a0dc437987510c6e0a2c28c8ba3280e0a5c169802502de14a42848a190622031c1c08cc719aa20f45d64381938e0bf46a287cf1dbe170452589e511be068c1c04385947e284c075845127f6054205aca1301d628fc22893fb086e113424786a30d4250243d6875f227e1b5408c821314621e741dc80b5004e28ca05ac39d0b2a0dc43d987510a3218dc3d6856f0ce61a14353934d04ba28cc05a8297018e29243d987510a320bf41e88529070a1f3c76f85c113ca292c47188df034627b443093ec870b27dc6ab8b71194232dc6ad955d03461d94432838487a30bf43428d450f9e3b7c2e083d113ca237c470886110720b040e08a4b070a1d9469f4a4b990a0d3456a4a49998e2eb466243d185fa0f444f289f70b82238440a8d3f148f06942bb8d6c947f28fc7948a4693eb33144fa8cc6948f28fc0438a30947f284c07593a1023a032c518895914730ee4519c285280d28c6379815094331eb43d9870094271a841994a1198b20b9c6724a05865625624afc5150cf51e0e4af835b0f0527de650834d15fd27d62488cbc93db354464f8af9069a55724f5c3ab07422fd24f2ca91069a2cca4f1c0cb251909761b1825c93c330542908aae938f20f410f8219151d27164e283a3075e2cea4e2ccb907422dd24cac545098a150a09ec13d09d9261e3d681b3130e0e6a4b5c99512d5270e8458103201527060298252907f20fca0949bf930e00aa030c7bb0f7201849d2826891a71f1c38b851b11a526f609e84da9377115493649b98e320d3c43c49b7936e27b41ad8355147126de52989f7069a) (q (ReplayFast.packedGroup 6 0x1b2c6408bf908763d7a20ec0030d9616a42d1841d0932231c455441d80060104792841d1bee109422a8f92884b000c0208f250d9617fc3c48c5f087e3d7a20ec00300823c94365855b0b52168c20e8daf07ee138c7c98c6911aa229c24f441d8006010479286cb183e32044558f5f11b231a421d8f92808317fc5bb40038082000c2ff8f37118a3e742d385a3091e0fa443e87d3115e0ffc63a8f531f1a141463c8c7d0b0a137c69b4003808218ac24d8003088a11642ad841d1e563c542d485a50b46123c6578e7b084a226444a88d9114e15f424c877b2a2d10762228f150b5216942d1866518661072001c44508b217fc2ad85a90b4a168c1f48c7310fa220c43f80fb0fa622bc46c88a707fe31d424c86c500063d8c79e8f590afe15f428281bf0ef62b5463c842d111700fc06b462b891e010444b845d093622cc6ee8f151862226444a88b51116229c63a8c1f1e42366426f862b18f522ce2ff8c8f07d1225e2ff85a90b46225c62783e8912f010424d84410b4a168c6ee8f2b191a3c3c44b8d99183e22ac46c8c1c912f11047958d6b0b4a168c44b8f2118ea22cc46b8c1d8afe074c70e489780b616942d085a70b46141472694d70bde109c2418d351a9e137409b8535003631b224dc041112e126a463c8c91839225e2228bf91e4a000c7af449b808217fc24d8f251bee041c639449b808217fc4628c1d1bba322c46340418b4a168c5fc804108ae114c21e849b1bee3e4c7af8c31113223642bf81d31c61126e2ad848f09360fdc6118c75116222cc453889718a2307c6188da298a316a42d18c571af1308e1fb85a90b4e168c6118df11af232d46f18c5b07fd308e1fb85a7184630c47ac8da3183e22943e994d9196a3cf2611c3f71132225446c88a7183e36d41fb85a50b4615fc0e98d7e983f16a42d18c50893716942d184e1093622cc63a8df11f0e3d647158c3103a6226446c857e893716a42d285a70b46225c24d8de9083e109404a8dcd28d2055c24493d91a62149c695449b91ae225c2d285a318623d8c60f8e2480832fe42d285a31f3a01047018ca718623db421d8fa30936138471e8f8d03a6308c63a449b8082380c5fc8f9d0ab616a42d385a307ee36fc082849b114a1f4c45794d918ea3d4c7c68cb58a0a33f2653c0411c062fe47ce855b0b52168c44c8895116a229c63a8f8d09c2329a020cbf91f3a156c0208cb5113222d463a8f8d09c24a4a65ac455087e3db42128e990b52169420e8665091e32be2d485a51c8e2b4c9ec848919e532a60209292994f126c08283f71b7d2fe62d485a317f23072651c8a9118d32867c98f87183a230e4618c7498a3041424d40038bfe16a42d18c510b5216942d18003083e30ce6198894993f229c24c4c8f8b52168c6274c8d87fe2234645c8a90b52168c369849e884b16a42d280a30ce21092315c48f0da618aa638c03b00b6185430e840f1ca60a0c638808e8c57016c5428ec30c6e18ac79086ef18ea22bc48a8dea950b0644542462b8b4e3934282862b0dca34e2542c03b1509317e3338c5f252e1a2a644c5d70d1532062d485a318be1264453889498c30ffc44688a90b52168c24c4c1d8b4e168c953455b8c26184460e855b0b52168c79b8c81191222946304c899112317c642c4431e2932062ad8ddd0c1a3cc479b86cb091e1b9c15e8c16983b156c60e860d1e6130762ad8c1c97f3231c4548bf898f70ffc7874c1d9e5617ec3088f368bf716a42d186cb093222ac46c8c688ab717ec63d855b0c2223141f4887d190222bc63a4b7796ee3072640c48f10fa21fc3e988a707fe30747c68f531f3a141463c8c7d88b6109c63b4c1d8b52168c60e4c798b4a169c6834c778b52169c678455b98f617a42fd85a90b4631dc01a88c518f20fc443e887f0fa6222445383ff1862126436586111f1a3d4c7b68f9d0ab6141426f84d498ef17ec63b8c75116a220c1f44c7798f631f422c8c7b0ae617a42fd85a90b4e168c63b83ff118a3204967887f114e12643658f8d1f3a3d4c28284df09aa161469b48c58b4e168c39d83e9118a148a640c5fb0b52168c1f4887f114e320263bc5fb0b5216942d1888d0fa622a444b887d09320fc43658003083e31da640c4990d9638f263ec5fb0b52168c3088e030d962ddc24c4c318b5216946184c7b8bf631ec2d485a318fa0fa263fc5a519fd31f643f88a718c131ee30686111f5531e61f8934f18e931de7d18e0308863db263ac5a50b4e1bbc25c4c738b52168c24d8b7796ee0fa2638c5a3032214c4295852f1d861cf46a34c6f8b4a169c3778c691cae12e2634c5a50b4631a2636c233011531a63c4857c918722bc4614c618da2126262fc5a90b4a199c20e4c5b911a22a462bc10909350ffe2d485a707fd31461f88c4f90fe30ce4538bf89863027420f4c239cae15fa60fc1d30afd3076365849897f31b4c24c4bf38b4616a467a449f820e127a5f8c07b26b92f96333842297c300b40394bdb844e4f32009c03b00b2004a5e9c3cb0e461ef25e7c6b7029d2ef60328bbc978308c42e34bbf8ca619342fc4bbd8c66103228ac7290a2913161f284c5272d2ee61c5946297371adc95d8b9b05b12ea62f685e70cbd2e9e00f80ef04ce4aea37bc6fb0dee1ef25d0c7250f7a1bec28b4b9b81de0aa25cbc1911dc12e4e9ad862707f6019495d4b8f8c52) (ReplayFast.packedGroup 6 0x126c79a850f26aa32b46ed85710bf615fc28945fb8ae2126c79a850f195a376c15e8007041a07ec1e583cd17ba09145bf85fb0d9a0b547978293023117ee24d8f350a1e32b46ed82bd000e15c41e58bdd048a2dfc3dd8c07051e1b822bfc2bd05e20bbc2bf8a1d13262fd22bfc3a107462cda2b8c49b1e6a143c6568ddb057a0f249aa83cd17962f24231832b1dd20e8c1d0955717b1143e24d8f351cf2027c158850f0a270cac774450f879a0f245e48bcb0f620e741d1879b17b1126e1e481fb04060f3424d839d29ea39e404f82ad17962f241bd83a11d422c3c59d8a368937126c6cb8ee929ea027c73c8007041207ec1e583cd0a1e0abc51b8ea10656386c0c98ec102ee0cc455e450f9dd20cac1e583cd29ea027c5e38bcb093608240fd8ec1069a064c553449b9e523ba4a7a809f1cf2001c1e583cd0a1e0abc5e3832b1d820ca424d450f946e3a84797800707961edc1e6832b1d821d3c198873d1899126e1988ea08907087c11189f2883b120c6db841d01c6126c24787b9041e1b9436985710a26143c24d848f173e4c542f388c108b515c614182dd1756305a289c49b083a038c36987b9091e1b942418db70076083c50282831cc60b74289946b1d220b14633451383fa120c6db820f0f720a0c16e849b083a038c369848f0dca37ec08f81071b4d143e24d841d0f72123c372850d841e16ac0fe85b1023e125a241c41d08e600bc28680690906038c2a6849b091e1ee410781fd0b5a16c437281210da609f40848a6712aa255c0398a730fca1fbc3e888871202105c7c592dd0a1e3d9220ec571093617ec6fd81070afe3cb401a850d083a221c3f787fb17c2144c13c82b91db60cac77f441d8afe3cb42fd841d1bf517ee2bf8f2d09363ca46db850d006204242fd8fa5277609aca5a80728bf7126c2bf8f2d1e5236dc084850d0c1a163413593148aff126c24787b9041e16ac0fe85b10afe10fc21e852f823e14ba2bfcf650afe3e9428a8f4b093611a424787b90b621b8c3688cf68aff115c28a8f4b093611a40fe820f0936123c08f8dfb0b6215f60838a568a5f1b8c24b4237846e026c3e8449b9eee14bc796857d01c61804239803707e2126c441890f0afa11cc24180e30a5e3cb430085ab0b5e0fbc3868e0502e21cc42a18f948afb14bc796857d0afe3d9421c85fa8aff14bc796857d0afe17ee6fd8e350906181c24d92cf10fa221c4418123100e243c0a5814d0e1a074477f832906563acc76d83551a5d15fe71a84830afa14bc79686070afe0cac7948edb19ae36da2bfc52f1e5a3bfc30384511f4a199c15d94a107e115f62978f2d006215c67948db68a5f112c21984491bf63d947d283db013a199c29780e30ae200cc71a45718a2a3d2c301849b0ae2398c310855b090638d22b8c0430c260a14120452f88923e942198f650cce112c6fd809d07b6184c02186370a9a17f42398483006614bc6db93871e96126c2ad87411cc515ae3fb814a8ab708d43ee452f889637ec31b84730066120c2248fa50bfa15342198f650cce02741ed850d0a5e104411a801509362092297c44b1bf618dc239803308923e94291c103153114562d785b1084d144e0609515013a3a447898f648a2350fc493450f9e5a10f47d2450d8b5e16c4024804b1a45127e9cf939d0491120e096812b0905126e37886ef09073acc5718f8889031ee437084490dc910be37784be885b3f6437244278c4e10220dcc1b9084d10162c782330b8d07c6106848a837706ec3bb83968007123c00181f12a761012213c1b5005510162d485a319ea07c4001855b0b42123c21383e50936133435c842d0a1a10140f685f9085e20c410687bc885b1ae4242848b085e081c28a85f8884f07c4213848f03e210b42d385a30902161c69b448183e2000c247849f09061ecc3d684812976144a241c48f03e2120c103850e8907123c001849f03e2144c3d584830a1f109c41844838402120c2b8449f8a22143c10387b309150f4ea0783d283e307c4001848f2a5231fa24dc5a70b463422216c5690ad61eb4a26442583764ff2001c0030b4a168c68880030b52168c67a848f0ab6109424d849f090a0f84216449f884a126c3d6849f098221c224fc0030b46340224dc5a70b463424001c003093616142d285a70b1e34d224dc00318f210942478e4f000631da216c4851062141420282010ae207b63b787730bf1000e00185190a4e14bc2968d050b52123c6778ae5197e0d6c0f6806902124fbc52c44258b4e16a4212842719e210942138bf3084a109c2d4852719dd109663c81f10a4e31fa20ec607273d0ffe076848a83e316942d18d1083db1e9c0f681f10f4a4b02020c6250e4a17e2001c42d084a000c02083ff1bba32143658c8087ff10b41ff841d0006010436585ff0b52168c24c88a7115a241447f849b1b324b742eb8e80893717fc02d8c71150a190439e8ec2885b109420e855b09ca53c2212c41d085a000c36585a90b46109424d84e11f0e31d464f88b0893710b42ad94f0885b000c0208f2b084b17ec00143ff80061b2c21285a90b46126445288ab0fa623641ff8c691e91109600180410d96320421280030d963182212cf0f08763cf220ec00300821b2c2d485a70b4610742168425194231bc7c1873b0932328c291442d8b4e168c7928f210e76230c29144258006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8843e085bf07be0f9427785730b7a238c4928047146e16644b7404784421f042d185bf07aa0f7c1f28857008e1c0c21281530e322984a0a9493030208e409585ff04ee1874024802f259a13bc3fe8573104e048c47685bd1cd60b2c46f86ad299110961ef83e512de069e2cc84ee808f215c2df8221008e06040a989ac808f16fc11087c10b460f7c1f2802f09de15cc2de88df11d6011c094814d0ffa048c0d389cb035226b4165c8c714c1069e1ea83e307ca10942c48971129225bc0d38d272925011e4658573005e16fc1f183e5268e272c212858912e21abc4b794c90e8629843d394930596185c095804704ee09440a68805105d1abe1f083e50e2e1c644bb46a98d5e3a4a2dfc9c90a32307a248c7cb09221aa447a88e70b7d307e1ef83e509d9307610287bc97f31c8c1a049c1904e27025fbc6070c06495a2c5c58b12112fce3e088f297b30f3c4da4bd787be0f9427689c8938318844e049db9e02276a438c6b710e12f06228812096ef01849ea4b478676099a59ec0290046009c00e8afe92ef25bc780897696770bdc4c54b358d6a1212598c2270746502a594c0f7255d06ae0d581e49333271c4cc4b0d942a0bec5d2430186022fea582cb15060227f255fc59709dd2af6a2a8eb905b9158e3de856309b52a9e252844110612a162528bbc89b71bdc26d4a738dc61b94313938094cf14142774a578746530a51cc57b04364cda4b9cecd12e519ce33986750f79284e50982ec946f14840a983552909284e48881ef115527ce2cf8724938b4d342fc86792561171e11985c708b2047a4cdc6730cf24f524ccca97170e2dfc5838b8b171a1484a9746b38d66266459e83af197526661d089c49327163c27448418e4221024b6c7b30ea5239693d88e492d75204509495785764b9a4aaca390d21235e08381d10185235616e92bb01122f0a459c6791165231e3788314918b180430e8b8291870ae416a48b5838604a40a6429d86f639bc14e48b382ae0a9405682dc916300dc9d648098a3e05544048b46915703ac16e45bf843615dc2df48438cf2391a41ac6a1274520ce29a8bc090374eac0a4479f818e1b82355cb81144201b4557461f8e5a553a185c83510860c2a291c02d0a4511f623e8bbc8a9f194c38f451384ce4d6402e92b08a1f0b1428944b584aa0b72245c723157d108e0a9951d14c1101e15a869310664cea1dfc1a30752076a1bfc5791035093635a840709150136717824d1df201347c8837f1d5e2b5c3d881fb040607540f2879d09d64a7a026c37f1d5e01341948ef8809b013404f8455009a027c6fa83bf06fe3abc56b8f81150638ba1dfc4531f350dfe1268ef9000e08d43d883c903f6080c1e583cd1c5e04ac1df8f9103ca07541bf8e8d2a1e53d46568f5d1f361e7c6fa83db013a0afc3c7803305662cd4598850f0fe10dfe00383c9079a0dfa1dfc04d013e1154717824d1df20c44026809f041a07ec1018df503c207441968b9f051a2fdc6d6437f86f62ca2159c09d0d550936026809f041208340fd820307961edc19587a3032e1d44315824d1bea32b474682b108ae3e6a126c2af1d1a53d415e8f9a809b082410681fb04060f2c3db804d1f3653d4746824d05660cac3d181970ea20abc31542b386fe3abc717824d016e01347cd94f51d1a0f240fd82031df2078415981d112d50dfe717824d016e01347cd94f51d1a0f9c10483c9041a07ec10183cb0f6e2b5c193832909da1e8c0cb87511df2078465982b303a254ac4cd424d87ce28dc7578e2f025601347cd94f51d1a093477c837b1bea4eec19686f1051e0a3418a8f971b5a454c428424d87ce28dc757804d1f3637d4a7a8e8d000e082410681fb04060cac72284f10f460cc4625404d8c0a0f5c1e483cd009a3a34a878f5d0cce32b46fa803507da027443e888711062224403890f08463d5471788af0cce001c11a8d73077e092c7578ad71f021bbc09684bd0492153c25a88ed0e1a052c38b8b470f0a187ca86424b824608d4378812b0499013633486051ae6001c1df8e2f06fe0fb4026824b1d5d0dfe71786690c0a0f9c6b98007077e28dc75792cf009b04ac378803707ae08d443e88871106048c4768807009a243c69783150c3e23440a5870d0e1e068c1bf821522ad092e334860507ce0f5c003823515ae28dc7178f81006a026c1f6812d0dde21f43e892a911da092c14d48a58b5e50a244cc5ef0bd2197a44bc0eb112b08ac06994e4898313044cc43258dfa0c92438c0eb1bde2086a6084ad08b21b8a3fbc6ef025a539a3eec85b16091e9e1e281531041056e3e3815a8f031dc43c047a58c0254c23b7c26326b21b9234ac0eb17464ac410886bf0d291d8ea5183348e83194432b85f88e4b117459084648c5716543b145fb8bda179c32d457f86320cfa2b8d42f03c1144e79d82508a1f091c3e8449b88fa39ca16ac03303a2031204fc49b1e6a027c15e82b11d12376a04fc50f1d8215fc24d87bb0a260b542b88dbb013d15c624d850f1d8215fc16a8007041a0f2c1e68bc706620d347508aa7146e02dc9fd409f8936143c760857f05aa08341e5809f05e232b45f493fb069a2ada16ac7bb079a0b542b89425161915fe00383c907960f345e58bdd013e0cc415282a31d4217cc6d0457187960f345eb834f12d9144e3dd83cd05da36ec175450f8792) (ReplayFast.packedGroup 6 0x377c0e9810313c7283450385751411276e1588e5092530cac4ed832713c61ebc10283970ae61e740fe81e508e6399c07185ab0b5e16b45248543032224a46ca827705822c2c2bd8bba949308142b981fd03ca11cc3988b9f0f5e08141cb8a491d3e38647754a498f5e15cc3ce892983aa24a45ad4a37a9a63a7a4f1c57310222e7c27849db902215cc4ed874b132613c24edc99313b52776403890c93b720442b985af0b5a13bc44c84dd00364c6a4e9c7a31b6205dc71949d1879e3bea408c7af0ae620444e88798902320444e98d4293a320444e98d430d4216ac4e88c291a8a0bf466a49d3902216ac2d689d316c22d8a4e9c5ab0b5a15ec2bc8d3c93a316b43b08811169d272ea908ed29023204410585ab0b5e07f43da853d0a760dcc0c98f290e9d2046408832b1395273e2d785ad024a135c5a848cd8dd21bbc378936d1d5920464e583b7077615cc10281fd03c6034c06a88cd041e082c2d585af0f6a16b40cb87510bee1e8c1948343136e273c07188111a8e35042ba8d4c939f083c98d82852a7a0bec1728c54939b16ac2d884ae919b16b461388cd185e0eec4e548cd8b5615d4614446d89ea11a427b846d119a15624e5c57303fa08140f249c99c2211cc3a58e32938b01240258410937f1bbc37889b59e462b8c75149b18b2e2d2a494c92916851cd612a8735047608f40b288c712b51c6e38d953e935b1a6434f85f8934f1a6c351871e86d30da40a74997843e1f249d9429d8de2180c3c586690e1e245495481230539264e1478b9e931704b425e497f8c0e1e24aa2932c8ed71dac8d2497d8af206924bcc6090d4902f62bc80bc92ef08ac069859912eb252c0f1497181661a0c153496f81ea00aa0d2c1a5268e4aac959464b87ba12245de430b809604246e58d8e80030004006814a85370abc185829a897f04b425f46498c96173c3244963805e39d200ec01d1389256e00e94568a9f00742a74741803a1d020f6c01d03d9010600e8040837300740dc4571803a15c2216c01d0859254e00e8b1292970074a174949803a2a8238fc01d0e3d24f600e940091eb00745df4865803a2192479c01d137d23ae00e89e284bb007412e4705803a1c12474c01d12fd105600e84148d73007435c48e7803a24f2470c01d2961231e00e934c90eb00749824697803a1a5a434c01d1fb1216600e937090830074950483b803a4c9a3b3c01d0ecd20ce00e928a902f007494746fb803a4a0a015c01d005517e600e85f88abb1bec2ae84dc902b1e2434847c19a92375438347a78b1e20ca381c851115a1272357c12b0de227b2356c7ad0dc915fe1018c1c87ab1f0c1ea421b84362fca011c07d004503b60768aa6890714a4420424d81ea0932113c76b18a5057e0af8bf0836b089c241416582ca15fa03cc1b500f11aa63e78a908beb02a45dc45f180063c722f5c0031d51170600e93968b4b169443445bf86b621d22d3c5a728b916e61a689968b4703b441842318462172a164c71902a60f1c2d281a903e643f442c82c90669164600e808710c91626314828b26dd156e28294428a730e5c1c9868115a510961418b9e86db0ac42dc42c19a362d542bc8d10852f00743b88775177d050e310855a808f1ad43724029a13a48b40e99106804f086c10c8217149d008e12b80e8803b262c00e82fd136900760148023004e00740238aff0582273c9dc81431369011e01380290046007457f89cf091e011c14b85bf136a554c1b64047884a274c02389cf06d23554160c047058210962c8842512fa273c4a980230be2099c9c589b505d2269a212c04706ce2cf42c489b505ea25f21b6c4a713990b0632c89ce852f0db402385a3136a10944b185bf17ae14e44e687cf044e2f644c582fd05c6273c4d3865901d64f3c5e793a327f60a5c2478685016e1704160883b11d5168e0148023004e00744a989b505f62bfa1b6c36d12a6164659d897c86db0db44be89ad069626d21b6c9b5008e10944b1897d06da122c9c983170b220c0c4e74591804e17d415493ce884b10944da82fd167910962128349136a0d5c4be8589808e1c8c1f289ce8b0f1ecc3a744b58c4204b42ad44778f5a1e72212c9b5069a26b21f2c6590e9d0f8e391834487c31eac3ce43df80c21b8a1eaca5726624e3a023c04713910e062d486a88597018445541a78c024f4430d932a808f011c1ef83e5157d060607584b4808f0f7c1f28047030214d44c94181808e16fc4e6939506de274c4da8181167a274417d8953045e021c0758b11274226b42478476830300a40118027003a2bfc0a1c2e3134d03fe043937c808f011c4e680ff12ea0f7c1f2859109dd05061db945281ff011c4e681bf004e007407f80d70b1e12a4a608b0281ff17ac2fa83df07c603fc352858f094e117207fc3df07c6163c231404792c6274c02380ff136a16fc1ef83e52a5e0d6c4ee858709dd03fe2df857b0f82086c2de88e11236237c46583d50eb6069447481810282050c4da83c1075e54bc479879106b60af44a581a7149203fc5ae41a78b7e086c2de88eb0b460f841f292c30f4e05544ed89b083031f042bd85bf043616f44708815102e26d2023c3df07ca011c0d3895a808f0f7c1f28047034e25e2023c22113a61f042df83df07ca011c40688e3159a16f2023c9d307c20f940238f010b66150c5eb40478702)) (q (ReplayFast.packedGroup 6 0x14546cf8da51af613fc6d4470784a6066c224843d13b6389c46e8e288cd715cc102825303fa066c22b81e3089210f44ed8515007a05dc7648ecb1ba63b3c27fc1d312cd066e794803d09fe066c4f38dc08337276c01e819b04a63ca427f86ef0cd616ac2d781fd0416064c2a18731127e1c1c48e87f90f8227d47138f13087e10cc7058dc5122638a23e0c9db0dde066c2d582530b5e07f4105803d1e52064c2a187311b4a3c4c21f8d890f8235ea4fac03d02ee3b2c789843f086639c46e989131d9d19ae27f8f29007a19ac3c489e79c7e05dc77344ff8336204412987af0ae61e640fe820b007a3ca40c984e10b5608142d685b1152a078c069844b087e279c3c484ff1e663dfa4f3c1fd041600f4794819315dd276e0fe820b03362044129803d1e52064c27085730f5e38b47698dab02ee276c4f3879915dd279e0cd881104a61384716803d1da63ca46d5817703fa082c0c98573041e081422b844903c637cc08d8f7103a604144f349db8336204412984e11c5a00f47698f291b5605dc0fe820b032615cc2d582050b5a1dec3c48a951b063e3a4e0c799154125ee02c828b26f614dc047493f8f5e15cc34287990b5a152468a48dd8a92094c0fe84570892083c2d585ad0b62047c799484b911222bc49f466f90fa0d544e042539e52094c105803d102215cc2778ae3033616ac2d781fd032622543378e0d0de220a627e93188cdf2b8c01e866f1d3a181c46e466f95c616ac2d785ad0cde049409584dd1b1a1ba40bb8607259e206c44181bf121e467c54a466f905219bc43e92ce905336340bb8af48cdf048c3788b850c0e4b3c57a888306aa546a129c20b007a1ed4408857309de2b8c1a1866f07b216b42d88ec51c3e3a8c11c812b0de225ec1298d9b009605dc994814b06f21ff440287d1123a02544a28f3916423c5c04e80a31bbe210c73e4253825600f4762866f0b1239543108053066234bc425882904da094a4bdcf29112b225401b80311b01225670f802f1b3519be28a8f11007a3b2440885730c0e13bc7118ae3259e3a9443e888302561bc4091890f15ea2e141aa870c8b2b05ec1f7438584de19ba0cdc03d041607f40cb803d041e082c2d585af03fa08144ed867b0f46066c4bd803d0f6a082c1a282911265066e1c2897b041e1ee416e81fd007a1ed410583450b5616bc102819b13b619ec3d1862b1182274c10785ab0b5a2a5444a89d6870b00f410581fd0b2a066c4bd820f0f720b743da8345102215cc2d585af040a1d4433d87a3070a28d4278844b0231165601e87b505221d4433043858b5616c47b9946f13ea0e1417e859494932a840698a3492f70a144bd803d0f6a1d449bd49d3841e082c0fe820513a5276e01e87b50ea125ee40885730c1613c2460c5730f5e54ca335c7891b810796314865c807b079401e8281173d00f601e88110ae613c220cc54d1ef9105e56d8430807b079440885730b5616bc2d68417050e00f402c81910a8628cc27784dd0bde0d9c1334417949220442b987b90f5e16ac2d685b1082e138420c843f0896115c36f87991542034c24b8f711eae4a6c7bf44198ae607f410281e30ae61ebc46044179492038c40885730832180420b866b11ba13bc5718d8c8cd729242394417949211cc01881e50486038c208804b102218041f4887d07b215cc3d785af03fa08142d684ef09622b8c5658281082e25ec3e8812509ba1ba42f981a70cd6078c460ca9f154119ae46093bb13b6199c49444178486104430083e910fa1f4c7b385ad012a19ac4ed841704fa2eca335c5ad0b623c4c59084311cda24a42f3866b262a373a565c0e30c0223761f48883121e221c40386f111a21c3c0df877b1541106652480e303ca090c20885ab0b5e366c2ff804b08e60c9c0178ea3047204ac37884190ffa24540a58d610e1910661ec854d0b5a16c43e987d111da237404a8665083210c478b4a4983ca20442b985af0b5a1d2c52482890c524dec44c860b09de13740108ae8951b074c5464abf806e206a553c6cd1e711f6e01b87da954316ac2d682c11a5a15dc2ba8b5a95230b741754a498b5616bc3a5854294133c5c7898e7c940f1bc44bf49db8b5e16b475395211eb52736a23870c925316bc2d68ebd2a423e3a240c70f0bba4a920f2c20f03fa24a4135828f051a399c23982350902282402481e50232038c2398573040a07f40f187af11de273454f8a06939b17fc081953083cb24a41478473051a399c11a87b90902282401780490ae6038c13587af03ca11443cc86e1139a03ec52489da94af1e2468f49db8f4a3ce24e6c929051e1ee414684730902399c11a8a09005e079422886e113990796408857309de1ee410781fd02421b944ed8acb03c9276e3dc86e5041e07f409085730b5616c422d8f131182199424b8f1f1efe3a1c3c489da83cb00fc2d781fd040a16b4308832b0d4a07942f980d7004a1372504c8110ae613bc57180e30a9a11cc3dc8d9b1b1a17fc1eb803727a22484378887d110635ec4bf88ed121e3704332870f0c222d02240c0e3041e16ac0fe85b10902282452b844b2a91295e10785ab03fa16c409084971b5128262b987af041e16ac0fe85b11412112c22b81210f32125c7bf8a498f121b3468f4a098ae6083c2d581fd040a16c40f18119095e125c6f681d302062802503c5ab0b5a) (ReplayFast.packedGroup 6 0xfc4441890f110e201c43e8123016e0f9c1eb800f083a1ee40a6844f08861b7c24f8f0b1f1e1bbc7688315064e3af224fc881120e127c7ad8ef71ee2199c3c588ce893f221c403814d1106243c43e88af0a9a16ac3778a87085e19ac7788ef308e2199c36589df11d911d6007841d0b5616b42cf81bf064e273c3ed41cf8236073c19582d5801e10743d785ab03fa08142d686f4839f16dc071860108e6106c007841d09be073c9488df307de05c416a41cf801e107420d84df0b6e11cc01b83d70236038c23a887d039e3c4c24f89c509f23a6c7c7812d046d13e62db80e302360f5c20d800f083a137c23a887d093e21fc3eb854d25b9127e2a68dab1b823624377871488eb3e2c1f68dc0839f16dc23980e30236106c007841d09be0cac0e742d58b5616bc37784fd058d073e01b854b138a3e2c43e8887100e1fec0e781d1029a004409682d5057e3e3a0e7c8af1112180401b854d1ace3c2c7788ef71eaa027433386ef025a127c966842f1316073c163814b0f7e1df410a81c1046a13ec208411b883616dc23980e3001e10742d0868508820cac9dd8453112a23bc08d83d70c0213e426f854b138a3e2c43e8887111222bc40387fb0e0e359c7788ef7013a1bbc096849f259a10bc4c58af5058e1f443df875b042a0704a3081730e2e178411a8937126223c4210841108ea07ca383c1d1029a0044461454b9b2a36ac951933527a113e62db847306564eec007841d08a6046c1eb88ef112a07f410281e10c2216b422080e30b56167ca25824110fa221c19394950032201c4e7854b02ae13e44e28d951b1a074446844f98fa208dc11c8e6c823707f410281e10b62003c20e844101c6083c4778eeb1b363c5c0e8844d02363c7c08289fb1406125e13b846909f1106e2db8473041607f41028195092e1d4c19593bb11de078420d8eeb1e4e1c1c6cd441b8b6e1f0410581fd032a1ed43a6841a8f8316dc07186010ea64eec195849711de003c20e8441112a11cc77d8f61013a0fc444387fb11851d4e19585b70f6a1d343d78205092e003c20e85ad0f8207f40f085ab0f36167c2768ae3112a082c0ca85b708e616ac2d7867b1df63c9c758812b0ea51f062db87b506561d3410581fd032a16dc071800f083a1ee43d785ab0b5e1e6c22786df0cf63bec7cf8f730f161b2c68f44978b6e003c20e87b50e9a1f0422a820b03fa0654007841d0f72083c2d585af0b62111c33d86df0236125c7b947c1801e114c20e45b78f82003c20e87b90b6e4eec22786e30cc11d4e1f587db110e07444038d7b128e37e22dbc1fd0f820c9c306820f023220442db83650ea524d67758e1f1bbe3ce45418f2291bb181c9cd48c18d321b8a408c20b03fa1ed40ca8377116e0d1a3a9c7b9041e1d4a3e0c1fd041e4c5c08c83670f721d4e9c28a908e0f05e40e88a888cd74c6477546438d9a0db220dc5ab0b5e19ea189c3d707b23c42185c4e529fd094e138943c834f09f4185419b8b5e16b46c695211b5502560298235025a15341ec85ad0b624f440d3887d1c82199445787d1097e025420d84311b49051e0078447083900f600784590839003e0a381710336038c01e88110ae611cc321817b04a62b8c33584f113a63ac41fa812b0de237ac48a812306260cc400782832a3d19ae0a381710b5616bc2a1819b007a1ed43a74643828e05c40cd803d0b5616bc3da8b69028e05c40cd803d041e082c2d585af03fa08143da875309ff19ec3d1442595c63a720a3c4ff033600f410585ab0b5e07f43da814703262da40cd803d0b5616bc3da875304eb19ec6d84147833611cc33580e3007a20442b9820b0f6a051c76284ef15c60d0c75186f11bd624540918706828f066c3da803d0e9e038c2d585ad028e09d421285ff0e7a1c442bc857b1ab910962128275028e066c23980e30bfe1cf46f581490e221bbc37887fd0f1a1e2409187c108ae24a2212c275028e066c3da803d0e9e11cc07185730b5607f410285ad016e074c0f185ff0e7a2dbc69d8b7284eb066c239803d0ae61ebc0fe820504ea374c0f181d3084a3b3c22489c0884b16ac2d88b55154223045a64275833615cc3dc87af041e109422584570dbe1e6416e8a48828f4e1c0cd8473007a245448e87d3100a09d476481471ba61094225843f1c963b3c2aa8eca828f00f42d785ad03a600cc0a39543025a272c74e4275922e1f5c48e8805122a048c0cd87b5007a1d3c23980e30a9a1ee42d585b10e7a17fc0a481d303aa1f04212844b08ae399c36f827528de190c3668f7e8f83066c23980e3007a082c3da8dd906520d0c6e78707970a0cc49c4800e8cd7066c49a819b01c6180440883f1110e201c1f384ff007a15cc10587b508e619ac00784ef2a862b8c6c68343271119ae0cd847301c6180440883f1110e201c1f3803d0ae613bc57195431d3a21fc3eb854d04ea53ba27fc19b08e6066c01e87b50e9e13fc57181fd041601a401e8193005e066c071820f0b5616bc10285430cf63ac43d1812b0296201448e86f11bd513fe0fe820b00d200f40c98253833600f440885730b5616bc3da874f0a8613aa0cdc03d0ae6083c10585ab03fa08142d685b104a63ca40c989db0336115c21e844903c6046c38384ff0cd62a5446084971eae37b42a48a8c89ff1c1c2b9820504a607f40cd845703c6112421e89db1e52))) (q (q (ReplayFast.packedGroup 6 0x50e04a87b50b121d3208fc3af17b5026e28c80510a3202543dc820f0f6a1d443a6829306ce162404d809109560b74176409b807a3974303930325ee0fa2028c7b5038d00f6007841d007a114c01e81470f721b8c007841d007a014422a81470a19014601e800f083a10ec08f81471efe3d5c7b986030cce026c0288f70823f00f404a800f083a16ac2d787b509ca14ec29e94d103221d3a04dc03d028e1bbc007841d08aa37b404a93871e8213d4714812d0066066c25e4051828e02549c38f4107b2003c20e8ae31c72138c4668eab1ee6534411c80e30a9a4c34702403d834a3c9c01e82531bbe387c019809500a203ec04d93871e220c4c4df800f083a10d42268f171e72180c33382bd05aa0ca40608b5d1d461fc43fd8239025620941fe87d080a300f41298ddf013602549c38f11062626fc007841d0b5616c42578013086a11343628e551e2e3ce411a86210c06199c476890325da0afc7948eeb00a20ca40198ea30256050a01ec4fb1e2e3c7c01e8ddf012a4e1c7888469041e07f42d8811f0af900f601e8f1f012a4e1c78884fb1e2e3ce42348f290f7216c40ac80e289f7073c007841d08823c7c3dc820f0b5607f42d8852e892f16ac2d7836706ca19ea0d2c519012a16ac2d787b50b5a16c4a6b8f11034a19ec3a8874d05263b8451983670b12395427e849715ce2b2454e84f5048a3c8c27d8ac089fb14643da85af0b56069433d874d012a1d441b385891caa0a4c5198ee10b62535c78885ad1a12325c5da84f5048a3c8c63284fb89ba4e2c27cc5ef0bd2197224bc3670f72083c2d7851d17623254122846d85ba318a0d2c1a50e7e3b141b281a50e7e3b1404a873b01c60a4c28c80a309da16b42d787311132137400d8021011a16ac12d86610b1239549c5846d192e0914632446d8a3617241228c94834b146410581fd032e1464051809509da12c44da8e1f0692125c0b885b10b5e535c78889bf1ad2003c10581fd040a16b49a8836f19f2344c6868cc908da1c343858603034a3ce45ac832b27760782236c7cf0256003c2d08915123a048c4028315029206a41d0876508da2f6a24bc5ab0f6a071c68c40a38a3216ac2d787b50146125a24fc62111d9125e3a88a188137027404d8a0888eb06fc2cf43cf820a49da188d3a91ee22b8c46e8eaa84a7003c227841c839f003c221841c833704b437788b9115e201c48a89cd0295046e2d785ad117d028e2d585af1432340467e83730a3a2b9204ac0950146073c08d800f083a16ac2d7819b09be150c7698e1109ca1cc437782c71d89066e107820b0b5616bc0fe82050f6a1d4427f411b833609e4129811b039e2a7213ace291ee22bdc78f42538146003c20e825309ca225426f819b039e16ac2d78177092d094e04a825313a6094c3da80950ea2066c08d81cf04161ed4499827906862a6c19489d084a702540e7811b03361ed43a885ab0b5e09e44b5419b839e16ac2d7819b0a86003c20e80a309be36ac37784e51b36181c44a8e7e83371ed404a87511b621cfc08d85af0b56073c4b5820b126609b41a18d6306220ca40cd8d9509ea0f3c66e411b839e02542d585af0f6a046c129875104e9094e12982850236361413580a3001e107427284df0a2a22546cd8dab1b02367c09686ef0c0e0fac1f7866f058d046e0e780a3001e10742d585af023611d427284df112a125e7168e1f0dde20a223ac09508ea05f44e94475839e02543da820b04a60a141a287510c56083c3dc82dd04d616ac2d781fd08e9046e1298285041e1ee416e80950f6a082c1a2826b039e16ac2d781fd02ee046c3a8862b08eb508c4eb864f01f6048408c85150cf6396c225886f17ee54c4793411b82ee094c142820f0f720b740e785ab0b5e150c0e780950f6a0f9408d89ae84a7038c39e809508e6094c0bb802f01c609ac2ff9361285a1042129c0e30a9a1ed404a874f04d6073c107820b03fa17fc12983431b1a18ac37888a30da647f43668da9023211446e0425381c617fc2a6826b0622066c3778deb11f2245a0e7c09515a1046e007841d041e07f46af40a3812a082c2d585af03fa028c0c9853f0bee274c57240a38f6a025430c8750812b046c135828f08e60a0473380a301c6180401b854d039e50f41358349012a18040cd86f127360b1c0b88a690e624dcc6d841cf82360a3c23982811cce028c0718601006e0f9c2a68253039e13b46d884b10e7638640cd41cf8146046c14780e30c020a04733826b08e600dc2a682530692003c20e84df1b560256377812d0c0200dc2a6825307e202541f782c710fa221c457880713164b3410a88088147073c051441b8f0217e20e7c00f083a114c08d828f0502083c3dc82dd001e10740fe86e1146a111c09040a382360a3c071854d0502399c239826b001e10743dc87af040a22546cd89c506560c9c75183970256073c2208f17014622cc73e40a387b608d4051850e839f3bac07187b90f5e1b8479c8aa70f3653b208dc475039e046c20d832b05ab003c20e82d509ca137c49a4475839e046c2db80e3001e10743dc87af0b6211541958f391dd6366c3cd878b089e110c36f8f1f1e2e1b2c5e284971a65073e2db80e308e6046c0e7832b0f5e1e6c23a800f083a106c26f8601006e14642a683f110fe1f5c24f812d1b564b747c7449f81c6180423980370656) (ReplayFast.packedGroup 6 0x3ca4811828522b6012414791ef02fa184c03b832f066246cc887873f005e258c3f592c710ba23243f483610a4a48d417184f3158a094426c95212a22185427193d90d0655ba03bc049049e0b94171807705aa0d7a138c73b173e0ba447b88ff1202209c09188050fda217c13891ef0622408c141915b221e05ec1b082e3000239aa188c17d00ee0bec1b04271973e0a34811910f04e2258a174c73b173e192436282e923de0a341b783712046443c0bc864485d31cec32485ff0c8e18748ad828320460bfc17e817d00ee0d8416ac85d0fd509d613e861d1c8109c6022804b0092487c8ad863305023d34133425b96d62342129c0af0145003e00786728493003c2b14245801e136a11ac00f2571062600781888423003c192420f801e1a52105c00f174108160078b1e814b003c05241fd801e1bda0e7c00f17a5071e0078e96834b003c7b4419b801e1bf20acc00f28e504de007813682ab003ca134147801e1d1a0a1c00f1075046e007930681c7003c3de40a3801e084204dc22b158d025600880050181014e83282831f7101460178105111d003e007814708e5003e0a3800e807b1b2c974400f81c6028c0e7800f083a1104789803d006e512c44089070c02026c08d809500a6014431f873b1f3e3a3c9748df8823700f401b80e32896220c487873d1bd61bbc02840958a32028c0e7800f083a1104789803d006e038ca258881120e026c04a811b00a2050c0b8819111ba10947694051801e1074051844100a200f401b80e3289621fc3eb86010a9a190416386cb0de224a20a1c03d0c02003c20e87310c7e4dcc26f8df31d164ba47c7411b8146104c01e803701c6512c441890f110e201c43e88af0c02025403481428147014401e803701c6512c43f87d71106243c443880710fa22bc300854d012a01a4007841d0146046c7b786cb0c821cc439d873d1ec23b2c0c8937309be3d6c0a1c12d0dde4b3421782492752262c10a855702aa378208dc051007a00dc071944b10fe229c443880710fa1f4c2a6809b012a1b4c13884111cce11a4200849d000203ec0b88c908147026c1358a310129026e01e80370136051ca2580e28137051c43f87d700a200f4071854d0c0235da029c03d0c024f444438883100e243c08d405180a200f41f3800f083a16ac2d780530136028c7b9853b0a86137c0b88274814700f4007841d0b5616bc12981430a76150c26f817102b2066c0d280a315ee37ca0d2c095001e10743dc85ab0b62021c1489541095d066e01e8af71da5028e01e803502b216ac2d785430a76003c20e84df02e2028c071860127520fbc40d8b5103a20ca477b40a3812a16ac2d7853b0076082c3da860d0145056604a85ab0b5e14ec01d820b0f6a11cc708860d0522028e4bd80a2828707f4105819704a637e4102820f0f460254007841d0f6a00ec0a189690c560af45794143812a082c3da951f01470d141a9409b80a60144051809b1c65028e2358094813700f401b805300a2025403485ab0b5a11ac6b880a307d621f444388830246201c487811b1f0a2b8c04d8eb10de216945c282c728fa344208dc03d006e0f9c007841d0b5616b425892cd049213b425b40a38c0e00f204dc03d15c62374758405381360dcc04d81710e6200f40298af7007a05647144053812a026c3da87510a6e1d3c0b887310b6216bca6b8051007a0f5c10585ad01462b8c26b84d50686049401286e90be61624218819b1392388c714811b1c0e389c12982390662014c6e28d2f006a050a0cdc2c70079050e04e87d8814700f4007841d0b5616b47168607127600dc3bd84751035026e398803d001e10742d585af0f6a026c3a787510a7a137c05181431c5238b40acc2530dde371401a9318828700f404a820b0f6a0b1c3778ed326c6522c1a240a38522025204dc0950f6a028c3a682930135028e1a48731007a16ac3a580e308e61534300803707e221fc3eb93530c820d9c05183031989028e028809500d20c0c3e58ad92a02321a04dc7b50e9a014404a8f7301221ee4107836702860b7417686dd1b91014601e80950b5e1ed42d6851902b2026c27a819b034a028c0e382350e621d4414980511466137437482c680a3066c28c8159013613d40d280a3038e014411ac03d012a146410585ab0b5e07f42d6934b0cf6065c149889909ba049457a41c7807a094c04a87b9041e16ac2d78dc5023600d437893190e62146c39f8e11092e0a4c2c48c9704b6381c12282dd18c9028e01e83e70a3213b405141a582b2026c27a8f7102b2026c01e8ae31d5638a437888dd0a3e0b1a0cdc0e302b2026c27b84f5007a11cc9e88887110621fc403890f0fae066c0d2847301c614643da874d007a0f9c01b86010a3216ac2d085ad0b621cec16394db08321bb437481c709da35bc5358d291a8e3504248881a838f00f401b85af0b5a2b8c26e81250b2a053474e81d1065628da0d2cdf315c6536c6e7419b807a11cc07181590c02026c28c85ab0f6a1d34129934b06210566007841d02b2066c7a0844f1bc9066e9c3809482b3051c04a938701c6104401e8601006a0fc443f87d7274e3b24441890f29b635620a3cf290129026e2d785ab013619ec0a3809503fa082c28c819705261ee410785af092e2ec42c48cc105d211b20a3c17101c611cc01e86010a9a4f441f789d510f9)) (q (ReplayFast.packedGroup 6 0x141403b405180a215f405ac8ab25a101de154831d027d014e2ca861880a3035c2be86e101ae0ab41418961059e0144a7192d080a3035c156866f12c20b3c12c825701424d5405a92d105061914140850d048608f408e93fb242212942238bbd0f42014403b82bd214a4284366817d15d50146a7f84e10972014415e90a300a62a5205ad2d101ae0ab4141866f050209ac08e8a8501f6191405a82bd212e0b3484c466f81ae15f437080d7055a2584167825904ae028414192d1023208ac3af42ad81ae15f437082ac8b2b113c0d542ad8afa106c968823b04ae15f406b82810506096412a8f450e0a0ab416780a101a64d5416783cd012619bc22585948cdf024c9aa8595022a113c09b85ad89de14ba2cac0fb106223949d08bbd198e2bac64c834d0b290ab62be82ad08374f5496842ad859e096412b80a116121d7a06bc57d04760ab4a2a82dd05b2256c455820103f2081c05680f3116616b418e83970f5618d420580d7051a022c17cc9bd032d035e15694550afa0b7407982d9015a16b410088b30476256c18e83970f5618d420582f90dca5254253844d0eee081c06b841b052a0dc41b7813f132a13144d583ab246e34043b08b4e855b0be406b823b047a0a0414182550cde1a0c9df81f901de105415686b10d321a52358c9b705f654d456c46958e3e1d3a341c259059e095c2d6802501420a0412a857d079a19fe108832c8cdf0a0c06b855085f315f411d85d105020be43378673a7aa285a337c25901ae16c4968823d0ece0a0c4c2811c81af08ec2be80d70a4a0b744ad866f0c31035e7a2823b04b2095c2d6870527aa4ac406b866f83f211640d5441b8afa106a335c4552026453c8fa82512409192687f901302f2482a323ca41074e295220dc2dd12b607e4a3d439987321dd420d4645a0460af47dc4619807e4bc22dbc5b72139146e28d879a8bef419415e915a854702a429c82a28bc30be42e8c2dd12b6080416c85b111660c74a4a45cf973a519a2e4c587284916de0838103203116c63088b5e8b5f18c45a345a5866e1b82050c0a10b4a1c122d6c5ab0e09143628682bb05724252157c51d0d490ab615782ad057241c22d5c1570b4b06cc2b545a182fa05dc89a433d8486001c0cd833d001e17e2286d089057a47ba029c05302ee414a157d089055e45e2028c0512481125e24b82fd0a1916568f3900523da47bc8f291e31b7a2a6203bc077247502d6811924123de487430080b5221d143628682e706aa31222c5c1b3014515f637981ee8ad70a8420dc23d08350bd617a8b0c8a371eac3a743ab8756146c5a143ab875a0eac5ad456781d6159c00e45558aaa0eb41d58b668acf1adc9e781b102aa210a2b1c1f9035509d613a892684a3042413782508a4b03ac292455599b20ec45a242f788d20bda17cc7b30e9e07ba17bc555112222343f188a925ca0bdc17c849c8aaf016c5de8abc85eb0bd417b8a448a9b32fc17d8a588a972ef4909453f8e0634ba297c98f1a05149646a895905b9147638f814284a3012401880730fca1fbc413888704a2173c493451b8762332a28ac6011705062e0c581850145143e024861d1b1513fe36b84fe831b061c0c680a28a1b31741738cea89ff193c30481550bf113f64a580a289f712ac6ba875889ef12ac34f869911ea10b227ac7670f31136e0f6841089b328ec531834f1489135e50f8a1b069e28b225fc1b90ad912ee32789ac88eb11d451044b983da15a225bc7b30dc512d601988050ff2537a24bc85b10ee1f72249c3e3068a189432d447588ea3032248c7b10add122e3c482c518d511d62498c1488e715242e885d31b724a6425c446d911222bc5f28011097511ae6568ad3154a17b434082350a86530432d4441869e2b62212cfad0e4e10742fc441f80c20ef220ec6b1118110669f4848b0c4a197a208c67f0861101e2b3857e87230e4415443fd8cd2101a1f7c9b102850fa60f6856e87cf180c3c4858b10290d8695d82ea852f0f2414b80e286270f64189435f825a074c019884b0ffa05321a9c6671b710c96019856b031d0c4e3778603013a00cc33384b486233064608851b18290ba62bd857516a50b960db82d5836600aa155c3c90f621e641de40b582ee09e405a427f805a0aaa138c1f92809093e1e58161014508de32c93a283e708bc07580a283834de433c845e81430a7c0db9417256101d609586f10c0e4b3c57a887d110e220c0918889100e243c5c2831513062344a69870f02a6068ca0982150f7e219c1bf81f30142107a027c607006a1bc41ec812b259e237412d887d1106085498c81c10246243c5c283150e1e054c3ae87bf0f2220fc48d8237009e207a028d10f243e408c03a87ef110e09fc01781771f16487402894f9247501d6025827f00e90146309805120460fdc27084e5246a48fc37782d5214e093c402891d04e10b5602890230c260fdc27092350dde139491f843f244e3494457891504e337ac7949240849f00cc0e992cc80a3093c3fe88010ffe22bc3fa87e729fe13842729235247e04b437784bf097a34942a384f3244e10cc21f9231214e041402882732316456c34180b316da510ca3682a6849f00bc0bb94ff09c2052c096923480eb05dc017807480ef2e7c135827124823ca4147902323de01dc417882d0fda217439f831080ef2e7c13582712482) (q (ReplayFast.packedGroup 6 0xef42a8c771073514be24a855089ef0ca438284d3932a04fa24acf2900a50bf6419858a80a7154c02984d305fa15f21f2c4950a790bf6269852f051a17241f2871d09ed0b9e52882fd05ce3162158d17b0562482a2d6c777172906de194839b036e06cc38245a18d461a6c37a416f803e05ba2cfc1fd26c910a6214883080a7014caac452f80a65564269855101a614ba2c8c1fb041a04622bec1ef2a8d154e0298b908a5f014402984d309561b9c08e81b128d61a8435682e107791356065859084f309e41368fe289a7014c5d540d789a6035c5a444d385fa0b9c5954251a11e0af49054079822a0434051405380f209449e7805305e9132637a80e284cf0174133425180a601e412884c90dcd0e2611780eb079a0e2437480a301a2020436a44cb8d6e0f3438f80e284a301440298a050032055c1dc82510b61132617a84ab176d0cee19d80e280f32edc029c07927460144194807900a64efc965805d01de081c1008705027e014c03c92cb04b21adc1e683ef83fa26b2167c36f04e108f633a808b8ee217e2029c079106a014a03bc8a50e5217e2029c051047a0a0c03c86b70076256c01292bb040e07e4010827b27165154167828d065204fc045819700ee014c9d140bd948a136476f8a5e80a7014434288b3148e0edc1f789ad0c6a141c372853b091e1324028839d00a62d545a18b5325ea2d6a029c051073a009c02982fb1996332466187bf0179022e11e828300f21adc01d895b00424e2c045441b99261c6c66f43ef89a2132c29d42cf8d6e0f34a1286110cf21c7c071838b17360a041f2423d80f24e8c308805100f21adc1e6832b052a0964167801d047a0fbc224844d03fa13bc2a643efa77201e211ec0790d6e551a110c22113dd077e0fe84ee80f301e42be867282f716847ed817b208d02d69a48faf02f63f0203cc41b079a0144194823d047615f4195807907720eec9aa81df050609ec4ad82dd1156154c2e7802503f2081c5dc813f0116065c6e3954b01c607f405a41df80a20cac14a80790afa106c0ef852e8533165c23141df847a09641e683ee83bb077415e864883bb4d247db40b58a0e1dac26a40798afa01e414180b480f30144195857d052a096412b82cf05324b4411e832900f244fc08c86d529c608cc1de82a1053e17e4382813f0996134c2cf4079847a0ca47a281df03ba1c141de844f054219b499185f9027e132c03c4299a5a201441958295059e095c12c823d0afa0ca41e68299227e1b54a7183bd05420a7c267c5f90e0a07f409f429980a20cac14a82cf04ae096411e857d04760ca420d83cd1e8a1c142c882990eaa077426785ad026e132c270811526f2116a2d6c4ef027e1496225866c899f01440ee832b0eaa0b3c19494ff099e24bc29e44cf879a205c051813f022a1414267845b28da2db20eec38903b90a66167805106520f34297852504664c8c09b82988a4b1494277899509e107760ee83bc80f317d40ef84430b3e0ef403c86f28a4b0f3422580d3036219b41de813f0542149220dc57d08364b442f0823b0afa174402885b104b20ee442186190f2e19142d645e180760a0c14685e08deb1cac39385f88dd30f3414f83891066028a0dcc1ed037215ba335c051073a5114359866b0dd2088434482fd13191bce15085f88dd35064a2244e9889e13a236fc6df193216e466346df85fa145464346bf91660b6235dc6790bf1044645587ad0f6601f404180eb079a2e7408886fb11e604dc38046b3998a0bf468b466b9a3e0bf4665416f804a05ba322c449023918661e6869b0d4614960fe85f88a2b1da4a67450d8f2a038a20ac74901c50d9ea4e8ad2811300ec120808912b60b74010939085774dec1b3938480a7299452f940b14b90146028805304a313ec17a40a184fa1452029cbb700a31914aac852500a62584028828f0a1a1914050865903de0a14794823b2576256c0fc80ad02ca105435840538c8a556415d864500a2028432c81ef051e0a14794823b05864aec30c895b03f209c40b2805303561ac422a914523ce401412891e085770aec3228051014219640f7828f0a4a0a14794823b2ab20b0c95d861912b607e4103936902ca06ac02986b10cd5191605080510cb207bc2928dba8bef1d9c3cd40a181424b422d5c6bb118e1e1c15440a1975603ec2928051051e0a147948637047a09ac161945511562e8c07587b30d4e1eb40f786bf0d76231c03087510a3202842a98e471d72143408e836927f6484424785090b5619142fb86b325ca20bc3f6827300922f8482946b3a43e0af484c45ab857624ac5d686b2814303ac050856b063e07fc38080230a0a1022292c051050a149436f86d70c9e556411d92cb2576256c05685aa8dbf4b44292c52500a20a14794823d023a1b742ca866f91562eaa2cac0611785149602885250b2a0a1436b864f0cde5562292c0511e52149436e81210d071b5c14784bb03360cb2099c3310265149602882850a4a2eaa090c1fb041a0482157c6a500c20aba337c23b173a4b2c2d5895a8b2b0144142823b047a28d42e886191786167423b449789ca1182171cb49074a32aa06bc2e3165d0146028955900a22eac25580d686d344fc73b42cd94ce150a156c4972845035e02880d682fb2a2c0a640d797560da40f786e480a3014406b857d0dc101de206840b0bda) (ReplayFast.packedGroup 6 0x4ed441e86ff0caa07b443480e28ac34d6c73993f48abb306423d8bde8a5f12ac29744e7863621a2087c117021e028a1efc4e702d612ac1ef44e78cb213ea1efc5870dc901de03b80e282d705ac2a9802306de2e021a3c4ab07bd05ae0b5828f09f50b961a38ab482d705ac25582e489ab0f1c0a981a309aa1c643ae838085cb1b9c172811d0692008c27d8371099e034c22c94c105cd0e4626782e6868f2ab455d952f15010b9e58b8c1b182a54bc5fd42e5851a13ea132caaf17be540460a40e981520e42067c3cb0d3226b437a819b068d032606480cf0055015e32686530e460f2c01186dd0dae003c02b811d08ae116406980e911ea0b940fe82e70e96139c60740578e460f2c00786d70dba1934329947911ea107c0cd815700ae4f3c132956313390f7e35083de8aa709ac27d454d80461252145c76f279e1adc980899b27724a2420f828a8a5f008c06386e486970d5c1a58aa88a5b0ea45f6450f964a0ebc62344f7963a0ebc61a44d58f921f0c62344d398360ebc58b44d19cd24ba2267c0230a3252fc24a44c5955e55b460a435d907230241a58bea811f0f24047435986b230241ab8ab886b30d641ae8aac870f252c1c3449593c23062249cb7f152e0d345bd449197f63b7c60a42fda91a30ba174c5ff07c90b9630486dd271618a42b340398072558c17e802a85830b041748b5b0aee34520c6cbbb176a15ec585408f811e0b940c6446b84061242220c7290c69107e38f82968837486c8d88e192219101680a8fcb1c323fd21fdc13709d90e6e1de831707350f9613b850e870f0b941de42f78862158423242f58a42296a027c921009d0b9e1e585f90dea066c612416d8e5a05b41a283270c3d0b8690e910f11ba46ca15ec40908161794a9142b18a5652e213dc55d09d9097e12f802a82cb2e9c15241118222332c1d38ca482230eb41cf8cb0816b02d45768441159102d6a9a834d06b6326a029c3b902ad008e011816480a31bd49fb402380460bd4029864f02220f3405a86d70c12014414286bf04f64aec96582a1053e0e1c10380f3099d0abe35083bc855b150c2cd833e8557081c95b82dc847f02bc11f428b85522e6c3148ba6816b02d401182f484a31384a7f4205879a0b7416c823501de2ee20eec45f08ca16145b640b5816a05960118a16816b014c79481112806014c14780b50222014c32c81ef04e20a1416e40b580a6196405a811100a20a1495d827b040e03bc07984f6816b014c088820500a60a3c0b280b503b9082629581df0e5d08160cc8289257607e41038ef483bb008c56c82fb13e10596028802300a619640f781111e8a0b0c327832b050a00fc44592bb28aa09ec4ad92cb06520edc10382cf07f605949aa813f09a6077422594ff098a19ec358914923f247dc17b91fe83bb008c0f78f4500a2222c5bc854c816b02d40ee419f802e4d6a0bdc1fb0412064a088d559004704440118bb6822304442974143815e0aa2088c023262e014a074c64d052e050c1de40b5816a0af40bd40d781a2032c43240238046154c06b80e927f5035e0118051065600fc26a402380a6154c011860901ae0a2c15885951155035e06b8053004618242a980510b220ac44cd86a50f2a0694157820481af014c01186090aa6014415883cd01d6266c3528795034a007406b828b0221035e011805100a618242a982b113361a941e68795034a0abc2a9802300a60144304865b15f211443ca81210409008e0298f29033e008c06b805300a2047425284a9056203aca71865706560a144558ba30f661eb4463841f053e0e1c3a887010a7a138426384df1281067e0298f2903de008c06b855300a6014408e86d50952150c33d832b0c1a0a14128849311560ab2011c0531e52067c28c80cb01a6034406b855300a618dc028839d06561834142832905c21d145fc82ab01d622aca9e86a70f5a231c03087010962008c247844f095210e49ec8509288a1acc3358edf198e54b4a48868911c622f420d402381d61cdc336932300460f92155c0d305ce112c08a810d089e1294254846b055614f42f084ef083e261c42a85ad09b90b9e09081b10bc21eb4559841e85c3067c06b82d38a86253c2a0419f833e014c028832b050a0ac445587b30ea10ac62a98baa833f07bc06b855300a60144195860d050a22ac06580d100a617ec32d82a70c4a24f415682b10cf60b4c254840481af014c79480d701a6154c115811901d303ac5d540d780a63ca402880530aa60b9c0cf80d70b22178420f87ad023a129489f86d50e42195c328828505c22e8c14f88c7070e1344380850501d21c12170c7ad00a21b0c33e82e085cf173c0cfc0d7092a0474254858a81af014c79485c90a32154c06880cb102e014c02885d10a5a14a42fa844f055601e42f08e43033e02dc0298051073a0a1413d80d705ce086c6a545f58b92174429480d100a6195c949852d00a204840d885e1083e1eb40658285065201841cd8aa528aa231c3f089a88bc3195c3a28651028608d41de87710eea1d022e8c1ef0aa6014c142866e8b9317242e7c72100a20cac3a845c98aa6162c25493231755162e0f7855300a20e7490186b3288a2eac455825504861b7a08dc3c901c6022e08d808a8afb26b411e88a48aa712ac029865903de0a1445580510a5e0ca479481b10dc6034ca3584bb0d42))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c36e863700ae222c22c8981014e172c2e2821303ee07ec28c8023019e066c2a884ab97be1d7c60c89b917f50d1612484ad095603bc12486090dae1b7418bc93307961a8434c83ad09921bd40cd83170ef20d142c2859a895b182436b80570d32107c2a644ab84921b7425682490dba03bc02b84590d2e172a1f1c9490f31092625580ee839f141c12440ef839e0a5401180ef00ae0d8410383e306963f745c044c1898227a231ec78b0f1a483a260d537143d0a8631e8aae840b2c5c1d48bee839f03bc0e783e3040e4aec32c869c839f03bc0e78659079a1a720e7c0ef00ae073c36d8659009a0a8410282ea854303bc0e786db0cb201343a282970541073e07784c10dae196402b81cf0e8a0a5c2a6c6bf05d5130607780570cb24c0417542a1a636006c33f42798a52077ca2d41519f620b147d940ef81de008c0a840ef84f203bc36e82a1095b18bc02b82e780462882150c0ef00461b5c02b8a2105424b2c5e682ef17f50a86304946b10865154150847505ce4c5a17acfdd052a015c3178023141d03be0778279852a3f7413c40ef8a9a0bd424780ef08630e741c6c023092103be1c6802301de0bd4247854d0d8a10c42a18a4b05cd11ee4f48a2d145211ec50d443180464034905908f23d2040c25685f5086a481a077c2f5071a015c362804d0a8a150c5d486ab200e404c7db8b81006a0bac1b0950709462e6c077863f098210c217ac38d0c6e015c3178023145a27a451484650ae60bd438b8719144a292c50d438da62e15341c686b10a86292c011848f05cd1ac6362900d23e2482c01880230d611ace081829a8d6310e4a8391f8888311044d646478dea26921d6c9330d321a221adca1f145a0d6c4f4438f8c8e0eb452a839f14850a8615084c90dea0e3c1a042f385e60ef2357c6051b664cb22a6c519009a0a5432c854c8d3b015c175463fa28e09bc80445cd8d6e256a20cd37b083106665708426809b1a3434e87550d3a015c026863f06d61b742e681f903324ac4175469d809a1a74353c0c7148d1a7602680570c7e182436e937b0b9a1a5e0fc83608c7f18fc346c0230f510d761ae89e486070c0c5fd463f809a12ae253838d818e1b8a1acd37902aa4d52031cbbd00c50b562078737290d09e60118b80833319e4255404d8332013202fc023181d013602f804d0ea9017e0118b8100be073c026802306b218fc90441cf809a008c02f82d512da4d040e7834b00ae09e216ac05f00ae008c2a782798d56403202fc04d00461d5424a404d809a0e3434e404d8d1a013434e86090046015c36e86d704f2193425586970be619dc007883105aa1c8402f469d8d3a1a9c306865d0c5204d2353c9110d3b1a3401186c500ae1aac8238b9f20563f543028279095619943478e65121509e6306868d0046015c355900d26f609e45c046978d5611d481d45678a92159a346c023098a125439087508c5f4d0c4e1438d8c120e32031ca4b0812018c31783448a2718a428946898dea0d02006c00d15e919160188070871b19841a8864485bf080416f41bd871a06f22e9c7110ba61c2a2afc57914e10e560758bae85ab1ae4242429f872a0e5c14f82d48823119422f855f082117262f985c88cfb075483046738b2e1192337cd091a1e15d4683466b814621621d7cbff075e2c6a1e8c1d703a2446209ac05705da031c45540a3826a028a171c3d105c625721b0c361122118fe5c08c190c7e305a32dc0c727aa0bb2324c3cb0e46003a322c71f0ea1187e50884c489930f2c2644619a45a42fc0e8912c892743240e8913286970d2c24941c18bda179c0e045f58f1e075c59b43518bda179c32e434b86962f741a88aac8113022417643038606305a2f0c7ab0e99162e01d80c7146651e42c5895305d9174689590bd03a248aa2e7c1bb086117262f486a489a7134c5fd45ad918e0b7216dd4cd00b2532c07582da8b4312942d145958b421646030850c8b17015c0484567909220dc724403d8bfa00f21c2c049070915861b187348a23015c2ca425b806e096a241c0230f3d0f4e01192d2861f008c187430d80460c321abc77107a507ce1e681f282cf059c24142c98eca0b220bfc35702fd0f1e018851087030f1c1c04423878a108a107c3cd041d15760d9887285730ae446b415b878a056a063c023018d154e1bd86ae8a1f143c60444f789ee3002191c323072d153e1ac89c6838317cc0e042f785ee117a297cdd50d1913ee80f827d247912b625692ff241504e628c895e814704e4051418d831a2ed45ed8ba4899f063ca1592ec895b47c4847920b23f2181401a868f2856063a255c54f0ea10f7e5858bbb075e2e921b6c0490c3a0db21e9c31f07290e4610c839085370b1414d43918f860f4a1a3c1fd097109ee13d84f085a7205c282806682d730645fd834f17bd015e255816b09f6015c043827127410a2e34e86970ece229202bc3470aa6008c16988712716225c02b828b04aa2662145c02305a621c402b88970c560e4202bc4ab05a64e2c35b9301179e1b9402b828a85cf2abc2ae8c1485a7008c173894f17fe008c173894f07be133c0b5852f297e0b4c255823327a61584256862b185a18dc5588be3132e01a408e80c710410b9e1ef802302a20f7c267852f00460b9c25580d31e520472256c3cb046652fc2568a4b0e5a4b5c2938f010c52) (ReplayFast.packedGroup 6 0xa040a140b190f6083c058919c841f1b4c49640d791ca121406b830f006e181c2d5408f8046023c58a40cb821a00e4065802b05a645da0a1c0570285057601c811d09520cac1b48023091e44fc140834900ae0dc41938495018e22ac07f815c840b14b460541bd804600e402b944e8327008c1788b0f07422f220c4c1d1216506162ef85d50d25058633383d282bb008c23c8bfa8287008c0638bff185622ac1788bd08217008c18140e782ba065a058d26d24d60db48b440a5863a1572051c0570cb5023e35e8b22807300e402f40899e364b22043c44512b220c2032c0650055020699082fd186d01ee2a685168073021c03d8039010225da043c18501a600e60c9822f011e02241e58161014a02c403d8081010e042c089802b0072028c25680e703220fea073c3430cfa039a058c089045e4a52044c08f0162042c043808100f608bc04480a9007220cc0a18f7a811302c402b80870111061e303815f8bfe180c92e413d81ae04f4a9887a50c0a490209ecfdf20423fac811861d0c85035e06b921c82774ab41ab40d7a43640548a8836d230102c604780b1045e035c0ca40ff8ebe4d9c17340d78196034441940b1811e035c117836f0b6e0dbc02b85370a56023c01f82410bca17a439783f3011e00fc12085e9021a14ac0c98189089e13bc09d84dd018e101a057c031296a1912047c08f040e02bc07f80eb05b5023e04780af045e02c40b0819681634fe40438081015e023c0af80b1032608bc02b8241065a13b42f48197027a2b5c0b1827b0cd60bb2047c05727f2021c0c38081016202bc117808f0796239c1968319037a031c13082ec811f015c29b93f9010e020403d808f030e050c50941f383e6134c5ad83a7167107ce1028c1a81cf0cfc1a18631276902c60c280870162064c117820f0796058412781f3021e397c0738a310ce6117c20889710735083e1b28299041e11340c984f0853302bc1178a3e841f061404380810162064c117805705e6043c176820f10660e24059829907790d960c280870162015c0c385ec85e70f241794185815e11fa058d13f0102021c50280af227e07fc1178197032614ac7cc84a50162020403d83868163165c05840af8dfe061405781f3010e0b6e02b82ec815f1bfc0c9819109da04ec47080af010e015c1b2808985b602221f9c3cd05d90ce63039544816313bc231813b0162159420b42f38f620bca0c9c193010e02041f98240837b0f2c12780a30379064e381822f067214940c94703845e0ce436a8192837b02bc0de4569a9664d5415487730ad10d5e1ab85f88b6f015c98782ec8707015c1c1433986de015c2db81910e06112c19c93a08e0716dc0c886ff86de015c19c93f88b6f08bc2db93eb1fe604622f6c1f305d916de0438b9e8287021ca65936f05b607cc2f6814284431b1c9ba41b5836a088210ec1b50dfe087452740f1840e04fc07845878b0e29e227dc5b709f51bfe0da822115b91bf65268a4f0aea295237bc97d186d056e0ad89fc8de7430c89881d124611ba601a8fae8d37008c83c42258d3601da110c22504410b665178a1f14520f5450e4267a77e099c16c415b9436289c5148a2502b628b236fd01903a23ef2361c1910b151ae61eb83d92485014602882528cfb1ecc95845ab908a0fc2273c60109cd166e071863503d915ae08190588aab11ac2cd4051867a01421b6c26f06d9107e329841e89cf00c413a42b5856a0a721aac36309cd00e61e4803885930d5416442d3802e0b4a0bfc21902fd0db6366836c864316ac19043998ad60e62050c03101410ebe18f829e872330bc58d8c2717fe0ebc2bc8390875f15541d745b7a66609f42db867d214911de23b8bc28d6317140eb81d520a1186616e86bf04024d9a2f7caf90b920072014c0290c31171687b91eb03a64222235c109020e3f0a211c0c70d7e28d206ec0dd0845097637a825c841b08343dd8830868f17bc235834687bb48ac39d922e80bb4a1c594805c81eb12241ee80f480531714014469d85262dd42c542d790820b5c10085508d2f0744860468980364c2233fc6011bf910a601580f108510a2614481e488171cdc07980f70815161642093f30b0918fe0818fd0870b181c1c245c583aa075c82c45b783a6075c88645858b820b5a27dc4fb266609f42c2459ba17e040c81e451d9fae040c82f448d8f1a2d6a1e3c00b078d0b4612c82d10a39121e39d8708890b435c880910d1f96198c86940f5890e121407a87d484c708040fc81e084c31704958405d87ba0984131805d0919161e2bd8a7e81e303c44b74585a26e0e4e0e890cc85bf0d5c1c988c705bd15363d587b30f6e01da273c3650b15134e1d283b1196112b600d802515fa09021efc01f02ad06361ef818c869f301461f834f17cd0eb601b80311f95029e053827125760eae02b831a868b16dc08381091f710c6e0118988862f2f2c1a78bc684a71bd49f440ef97c630b41a78bfe815b02b412940cf81aa033441940a781de029c0678587148d033e0538295019d09262c78540819f092406780ef0d3e129c49983ad09ce0c5a17ad2d5211d033e06780a701de129c17a40cf814e0a5406742e78756134a067d3bb0491029e0538249068a193c32c86090d3226b405a831b0d11029e12486dd00ae029c31782e6814f0d143278249135a03bca7d86590c12)) (q (ReplayFast.packedGroup 6 0x255211dc6510cae17da111c28f01d1087e0318f0083b35384a158e00836f400c3c58ff4836700dc30383f8835707a40f38b16822b069401d829115bd03ce3658ec681cf008c51083011701039614082ba8137026c06386be8137184404d803b0086039419583290772029c2d882d681cb026c11d804300760394053891081cb1844193802705bd026e3088a050b0a03944638247063e0ee404d832c81cb18442c283cd12b60b740d980e5040e52542d8813f07de256c308858501ca06cc16e8207140a03cc09f94950b6219e41c583b706560e7412e81f90c9e0a543728a470962184426581b3292a113421b868927b2039c28c8023162e06ac593816b022906ae6208c05069e1bda079c6110b0a19e44ad81b3292a16c416e820703f2008404d829f073213fc3d582950c6a102c17c868881b318449dd803f01b20904421867901521db41dc81a90596222c22c832101e506a612b8259075e17e206cc03f277618441238f4501b2015c222888b08a21164a1c8bcf01e60a0c12c8255135a1e1c42192b1059e0762079c6bf12b60b741db856281b318441238f45007e4eec352845115aa2be42f785c916be19dc4cd848908b2036410081f90b8203cc420888b07d206ac0db828304aa0e74167824f0782008c10f8c4514562adc6108bf517d230e43e1822302a616a41a681a91125087e01183c1060e27a45118a1b144e130450e8153043e16a40d48972849f2fec52282ff198d091e35b8bc284832ddc22c80c7007e3d149588261111607e41dd81aa82fb1bc4095817c838f15cc1438069069200e41b1805f0b32163c2cb8023092a00e428480570046031c17288ab038e1aa42de88e3101a52140a98bc717ba0bc45f4422fa62606f2113c58b0239083e01c858a83771e2c84b41a580720a442c541958c0621344278123120e178c48a868b0c721c220c6c0910099055e02b8a14811b162c01c808c81d30a1414880a6804f19e404d8a050032055c0c6861127762e7c5188327140a00641e6805701d24ee402b86b703761a141a483cd0c6e107c32f8a73116e0aac0d294af28da0b7430c875706ee03640fc8263032a009c09d80230721009e4f982b1004e056e0118474804f008c113815b004e0d1454784f711a6143a0c6c09b1222026c502801902ae0c9c3088b5f292a28c49dd913e8137083c146828f079a026c147818c841f0a341478611079a00fc421832701360434049880f0f0e10b42d841d98046090c18d8c1517be3064557848908ea533a0c6c18d03b24b441b8836f0046125408683490d5a1a8460a8bfb1442306ca978eb7162e15142a185991e86083c2aa41d98d4e4b420c6c36f1d05043607483cd063503a607486dd122203a436e860905120dc42fd89b303b225e431280e30eda108a085c01b00420232074c0e91d060dbc51840f980aa03e2074c4510216043496886d901d206344308449089a1a6434f81df0bf2096418d418d81d2042c28c848f069210c422681e925a21a84074848f0692089c27d818c844f008c11740e981d24b4209dc5330a6a0dda086c10b02761b64113836f06e2112407488610a86113408681df088103c610080f0844f0cac120813b0db2042c2248327089a07a435086990946091c02f8a05002e184429581df057a17e431a822705d5091e502801b064e18441a48685048e1d2420a8757049e008c17586bf03760e42127c27916e20af42cd424786ee05b42a1424181d204ee085891106de04ec257844d086e11240868b29146904ee08585c30656184419384770276186451a413b8c222be42d8813b084508be5828b06844f1eac2d782dd0d7e08041cb410b88921134278805e81d31b645234079891e06f402b84a9065601e419380e9044a042c011822e81d306f403c80e904560e0a074c4a9037a00e402b80230216266203cc241037a23ac03c93150bce015c05180e9044d09060de803906ed08be01c8b7f17162a5c5838b87060a0e845be913f2929089e063833b1425057e0af924f223a470c8c983db0ce2154a112c59d0f41083e2ba8c12840b1a0415341e783ce30ec24941e7a21242840e99236838f008c602933f187906f6147809a82871d342f089a70f35034e06981428327125c22f414384564f840f0413d8f2a089208acc151fde2fea086c371059a2182072c025063a055a064c0230191032e60c8bdf17f616e455740c98072015c5ef8c19182a2abc28a8c16816330dc2bc8c4081370a040ae80b10c220d8c1b8832b064e144422881430136115c45581b10a7202dc02b84450b46116427885190196015c0de894f0191035e1bf8c128197089c57c83e88193023c10a802301922cfc17187c503262f2c5ee8bed17fa300c07282c88193008c06480cb0da6310c61e84711871032e90d9021070a4562064d22f242e4554273901881630574140826b06560d8c1b88327019606c4336810d0286035c05881e7038e138c09f80c8816306f40638023036214e4151805701f610fc04785a31586115408a88e522d607540584115842a2f546038be918862fd462284d51841035e04d81b10a720a8c02b8023037a023c56180d712ba064c10240d78046015c07d88e501ae04f45ea8be91886091c2dc410d850203ac455953d0f5a0c22065c37102ba00fc140814308960454086844f09e213bc09b80ca8287) (q (ReplayFast.packedGroup 6 0x1ac42e2909103a243ea0a3c54d0e3e150a09fc0eb0b59042e02b802313d503c601c822681df5154319946c81d318340f240b18c020f1ca9840778c0a1342033c0571441014611a81470099004e2c5803905d6162c01c803b0026042c2e68910808f088c3734041a18a14148644025820a0ba2007c2a7001d00661248542801f039432c86090dae1b7402b800f0082006400f80250d4212ec214935b0446115c21e834700a2008c23a8b170162011a028c01f003206b44ba8ee327be07ec1058542808303a400786590c9e182436b86dd01ca015c34c86a1097601442a2853b02c6010403b801715e20934949845d13e6136c0774051844610f402b80e507ea1a6400786590dba019c2a18051102e01dc126815a80cf039432786d70dba14ac4198f2906de066403b8271050a019a074c22308ae03a49ef8f2906de4dda074c64f0102003c111843d01d2015c0ad80518dba008c02840e98dae1b740728b3510620664282820103f2360c277407780ee115c1114077810201dc32786090bf21b5c36e80e9098601ec206822307ea10f4a5e897481d301dc32786090bf2003c32c86d701ca150c11493df12ea080c1fa81de80ef039403b80f101d2138411140e98c9e18242fc800f0cb21b5c07280e90a86053c3db87270df2082435083f500560e1c09f414f8c9e182436b811b077a0dbc2868f2902f503a632786090dae03a2078c0770c9e182400786590dae039429d80e98082046c15740778c9e18242fc800f0cb21b5c072807703da03a429d804101df13342bf856c81d3182432781ed0bf2131c25f83f5044501de03b864f001e196430480570bf21b5c36e80e501d213841fa843d00462c5c0148475041a20c40cd80f081d317e439280e90a86130c27740e98a56077c20781f080ef193c304800f01ca196436b853b0082046c3508076810353fc1114077801e039428c86090dba1a1402b8023162e020416c8555172e0fdc074400f8c9e182436b86dd00ae172c0fa81f901de003c1ac8158801f1b74a1c85cb03ee07e40fd865901ca08c400785410c9e1b5c02b883100ee2bc425d840d041501de36e86d70b9607e4418860903ea193c1f481f703f619640728231001e150414580770c1219d411e87790416067c30740ef8dba172c0fd800f0cb2193c11894390dae03942a0828b0c1215f41de40778d3201da007c6a101de12ec00786590c9e0e7436e804701ca172c0fd94390462146430486d70c6e015c1de811b0e2606bc0aa8023029d0556794846a829f28b44f485bf143d03be36e85cb03f61a0a007c6590dba172c007814f01ca07d410994390dae18dc25d872702aa03ba0a7c64f029e039429386dd0b9607ec0fc81f52872182436b86770bf24c2c0cd86a1077a15444b88b6d05aa51b20a7c00f0dba172c0fd86090dae053c34c84bb0dea065c0d7c45703bd065e36e82310cb2117479480230c5601441479342829f1b742e587ab03ea15bc10994390462039428c86590c1218dc350839d0e26015c34c86f5136e4d1443c89ff14aa15e4526400f8c12193c36e85cb03f6003c2fc85f30c121b742e581f704ba039436b864f0236084ca1c86590c6e03be28c80230955014636b814f00ae114c22b828f008e0144077847b1e5218ac31740efa87218ac58b908b03a643e2028c0e508a6193c36b814f0c1201442a185cb03ee1a6412e4051a5ae0cf4525404780ae0394023874b0c1222dc8b4819700462e0414780478046182436b8057008e06bc0f0864d0c92014407741e1835e011c90080230c1210642a741af808e3dd436b80e500ae053c0d781e1033612ea0f0ca4b17320ab20d7c2550635011e0d7864f0dae053c023920100ae07849c2809a83c3008c26b8f750c120a7c1778bdd03c245a419882c5239a46740cd86ba83c316241348af10aa906be90080230dae039402b835d05d61d1414b81e081df162c355903c808f480401181af01de0d2c07781af2402008c36b805706ba0bac02381e185561afa077c1af2402008c36b814f0c5603bc148887526d106be30481af0d321bd20d7d20100463dd4304800f035e18a4326864f04a6153a0d7cf75001e50e430486d701ca17e4028819b06864b5c0ff81f70a7a150c97086591409065e136826f24022e5c81e41698af6157a058cb27016105669df831a8223044460d4141871e28ba07cc169067d028601880a081ef0a4c2c540d58c7a47ac3c491ee819f137c55540478452011c1b980cf032d029606386e51221011e1148159008e029407b80391469011e05281410d6a0b2402340a5876e081c29b8531035e08a40f080d501f202942e040f9845206bc0f080cd007203e4138837505d505660ac80cf819e51d20a0c2290282113ca3a42c98e8a0a5a0a0c22902810af6303870e857705e43fb418983124472056c16f01590ac60fc8207032d0a9e229822281cb039415386d7044653fc22984bb03fa13aa072cf29009a1824072805701360baa155cb8f07be144a153c3cd075507ae01181ea83cb0a140f242a3850e162a057c66126f6029a006c00d015d0a7e18b869a804f00640139468853305e455f42958c1a0a3c31393d685130a3c98b40a18d9a17f401180a10bae3b1a13dc28d146109e601185ba84c7015c60b4261851a06f2127c75d075228e2123c3f1124e1ba2120c6050d96) (ReplayFast.packedGroup 6 0x111c8904043851a3ca4021813100ee1bc402c878b0046162c0c880f30c06449c88f91230d9a186c03d873b026903ce33386f10127180c0ad869280ef184c02380590f16008c3018327209e43a4333809d0d26242c48489050ff2243c3eb807721e61b3404985d90dde43b413f8fc91b8e3df487740938c061c3a03bc09d1e523f2401692f9056643ac22390f0808f04bc22a8289025e01dc01f805900461a14195844f008e0cdc112859301e60a740b1912f21be024c2d1810a82c7008c02c8077025e113c079829d0de208e4342832b008e089419b86e5007e1e2c3018163013e444c86c911507b6199c04992ef0d964bcc13089091712243c31d870882c7008c02c8077025e113c07986850656011c19b86e502c644843658c1682c71bc43c58603256a056e96c890881e701643c58023064e03cc879410186f60ff2023c12f089e01dc02c878b0046180c19381010d262424487804712ca43ca023c02300b21e2c19380470de203ca023c6030d26242448789a1133e1a1497987090c7618e45c680471889040634286650cce19a4893912121b61b2c080412f804601643c5832b0d0a04ba080cad327c63112048c28d0d8501de05580590f16008c3018327088610fc21c809101e61bc415a870f122a24644838691030a1a4c36585d721ba44b403b911481e7439412090ea81230c9c048828921e5024602c878b0046180c37882b50e1e245448c8907030a1a4c2eb8289226e437c88d807792fe00145b2405b8c0614bc387405980ee0cac02d910500b20c9c87186f1087e44041d6897f0201016e33383db00b201dc195832721c61bc411c80230c06016c1358281051e434c88686cd1055016e333803f0c062e7c98d9101221a0eb44bf80f32216113c8834059851a01dc01f832b064e438c3788239011a056400f805b00b2440488190d30c4202440ad8667087244120adc3d70c0623b443e89d88203110c885409187ae438c37882390c06208c33286670cd2441486b83671c8e51b42e7407786560c9c87186f104723854301868520a601dc146803b02b6440401a897f22160234022801f00aa016c02c910321a618840b1910707e221f43e9810108021994334846721ae077417b810b031602420b1c3ed10fa040433384352209056e03b8159851a053e3098afa8263016c046410187b2127a03bc32b02620cac829810121ae19a47e5802d064e438c37882390046180c1eb81030142545403b910d0fe21b14147860d02b5040619590531f9604040a7910107ae00b4195832721c61bc411c80230c06040c050910d051e18340ac91050cce063c26787f10d8a056e47686150cb90566378802d12fe442ca8782c302b210d4883415982061bc4016897f0c064cb4a2086d110fa221c00580110132048c3fd8847079e16346978f7902fe0c320a7c32b1f9604040119053005a040c0a793552209053e3018667031e1fec267890d0da2250c8838447221504061958379020204c68808fcb20a600b401181030c0604c4885843b220a133c3688447220d04c619580230d0a15cc3c4812f8f42306a080c32b20a63f2c016832721c61bc47098e170046180c4bf824710fa221c09187fb062a004409780950262507c07e81011271051e387939d1f15050e24a8721098904f639885d28273180c267413591fa190208cc12b0de22a4a087c12d2a062a1a077c0e50ea903b609a836081b308742d981b4811f0f6c35c4087834a2e5a00ec057003901f60e7859e80f717fc2434061857e17d2029c31b00ae523a026c6e5001e1b8a013c6e5021a1b8200ec027003a19e41ca84a90b8d009e013861116be01ec00e81a5009a1d54a7a80390cf2014c33d854d0b21014e02981a50eaa018405987950cf208fca7a8039027a13242d0816f0216043c05a91fe80f7009c01c858b00f601343088b5f003a009c0d28755007201f43c985971356021c03080ec810f06943aa80390cf2042c8ff8511099202d203ec61116be11dc013807d28d60364421407d804e18445af807b010601f423b83e1010e042c33c839527b6013400e81a50eaa00e440c808f054a1d7c2ab81392455023e308807b0cf2009c5af808300fa11dc1f0808702160e549ed80d90052023a06cc76d010619e40d488aa810f19e41ca80870b4210a47cc897101de4d5203dc027089a18445af867908a20134a7a801d01b201ec15240d9841e01f404183e1022e4d5c0d28755072a00e43b688e9292a06843c0866b016a053c047404d8c222d7c01381a5003a00e402681430b160a1c0e3847711661db43ce404d81b20ee4a0840278c22051c02694f5037a009c502404da91e19e400e804d072a04640fb825d045607d40a38b5f0a2253d401c82cb05a2096435d878110864d5408e85a1089a2ef43af83e1027202d48f441478cf253d401c839d0c222d7c288850d0b2a0ee409e871f10860474247867b016a0e3208ccbc10231036601c858b050e0b2a00ec01d291e03aca93401d81b216c40a3948f01d600e406382dd02b21b5435184a5003a1a320acc45101b3051c08e80d9291d051e2d8948f007219e40a380390b1603ac06382dd0546095412181a50e9e03220a3c6a3028d01ee01c858b05060b2a00ec3cd0cf209641688bbd003a15142a184c300f503be3b683cd0d8203bc2868323003905560118b16829f)))) (q (q (ReplayFast.packedGroup 6 0x201c48788d9116a05340a4870f0ba6160c0088125024e177437686eb0a4216cc3e39093117651dc47188df10ae249444f88cb14c21d0c2ac94d908422d6c3378c9d14a603340b6825f18d5038600280310076004c033818700ea10e4051878d01620c9c8e091b71fee470c33380230d9a09f41e9805b120a1764a8940b1966605f4378802f0e1e40c4813902f1232199c48383d2814700c4002832b064e02c490e825b236501d6195803100ce00ec0028327038a07540e981cd014610e40188013030e00ec002832b064e0d240589023243a49049138f0523663c2401783d7275e237403a823902561bc4163887d02e603840a387390e66209c091881d0efe0e045c2885709660cd2058c32b002600ec19380b11fea46a4074c0a1236102c61958013000a1bc44a2891d1232221448392cf2436058490a40a383a607540439097214e281c83d4067802600ec018800506560c9c2258433088e028c9998095005e019c0ea81d3214e41ec84d85ff0f121bc408c894502f224540f388af04a229bc84f40678062001419380b103a2019c85b90cf210617fc1ed866704721bc4072c1950e1e42d448c83a51b0d02c6002803b06564ccc01780312146488c91f85ff00461b3408184ce814b48f43c59274814753fc195844b1632055204ac09503aa074c8524095872648f2033c1d100cd024e25a890a811304b40444091a10205e47da408d8de24eda043c03300c101ee3ed925a80e340743c5904680cf1e2c8674061805e00dc7dd4013851e004c147860d01d2244427c813f00a5013e90e921f214e3c148d98f09009d016685681d1242d01563c586030901011e303812b0de23b7201dc28d00760d549c4808d00aa03b2018c27b006201641408007008d016630880310eb2039a021cfbb04b63ed201acfed04b63fa2005c1d107623eec7da86f1001500c60868035021a0a34228815c8027015c073400b86720faa003c12104c100160028371000e4eec0098371001600d4086400b81e20292003c00506e20162002c0050016001c7ed8043223a00c4009913b00c244c42ff86e7004609f48b5810907ca43541408b888087002c00380612262010c0028fdb002644ec373827d22d6042422a800b1c760cac88791390f421e3453e826117890186021844b000a002c0038fdb223a00c4009913b0bfe0184140827521a9018600380598016004c0028fdb03d644ea021c00b0026001c89d80051fb638ec1959063004609f4081804300f2016422380b122390166831910f22721e840f4878d1345010e01186e7023a45ac5154007800a010c14080070892115c1178046800f0a0400380478136014a003c01301f6098400e8007013e382471b86631af9010e0738035803a028a002c28d029e0a34361828d0026002c195832704f644d487a910f227644740c386f10e76534c98c8915000a00d4091831520c64a741bc949f21c1004e0218013051e0cac19380e50c1a0dac07483510d4a1864176401380160c9c87a86f113264474009873106e61e0c07b8fda8027002c306828f0cc24dec02380131fb5011e86a8057051e09bc50a8103008d010e00580430e96021c306828f0cc24dec02c802300ce041c31f4059851e011c9dd8faf209a4164084826f02ad011e144906280871d2c043860d051e198436e937b1fb64354011826f1701002e00580590f16042c02186030e1e4e741f640438016042c02380590f16008c301804320b21c3c120891d123241844428907124e1a447d786c50d39010e005810b0086011c301843520be4f244a2400b8086011c00590550866002c023802300b2042c3c5860300e24162005c043001610cc021800b0876042c02380590f16008c301832b0e1e247448f89190ff221b448380930f1644b4014881501860c1c1da400b821601643c580230016446c03091150c061b2c0ad869080c3002c88d807b008601640488fcd02061b3403084352231002e03d80871f9a0a543a5828f0c6e14640858043008e01643c580230d0a0cac193800b0cc2015c081843503d21e841e88a0c8017444402590e50c0644540798709020a00b436886911206242c48681230fda1fe4456800b00e60254250826f1a5e1f1c491407b825e056403d8f29223501ee02c878b025e056488b810b004601ec48c89070d9a1a42097c043025e3f34219805900863f4408386d1087601847eb412f821601643c580230c0604bc098911500e303cc387400b820a00b43f787fb00e2002c97c40f381e62462098c32b0d0a01643c58047026210d4021413183d21e841e884f116cd04be02184330086011c02c878b0d0a0cac21d81e90f420474097802902062832097c10514c9042e021804700b21e2c0118603064e17742ec86f10dde413c87686931206242c48487d30fda1fe4442890f0ba60fb439890e50c26042c877873b21e60a3c794938d1f92439c016804b0806147c0818070821713841fb843b08663f2487890eb03ae3de2021c04700b21e2c0118603064e010c08585dd0de21a4c82794a921c9042e023804300b21e2c01186030e1e247448c8885120e1a4c333905707da444a079c90701271b443484077851e50c2021c0590f16008c03b86f10086199c04940438046016403b80430de2011c3c5860320ae3f3c081870f123a24643fc890701861a440eb86d1224a) (ReplayFast.packedGroup 6 0x11840c984e30ba201e40e88fbd021e42ea03cd229213a40641ee8033057500a621f843b005101763c586f10e1e245402e891880d71e24378802300b5019e11c86ef025a17fc48a8919024622bc4768907170a42d425e842f0c3a185c34587650f0a169a030d1ad2036541491940598062004400986e704f1009600281bf004a00540ea80310026061c008803b064e01648df907d237247047fb91c308861b2c3c591b70cce1a2c481890b120a1f4c44488ad0fae28f48da806108ce2ef48a0827713f101864c1849d22ea03ec4c04059800a009400a81d50062004c0c3801104721bc40358075005e016492a925b24ba06248b084430502192c0d3924680b30044012801500d600140ea803100260cac3c5805924b242c48af925308860a0432580f5249a49142348cfb0b4a1a3202cc0150f16001411c86f10062004c0c380590bae176c0724059804a00543c5800503aa08e4378801100d601d4195806700b209f40304067800a00540ea80310026061c008832b00ce110c3d092510d961b9c68f4067800a04ac0df803b06560c9c03c806707b6023c8ae80878502192a03cd18d130206c407f40678472019a03ac0310026061c008803b205a40a4818902f1f763f8422186cb0f160a043259027204a023c333861b00e901ae3788239000a07540188013030e00ec035902d205240c48178fbb08861b2c3c5861d204e0f6c333807591da240c345406b8de2001409581d50062004c0c381bf064e00bc024806b24b649740c484430c3a09dc927815f07b602a44c08b6501f645b2035c00503aa027c0188013030e06fc01d832b0f1601ac92c90b1088649340809191015226040de93150bce0aa41bc819c80d71e2c378812b0472075430e827700c20164928844324920f6c333806793da0e9497940618f161b2c6ce88f711f601760918907216a0e9434840158062004c008803b000a0cac90b9015243a486c01786cb002a454408482e8802b004c195921b0022485c018921d0d960c9c8d48005025600ec80a802f030e0a040d3921302120052012c0310026004401d800506560c9c05b803303a2016480a91a9243a486c082812b0d9600948a88281002a148c9094015a50e2ef419784670a7d0046009803b00620014195832700ce061c03a801100c201ac03c805d03a248648d4921d243610d411c812b0de248541ed809d0cce51248a88281002a22744128f550c36119c2a54015825608e44298015170a012c197928724250176002803b00ce01d4008806100d600c4009832b064e01743d0921924b246fc92d90af0f1608e4378843924960f6c3338195216a0e941d08c0a80bb001401d806700ea0044030806b0062004c0c3832b064e113c21a90b3212e42c483e90ab037608e437883db0cce06545c290b5065e0e94979861d0c36419c02e90a880f340b480a844f03a23eea030c033005e0184227902c80d70c9c00280310076019c03a801100d6496c81891c3089e10d411c812b2166493c1ed809d1b220234024804b065e4584923805d850201745de406b864e0cac00280310026019c03a801100d61e8490c9259237e1e2c11c86f100f210e492583db0cce065485a8379022101e690c90af03d20afc58b406b864e0cac00280310076004c0338011030e113c21a8079242a40548d4921b212e0f6c04e8667047204ac378806b113a20947aa861d0c36119c2a5915080f3008c19580310f162c5c1128c1a80d7201c3fd8145002a01ac05f401187ae01d4018801300ce061c002832b259e21f444388830246201c4878011016e113c21c8079047204ac37888d1170a42d402394d315ea0af477e923d244648fc38c8739042a199c1df80b111d901e6018801300760c9c8ed91dd01423ffa008c005259e220c4878887100e00dc03a8031002600ec1958327010e01e40a488d1259a05c4008907b210e024483f878b027a033a008c005259e221c4038037029a00443fd8023283d01e600292cf1106243c443880710fa048c01b83d700ea00c40098067030e123c01d832b064e025c05c823902561bc485a804729a62bd415e824f20463c1c92090a70e621cec05180790a06297a05cd1b303a2421a04bc32706560014018803b0026019c03a8087086a061c1a48097017242140508fb481730014009803b06560c9c0e880e91fe9025e9678883121e221c403887d024600dc1eb823902561bc45c290b5008e534c57a82bd078a1c6410a81530f0a025c34388ed017202ec15b824b0ec6504a05cc1a303b6375c85280b19026185ca6440978f0a08540d1809703b6375c852909b10260884a834097842a1d740d187fb07ae025c05c80a3002a364c80b902101b64c7c3639506812f068c0609515031e025ca098eef10c5028e05c806b0029021e9678881120e220c4878887100e21f4091808711a2011c9998095014248fa043d1dd235e420c15f805480eb00c40098067030e123c01d800506560c9c2b987a100ea028c04381e908c6104c05883f11162221c441812b025a04a4403890f11b205240668789128a16042e985830dda1564a1a9092819b12348d940b1810e15cc3d08187016248748e1878d02f902c63c48b5a8147019c03a8439014600fc19580310ae61e840098187091e00ec00283490f1a02c4070803707e216040d9887d110e220c2a387d31112)) (q (ReplayFast.packedGroup 6 0xc008803b006200141958327004a4054814878b0d960024014890b0ff200d415c8042806b00ec005800d0bfe001c012832b202a1e2c00890290d960c9c00280310006002401489030ae63fdc3788239016e110c03a90270c3a0f6c3ef40298d221a2c15f86671f76110c81340099fee1bc4095878b08ca116c81680ab128a05f415a89151232002401a890719122d92012c00700760cac01280290f121e2c80f4029800e00342ff801100760cac19380291fea406437886cb0e1e246448380230d2100a60128031065653fc5618007001a000c008803b064e00f412880290e76174c48e803711b63fe47ff85b50b0500f62ff803b064e188c3878919120e00dc7fc86cb12ad00de48c8907122a048c009803b0062001485a887b002600c4348839f0dce33b2014c5ff00760c9c7fe903b0de21b2c3878919120e255a012c031065653fc5618007001a000c008803b000a0c9c1a4830b0876138c2cc8b5b0f1606dc038901720320184a6d83db0cce1b2c0334007801a00ec018800506560c9c012802929fe001c80190230f1a412422a830b09c63f1c038904529b64e6495140078022004c01d80310656001c06986e725a1001e002802f005253fc012877b001a000c008803b00620cac1938037236648c409586f1011a053419787fd100a22bc48e94db24760c2c128923f246a349421792270a8e10fc16090a7020a04ec0038a00806f00943bd82e6805300943bd800b000600ec018800506560c9c90e903123861e34017812b00f600a42cc814d0ffa048c85a837903e500a60058031007640c400892550656000c5a780d302122962012c00d0bfe002c001803b0062001419380252062470c017817c804b00340018011002600c419594ff158600ec0188005064e1b9c012904100461b4c62240258dce17fc017817d23a249e468f400d8016000c0088013007600c4002832b064e0034937925d23be49047d4904b113653fc095802f158605343fe880102461fd485a837905720424868843f08aa4c5402d81bd0f1a0502006c011002600ec19583270c060034800903f20421bc43c5870f1232241c3688956801b0014017860300060044009832b064e003491791cf0f1605f2006c005005e180c00580030022004c018832b064e00340be87890f16029490d8455061610ec035400d805e180c8e091b129fe1e2c56183f923a6094427191d723b616d468d822d16b5002e0018011002600ec018800506560c9c1a480370c0e4b3c4438883100e243c46885eb001646c480091df1d6a473c14c878b0e1e174c01e86ed0dd61f143a186c914d9002e0088327000a000c9678887100e23442f58037029a04a40938149259a220c487887d0fa600c4303803b001647448018ebb23aa0a640ba91d90092450c2ad91c529b23d9c237881d117a529428086eb0e19002e0058005259e22044838883121e011a005c00500064b3c443880711a200c401d832b064e3fd405091b28007000c1a4832706560014018803b002600440148025001602dc0c392cf110622044878907001a46c48ef804780460152006d2cf1106243c443880710fa048c09586f1170a42d402394d315ea0af492090210f7e08540bc87891f4e320c1df400386920c9c1958005006200ec00980110052009400580b7030e000c00690191ff241043c592cf0de20ce2006d3af10fa221c4418123100e243c0069023008e400a006d3af1106243c43e81230d9600dc01e8789036e23745c290b529b608540a9818327860efa001c349064e0cac00280310076004c0088029004a002c01b81871f1621f444388830fa6048c403890f00ba000c00681d50386072c0238049009e0044018832723ba110c8e38a3d238a021c8a140499f16221c3f7887d104e187413b804909663cfc33f94b701ba01ca006c011005200c40098187004a0d24193832b000a00ec005805d1f16220c487887d024602dc03c91b31e0a0b8485a94db0de2534c10a817303460af410d88e500063e2c43f88a7006e003424c84a11602037ca8e407980520284012405d80620cac02e80a1246101760028f8b1106243c443880710fa048c0188327008e02848e8400d84ee2312005c18708ca017403c93af10fa221c44188810246201c48789070016003401b80470172013e365878b007b4bf4357400d830e003405090a6801b04149d78883121e21f4457800d02e205e405080b9009e48eca698731003213cc28294d52469002e00584051f72408c7fa873b039200f437888dd170a42d415e81530306202ca09400b806e074400580551f8d01e636f80a10de501767e2805d0d2e48ba02ec187124e21f444388830246201c3fd890f00ba0744023908480bb46c492090a508361bc40958b85216a244c38c82bd128e504c3c28ebe80530044009803b0062001419594ff005201747e28095061610ec271807900d648ba03cc1d1218e434408790ca80d700141958327236242949129239025604140bc8023064901760098031000a0cac193843f08aa017402d81d523624904472806b2449016e8ed926524ea029401186d10de2199c02d405da45e07549354029a9fe0044018800506560164014805d24621bcc0ea89ba80bb004c01d8031000a0cac19385fd00f2115402e9221245a46ac472806b8cce01aa02ec5fd03aa4734366805c80f3) (q (ReplayFast.packedGroup 6 0x180c017802325da242c40287ed002e05dc000814b00de04b402c40178046424493f84ce801f3f5c7e1903720863f941899032800f0c2c00280190522195432c80071952138400b800f2079005e147843f0cb21b14011800f225a49a49009261005e04b430181770cce1a3c4ee814a801f015c011804108e9001e14880190616155400784610caa1964327826b00ae1b1414794ff04a20a1400b8051000e1e9c2e5841d0c8e26da00bcb6d016615a2003c55504d6015c3628051002e001c2a1842509b1001e02b8f01000d005e02b840900c6001e29589b6800b195432c800f04a200142728447252612dc00b935b00820cca002c00f05220064002801b02e209ac8249139004600bc003844b0866433c933809d01821fcc3f3806f008a012c9ad925e800f0064007802300ae1964020847524d900160029049000e0424225926c800b115422380052082041c7e3401b80320a4432c800f0092011c01e801b09c200ca01ec03d000d011e89c803d89ca00ce02085448037012400c82910cb2003c1358041050a008c28c80570d8a15142a184e509e6433c824927122de1bbc09684bd1172201c3f78847254609cc1878fef1451006632c805d008e00cc007857307c600f432a86590c9e1b6c21984a70946010c25c801b051e016c00c8543043e02d200cc57300320b0202dc1032119006e01e80330036129c219800f0cb2016c279854302e204b4377802f0112052c2a48805123a251408190b880b7006c09686ef0066129c32786550ae61b6c02184330972003c1f184bd1172201c160802f25d5010e2708dff0085006e019803d0ae61954327806509c22cb4949805b00361b6c0214065801e00cc01e86c500ca112c011810922520f9c8984065806600f402d84330c9e19542b984b9001e0f8c081906320b64a6c82b405b821215aa024c44b008d00ce32c805d0065011e32c804c806700f4148800f00663f6c7e38107208210cc81c825106be4112019c03d05221b14023803304a23f4c011881503a6024a019c0330046041c40a8fd1120610cc44483531f9d00ce096803303a60534402891d25bd011e011825107ce3efa01ec0470ae6146432a8659001e193c31b828f050a0f8c02480410ae6015c03384b7154600f406a802309ae3eb41ad403d8ae6015c1ce83290e020d042fc803d00b6015c03285730dfa278c02e801901b226e40118a1a80cf15cc247844b086612e402d89e303d23b8c1ce8329067e02f2032c5730b0e29e4505857514ea07b47814061900609ca024c057001e15cc1f18a64808f15cc32a86590c9e1384949801b03de010e024804700860fa4283840680bb112c026405b82d229dc2bb8a7a80b3040c8624055801e4af2028d14b2122483c14d917c8083129c026403d885612e200cc22903c63b8c100801926ed00d61b8851a8043146430f8494801b003423a401f80ae007c52f8cc505f6305200fc05702aa15ec60d8a6505f6332a005c0510016045414a82230c1a02ba005c6270db61a14362860b08963ca495f935b084e2ef45c98017003e008427985050a1600d408d84f5283a00f40058041013a199c02a87fb121a008c4a14055804609fa020c6c5008241ac245907480831524236890300462052005c02300163ecc0a885671f7d002e0208fd31fe2180c3c4803300150106333854908e611b496d403d8a1614142798519052a24f401e804100aa403c7ff8fe50266410a020c4f3008241b48488133210501560168023020604e2028c6850c4e4afc1e18bbd00aa112c02840558db61a1495f805508c6182c9c6826b0c4e109c28580350ece4d6c00f8b93177a0f0c36282050046306c3c49037216e459c359919880ab189c219849b08fa014603b80a68033021403f8018809b07bc026404f962e086410b8a1e801300240564049801201f2023c0090b3d010e0048244807b0024108403b801207f201bc009026d00d600480e28063002402840298f56022a012c4c509210066004822909f900562bd811e80270024390852916e21d440d281bc8023510c0b38064801b015c4f5400b83a60762004c3cd00a5001e8248103219d001608181092185000e0018011006200141958327001a17fc0038009005e002ca7f8ac300261e2c1fc817d002a01648e482512395005639d81791a420dcc577401380620cac00594ff1586001c00880130dce239452b8011065600c400988e50dce002ca7f800900062d5c195803100262394373803b01a61664011922d021228aa005c0190016005200cc005001200bc003800d0bfe002c0018011064e1e2c00c817d23710066003800d0d96255c0028003001a001c00480110f1600ec018832b003224143eb8909121e242c4028573128a1e840a485d916b63674069806d14c90066484890f1216201448187d300160c9c0028009005e000c00685ff000e1e2c1fc8025005246ec8df8443236e28f48da81490ba605c40bc8731237a141400c40298f1600bc2ff817c804b001c3c58005001200bc00685ff0016000c0088031064e00940be907c804b117c01785ff0f1617c415f81d9004a3c648dc918f02561bc40e0802910a2213409188050ff221ac4838915028a030c06283b3076a1a44384817302ea03f404c837d0f9a1b1c399931e805302cca4490b4804b1b2c4fb8f788013001c00685ff0016) (ReplayFast.packedGroup 5 0x1c968800f0006000402986b71aaa014c35b8001148e008c02986b700021584002800b0d0a306c5fd87c3162e0b9c0278a210d3e1a6434a8009091e003408393dd01ad002e00086e7284a123c0044005800a00040298787090626b412c809a800b014c2b086b7004600140058bfb182a306c5f783a300221a1435f8b3104b2304c60789511359004660a8bfb00022b3ca12816b17b61244607857506223d0c609400b80a6008c2478010800b014c0118005001600469de800c8017014c5e7856100460022002c0530ac2008c2478005001305ac004400580a6008c11b80050d0a2fec60a8c1b003e2fbc28c83d48013002458b4007800e014a004cc1b182a00545fd4007801e031c0c088ab0486001c00880c8800f003c0638007030222ac00b80090022006c01180390542017c00c8013004a0e74005401b8072015c0118069034a0a8c55782a1182e2fec60a927d0f9a540428c81430e990046a0480098012003c06388ab0486060406486cf0012008c00880c7001e06044a688ab04ae090c003803900ae069404182a3182e032c0649011073a0b9c11981130ae100460118039155d002602f894f0012017c00780c71156095c008930f0c5a00fc4bb844b002203ac0638009001e18b47a288ab04ae017c987803f005600dc00d84e88023004402f8009045600640fb800f018e22ac0c0801c8037017c0048019001e031c0c080390046146400d401d8072008c2528bbd0039004602f8009045600640fb800f018e22ac0c08039023a3d14011803f00220076010801b85420b9c2484019818e22ac011848f023a3d14247805713d60ffc06880108013002401c80c711560a8c00781a50302001c011801904c5002601c80c711560a8c00781a500d2017c9ea81810046123c08b826300121bec0b384c505422fec3e6826480130024294875480330a8480840178046031c007818117bd002e11d8034800b000c00287230ea1001600580010d6e015c002818d0b120ac416e400b8d6e4e8c02b800a801f039c02b868c8017009c07740058ca61934018826700521a040024007803a4f52002c1650551000632c804d0446000c00386550c9e015c32c81ef088e000404084eb007610cc79483f50896123c0208023000a0a140d58329001611ec31582f4801705b407c88a103721372003c6590082008c24a80059e522644000c2230002128c02a400180320a4432a86590c9e1b14002830b000e1b6c22584330016010c135828f050a003c011800120be1474892802d027100060178001216e498c8b391fb020604b40bb80608003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35109 : (runProg 6 (evenMask 217) (s35109,get4 s35109 0) p35109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h42 h58 h74 h82 h86 h88 h90 h96 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,Z6815,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z4758 u36 36) u100 100),Z7669,(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R (R Z5367 u86 86) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2544 49),Z6094,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z178,Z3635,Z6966,Z178⟩,⟨(R u82 Z998 82),(R Z4905 u86 86),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2015,(R Z5587 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2744 113),Z6318,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z364,Z3800,(R Z7118 u74 74),Z364⟩,⟨(R u24 Z1199 24),Z5052,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2212,(R (R (R Z5770 u36 36) u42 42) u100 100),Z2212,Z2212⟩,⟨(R Z2961 u122 122),Z6522,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z588,Z4243,Z7434,Z588⟩,⟨Z1468,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1468,Z1468⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5960 u74 74),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u58 Z3184 58),Z6654,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3463,Z6836,(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4789 u36 36) u86 86) u100 100),Z7705,(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),(R Z5394 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2610 49),(R Z6134 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,Z6987,(R u1 Z207 1)⟩,⟨Z1064,Z4933,Z1064,Z1064⟩,⟨(R (R Z2056 u36 36) u38 38),Z5647,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6410,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z404 u88 88),Z3854,(R Z7145 u74 74),(R Z404 u88 88)⟩,⟨(R u90 Z1271 90),(R Z5084 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2261,(R (R Z5788 u36 36) u100 100),Z2261,Z2261⟩,⟨(R u127 Z3050 127),Z6547,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4311 u86 86),Z7486,(R u15 Z619 15)⟩,⟨Z1503,(R Z5247 u96 96),Z1503,Z1503⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨(R (R Z3229 u122 122) u128 128),Z6692,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,Z6867,(R u65 Z68 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4838 u96 96),Z7730,(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1958 102),(R Z5414 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2668 u36 36),Z6234,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3724,Z7019,(R Z270 u38 38)⟩,⟨(R Z1101 u18 18),(R (R Z4956 u36 36) u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2110,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2110,Z2110⟩,⟨(R u127 Z2852 127),Z6454,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z460,Z3883,Z7322,Z460⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨(R Z2292 u100 100),(R Z5845 u42 42),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3091,Z6576,Z3091,Z3091⟩⟩,⟨⟨Z676,(R Z4548 u96 96),Z7594,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5308,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2479,Z6024,Z2479,Z2479⟩,⟨(R u63 Z3267 63),Z6726,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z6898 u74 74),(R u65 Z128 65)⟩,⟨(R Z964 u81 81),(R (R Z4865 u36 36) u100 100),Z7799,(R Z964 u81 81)⟩,⟨(R u102 Z1974 102),(R (R (R Z5466 u36 36) u42 42) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2698 u100 100),Z6276,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3759,(R Z7080 u74 74),(R u15 Z315 15)⟩,⟨(R u24 Z1183 24),(R Z5010 u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2164,(R Z5743 u96 96),Z2164,Z2164⟩,⟨(R (R Z2907 u88 88) u128 128),Z6484,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4080 u96 96),Z7360,(R u79 Z544 79)⟩,⟨(R Z1420 u26 26),(R Z5173 u42 42),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2330,Z5870,Z2330,Z2330⟩,⟨(R u63 Z3137 63),Z6612,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4712,Z7633,(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),Z6066,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3327,Z6769,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3432,Z6821,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),Z4764,Z7679,(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R (R Z5371 u86 86) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),(R Z6110 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z188,Z3642,Z6971,Z188⟩,⟨Z1005,(R (R Z4911 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2027,(R (R Z5601 u42 42) u96 96),Z2027,Z2027⟩,⟨Z2768,Z6326,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z372 24),Z3814,(R Z7123 u74 74),(R u24 Z372 24)⟩,⟨(R u24 Z1203 24),(R Z5062 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2219,(R (R Z5775 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u58 (R Z2987 u26 26) 58),Z6527,(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩⟩,⟨⟨Z601,(R (R Z4272 u86 86) u96 96),Z7441,Z601⟩,⟨Z1481,(R Z5205 u86 86),Z1481,Z1481⟩,⟨Z2381,Z5972,Z2381,Z2381⟩,⟨(R u58 Z3194 58),Z6660,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z6841,(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R Z4795 u86 86),Z7712,(R u79 Z785 79)⟩,⟨(R u102 Z1901 102),(R (R Z5399 u42 42) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2624 113),(R Z6144 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,Z6992,(R u65 Z226 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4939 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u102 Z2071 102),(R Z5659 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2814 63),Z6423,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R Z7152 u74 74),(R u1 Z411 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5090,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2271,(R Z5821 u42 42),Z2271,Z2271⟩,⟨(R u127 Z3061 127),Z6554,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4356,Z7578,(R u15 Z634 15)⟩,⟨Z1510,(R Z5264 u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6004,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6702,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z6879,(R u1 Z91 1)⟩,⟨Z935,(R (R Z4852 u42 42) u96 96),Z7741,Z935⟩,⟨(R u102 Z1962 102),(R Z5432 u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2672 u36 36),Z6246,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z275,Z3729,Z7027,Z275⟩,⟨(R u24 Z1136 24),(R (R Z4981 u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2116,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2116,Z2116⟩,⟨Z2862,Z6460,Z2862,Z2862⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3902,Z7338,(R (R Z482 u26 26) u42 42)⟩,⟨Z1394,(R Z5145 u96 96),Z1394,Z1394⟩,⟨Z2300,(R Z5849 u42 42),Z2300,Z2300⟩,⟨Z3107,Z6587,Z3107,Z3107⟩⟩,⟨⟨Z682,(R (R (R Z4564 u36 36) u42 42) u100 100),Z7612,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5315 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u128 128),Z6040,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R u63 Z3271 63),(R Z6735 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z6923,Z141⟩,⟨(R Z969 u81 81),(R Z4885 u42 42),Z7819,(R Z969 u81 81)⟩,⟨Z1978,(R (R Z5471 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2707 49),Z6286,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7099 u74 74),(R u79 Z331 79)⟩,⟨(R u24 Z1187 24),(R (R Z5017 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2184 u74 74),(R Z5749 u96 96),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2912,Z6494,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z4112,Z7379,(R u79 Z555 79)⟩,⟨Z1428,Z5178,Z1428,Z1428⟩,⟨Z2342,Z5914,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6620,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4735 u86 86),Z7638,(R Z722 u74 74)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5349 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,Z6780,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,Z6826,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4769,Z7685,(R u79 Z757 79)⟩,⟨Z1817,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1817,Z1817⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6124 u74 74),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3651,Z6978,(R Z192 u100 100)⟩,⟨(R u82 Z1012 82),Z4918,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2038,(R Z5606 u96 96),Z2038,Z2038⟩,⟨(R Z2777 u38 38),Z6336,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z390,Z3829,(R Z7128 u74 74),Z390⟩,⟨Z1235,(R Z5075 u86 86),Z1235,Z1235⟩,⟨Z2237,(R (R Z5779 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u58 (R (R Z2991 u26 26) u42 42) 58),Z6536,(R u58 (R (R Z2991 u26 26) u42 42) 58),(R u58 (R (R Z2991 u26 26) u42 42) 58)⟩⟩,⟨⟨Z611,(R Z4297 u86 86),Z7450,Z611⟩,⟨Z1493,(R (R Z5212 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2387,Z5986,Z2387,Z2387⟩,⟨Z3201,Z6674,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z6846,(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R Z4802 u96 96),Z7716,(R u79 Z791 79)⟩,⟨Z1923,(R Z5404 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2635 113),(R Z6151 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z6998,(R u65 Z238 65)⟩,⟨(R u24 Z1080 24),(R (R Z4945 u42 42) u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2083,(R (R Z5671 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6432,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3873,(R Z7156 u74 74),(R u1 Z423 1)⟩,⟨Z1343,Z5101,Z1343,Z1343⟩,⟨Z2278,Z5828,Z2278,Z2278⟩,⟨Z3071,Z6559,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4464,Z7585,(R u79 Z648 79)⟩,⟨Z1520,(R (R Z5271 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6012,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6715,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,(R Z6889 u74 74),(R u1 Z103 1)⟩,⟨Z940,(R Z4856 u96 96),Z7750,Z940⟩,⟨(R u102 Z1966 102),Z5450,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2682,Z6254,Z2682,Z2682⟩⟩,⟨⟨(R u102 Z286 102),Z3739,Z7034,(R u102 Z286 102)⟩,⟨Z1168,Z4989,Z1168,Z1168⟩,⟨Z2125,(R Z5731 u96 96),Z2125,Z2125⟩,⟨(R u24 Z2875 24),Z6470,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z512,(R Z4008 u96 96),Z7343,Z512⟩,⟨Z1402,(R (R Z5151 u36 36) u100 100),Z1402,Z1402⟩,⟨Z2313,Z5854,Z2313,Z2313⟩,⟨(R (R Z3120 u122 122) u128 128),Z6594,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z688,(R (R Z4584 u36 36) u100 100),Z7616,Z688⟩,⟨(R u24 Z1624 24),(R (R Z5320 u42 42) u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2510 49),Z6054,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z6741 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3614,Z6934,(R Z163 u36 36)⟩,⟨(R u24 Z977 24),Z4894,Z7838,(R u24 Z977 24)⟩,⟨Z1989,(R Z5490 u42 42),Z1989,Z1989⟩,⟨(R u49 Z2719 49),Z6304,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,(R Z7103 u74 74),(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),(R Z5038 u42 42),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z5762 u36 36) u100 100),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6504,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z565,Z4144,Z7395,Z565⟩,⟨(R u90 Z1435 90),Z5187,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2347,Z5934,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6632,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4741 u36 36) u100 100),Z7647,(R u15 Z737 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5356 u42 42) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z6787,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z6832,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4784 u86 86),Z7693,(R u15 Z761 15)⟩,⟨Z1887,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1887,Z1887⟩,⟨(R u49 Z2596 49),(R Z6128 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3666,Z6983,(R u1 Z199 1)⟩,⟨Z1025,Z4924,Z1025,Z1025⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5614 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z6343,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3845,(R Z7133 u74 74),(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5080 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2242,(R (R Z5784 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3025 63),Z6541,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4303 u86 86),Z7464,(R Z615 u74 74)⟩,⟨Z1497,(R Z5236 u96 96),Z1497,Z1497⟩,⟨(R u102 Z2392 102),Z5991,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R (R Z3224 u122 122) u128 128),Z6680,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z6861,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4827 u96 96),Z7724,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1954 102),(R Z5409 u86 86),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2652,(R Z6160 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z249,Z3706,Z7014,Z249⟩,⟨(R u24 Z1090 24),(R Z4950 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2104 u42 42),Z5704,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2846 127),Z6440,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7168 u74 74),(R u65 Z449 65)⟩,⟨Z1375,(R (R Z5128 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2287,(R Z5840 u42 42),Z2287,Z2287⟩,⟨(R u58 Z3082 58),Z6564,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4531 u96 96),Z7590,(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R (R Z5275 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2467,Z6018,Z2467,Z2467⟩,⟨(R u127 Z3260 127),Z6720,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R Z6894 u74 74),(R u65 Z117 65)⟩,⟨Z950,(R (R (R Z4861 u36 36) u42 42) u100 100),Z7763,Z950⟩,⟨(R u102 Z1970 102),(R Z5460 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2691,Z6264,Z2691,Z2691⟩⟩,⟨⟨Z300,Z3746,(R Z7072 u74 74),Z300⟩,⟨(R Z1177 u88 88),(R (R (R Z5002 u36 36) u96 96) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,(R (R Z5737 u42 42) u96 96),Z2133,Z2133⟩,⟨Z2888,Z6476,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z525 15),Z4040,Z7350,(R u15 Z525 15)⟩,⟨Z1412,(R (R Z5155 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2321,Z5859,Z2321,Z2321⟩,⟨(R u63 Z3126 63),Z6607,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z694,Z4680,Z7625,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5326 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6060,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R Z6745 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3619,Z6944,(R Z167 u36 36)⟩,⟨(R u24 Z987 24),Z4899,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2001,Z5495,Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z6310,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3794,(R Z7111 u74 74),Z349⟩,⟨(R u24 Z1195 24),Z5048,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2198,(R (R Z5766 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u113 Z2953 113),Z6514,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z580,Z4184,Z7423,Z580⟩,⟨Z1447,(R Z5193 u86 86),Z1447,Z1447⟩,⟨Z2358,Z5955,Z2358,Z2358⟩,⟨Z3175,Z6642,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4750,Z7662,(R u79 Z744 79)⟩,⟨Z1782,(R Z5362 u86 86),Z1782,Z1782⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6084,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3378,Z6811,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z6816,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4760,Z7670,(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R (R Z5368 u86 86) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6095,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨Z179,Z3637,Z6967,Z179⟩,⟨(R u82 Z999 82),Z4908,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2016,(R Z5591 u42 42),Z2016,Z2016⟩,⟨(R u113 Z2745 113),Z6320,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3810,(R Z7119 u74 74),(R u24 Z365 24)⟩,⟨(R u24 Z1200 24),Z5053,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2214,(R (R (R Z5771 u36 36) u42 42) u100 100),Z2214,Z2214⟩,⟨(R u58 Z2966 58),Z6524,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z590,(R Z4256 u86 86),Z7437,Z590⟩,⟨Z1470,(R (R Z5201 u42 42) u86 86),Z1470,Z1470⟩,⟨(R (R Z2374 u38 38) u42 42),Z5966,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3187,Z6655,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,Z6837,(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z4791 u86 86),Z7708,(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R Z5395 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2621 113),(R Z6136 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,Z6988,(R u1 Z213 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4934,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 Z2059 102),Z5650,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 Z2796 102),Z6412,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z405 u88 88),Z3858,(R Z7147 u74 74),(R Z405 u88 88)⟩,⟨Z1280,(R Z5085 u86 86),Z1280,Z1280⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5817 u42 42),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3051 127),Z6548,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4312 u86 86),Z7573,(R u15 Z621 15)⟩,⟨Z1504,Z5255,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6695,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3546,Z6870,(R u82 (R u65 Z71 65) 82)⟩,⟨Z917,Z4848,Z7733,Z917⟩,⟨(R u102 Z1959 102),(R Z5415 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2669,Z6236,Z2669,Z2669⟩⟩,⟨⟨(R Z271 u38 38),Z3725,Z7020,(R Z271 u38 38)⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨Z2112,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2112,Z2112⟩,⟨Z2855,Z6455,Z2855,Z2855⟩⟩,⟨⟨Z470,Z3884,Z7330,Z470⟩,⟨Z1390,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1390,Z1390⟩,⟨(R Z2293 u100 100),(R Z5846 u42 42),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3096,Z6580,Z3096,Z3096⟩⟩,⟨⟨Z677,(R Z4549 u96 96),Z7595,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5310,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2491,(R Z6030 u74 74),Z2491,Z2491⟩,⟨(R u63 Z3268 63),Z6727,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R Z6899 u74 74),(R u65 Z129 65)⟩,⟨(R Z965 u81 81),(R (R Z4866 u36 36) u100 100),Z7804,(R Z965 u81 81)⟩,⟨(R u102 Z1975 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2699 u100 100),Z6280,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3760,(R Z7096 u74 74),(R u15 Z318 15)⟩,⟨(R u24 Z1184 24),(R Z5011 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2167,(R Z5746 u96 96),Z2167,Z2167⟩,⟨(R (R Z2909 u88 88) u128 128),Z6486,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4084 u36 36) u100 100),Z7365,(R u79 Z545 79)⟩,⟨(R u90 Z1422 90),(R Z5174 u42 42),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2338,(R Z5882 u74 74),Z2338,Z2338⟩,⟨(R u63 Z3139 63),Z6615,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4724,Z7634,(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5345 u42 42) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6774,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3433,Z6822,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),Z4766,Z7680,(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R (R Z5372 u86 86) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2570 113),(R Z6112 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3644,Z6975,(R Z189 u100 100)⟩,⟨Z1006,Z4913,Z1006,Z1006⟩,⟨Z2028,(R Z5603 u96 96),Z2028,Z2028⟩,⟨(R Z2774 u38 38),Z6328,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z380,Z3816,(R Z7124 u74 74),Z380⟩,⟨(R u24 Z1205 24),(R (R Z5063 u36 36) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2223,(R (R Z5776 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u58 (R (R Z2988 u26 26) u42 42) 58),Z6528,(R u58 (R (R Z2988 u26 26) u42 42) 58),(R u58 (R (R Z2988 u26 26) u42 42) 58)⟩⟩,⟨⟨Z608,(R (R (R Z4276 u36 36) u86 86) u100 100),Z7442,Z608⟩,⟨Z1482,(R Z5206 u86 86),Z1482,Z1482⟩,⟨(R u102 Z2382 102),Z5978,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u58 Z3195 58),Z6664,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3501,Z6843,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z786 79),(R Z4796 u86 86),Z7713,(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),(R (R Z5400 u42 42) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2632 113),(R Z6147 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3692,Z6993,(R u65 Z227 65)⟩,⟨(R Z1075 u81 81),(R Z4940 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2072 102),(R Z5660 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2815 63),Z6424,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R Z7153 u74 74),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5091 u96 96),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2272,Z5823,Z2272,Z2272⟩,⟨(R u127 Z3062 127),Z6555,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),Z7581,(R u79 Z645 79)⟩,⟨Z1514,(R Z5265 u96 96),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6703,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,Z6881,(R u1 Z92 1)⟩,⟨Z936,(R Z4853 u96 96),Z7744,Z936⟩,⟨(R u102 Z1963 102),(R Z5436 u42 42),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2673 u36 36),Z6248,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u102 Z277 102),Z3733,Z7028,(R u102 Z277 102)⟩,⟨Z1148,Z4986,Z1148,Z1148⟩,⟨Z2119,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2119,Z2119⟩,⟨Z2871,Z6464,Z2871,Z2871⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3966,Z7339,(R (R Z483 u26 26) u42 42)⟩,⟨Z1399,(R Z5146 u96 96),Z1399,Z1399⟩,⟨Z2303,(R Z5851 u42 42),Z2303,Z2303⟩,⟨Z3117,Z6588,Z3117,Z3117⟩⟩,⟨⟨Z683,(R (R Z4572 u36 36) u100 100),Z7613,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5316 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u128 128),Z6042,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3272 63),(R Z6737 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z146,Z3601,Z6926,Z146⟩,⟨Z970,(R Z4886 u42 42),Z7827,Z970⟩,⟨Z1980,(R (R Z5472 u36 36) u100 100),Z1980,Z1980⟩,⟨(R u49 Z2712 49),Z6288,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R Z7100 u74 74),(R u79 Z334 79)⟩,⟨(R u24 Z1188 24),(R (R Z5018 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5750 u96 96),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6496,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4116,Z7380,(R u79 Z556 79)⟩,⟨Z1429,Z5179,Z1429,Z1429⟩,⟨Z2343,Z5915,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6622,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4736,Z7639,(R Z723 u74 74)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5350 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2528 113),Z6074,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,Z6782,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,Z6827,(R u1 Z15 1)⟩,⟨Z758,(R Z4773 u96 96),Z7688,Z758⟩,⟨Z1871,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1871,Z1871⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6125 u74 74),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3661,Z6979,(R Z193 u100 100)⟩,⟨Z1016,Z4919,Z1016,Z1016⟩,⟨Z2039,(R Z5607 u96 96),Z2039,Z2039⟩,⟨(R Z2778 u38 38),Z6338,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z392,Z3830,(R Z7129 u74 74),Z392⟩,⟨(R Z1259 u26 26),(R Z5076 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2238,(R (R Z5781 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨(R Z612 u74 74),(R Z4299 u86 86),Z7451,(R Z612 u74 74)⟩,⟨Z1494,Z5218,Z1494,Z1494⟩,⟨(R u102 Z2388 102),Z5987,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3211,Z6675,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z6852,(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R (R Z4803 u36 36) u100 100),Z7718,(R u79 Z793 79)⟩,⟨(R u102 Z1951 102),(R Z5406 u86 86),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2636 113),(R Z6152 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,Z6999,(R u65 Z239 65)⟩,⟨Z1084,(R Z4946 u86 86),Z1084,Z1084⟩,⟨Z2095,(R Z5691 u42 42),Z2095,Z2095⟩,⟨(R u127 Z2837 127),Z6436,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R Z7163 u74 74),(R u1 Z426 1)⟩,⟨Z1364,Z5124,Z1364,Z1364⟩,⟨Z2280,Z5836,Z2280,Z2280⟩,⟨(R u58 Z3073 58),Z6560,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4472 u96 96),Z7586,(R u79 Z656 79)⟩,⟨(R Z1525 u26 26),(R (R Z5272 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2454,Z6014,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6716,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R Z6890 u74 74),(R u1 Z104 1)⟩,⟨Z941,(R Z4857 u96 96),Z7751,Z941⟩,⟨(R u102 Z1967 102),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2684,Z6255,Z2684,Z2684⟩⟩,⟨⟨(R u102 Z288 102),Z3741,(R Z7057 u74 74),(R u102 Z288 102)⟩,⟨Z1171,(R Z4991 u96 96),Z1171,Z1171⟩,⟨Z2128,(R (R Z5733 u42 42) u96 96),Z2128,Z2128⟩,⟨(R u24 Z2878 24),Z6472,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4012 u36 36) u100 100),Z7345,(R u15 Z518 15)⟩,⟨Z1403,(R (R Z5152 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2315,Z5855,Z2315,Z2315⟩,⟨(R Z3122 u128 128),Z6595,(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨Z689,(R (R Z4588 u36 36) u100 100),Z7620,Z689⟩,⟨Z1629,(R Z5323 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z6056,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z6742 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3615,Z6935,(R Z164 u36 36)⟩,⟨Z978,Z4895,Z7846,Z978⟩,⟨Z1990,(R Z5491 u42 42),Z1990,Z1990⟩,⟨(R u113 Z2727 113),Z6305,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7104 u74 74),(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),(R Z5040 u42 42),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2189,(R (R Z5763 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u49 Z2930 49),Z6508,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z567,(R Z4148 u96 96),Z7412,Z567⟩,⟨(R u90 Z1436 90),Z5188,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2348,Z5935,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6636,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4747,Z7649,(R u15 Z741 15)⟩,⟨(R u102 Z1755 102),(R Z5359 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z6791,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z6833,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4786 u86 86),Z7694,(R u15 Z762 15)⟩,⟨Z1891,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1891,Z1891⟩,⟨(R u49 Z2597 49),(R Z6130 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,Z6984,(R u1 Z200 1)⟩,⟨Z1046,(R Z4926 u96 96),Z1046,Z1046⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5615 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),Z6344,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z401,Z3847,(R Z7134 u74 74),Z401⟩,⟨(R u90 Z1265 90),(R (R Z5081 u42 42) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2248,(R (R Z5785 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u63 Z3037 63),Z6542,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z616,(R Z4304 u86 86),Z7469,Z616⟩,⟨Z1499,(R (R Z5237 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2393,Z5992,Z2393,Z2393⟩,⟨(R (R Z3225 u122 122) u128 128),Z6682,(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3534,Z6864,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R Z4828 u36 36) u100 100),Z7725,(R u90 (R u82 Z904 82) 90)⟩,⟨(R u102 Z1955 102),(R Z5411 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2656,(R Z6162 u74 74),Z2656,Z2656⟩⟩,⟨⟨Z255,Z3716,Z7016,Z255⟩,⟨(R u24 Z1091 24),(R Z4951 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2105 u42 42),Z5706,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z2847 127),Z6441,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R Z7170 u74 74),(R u65 Z450 65)⟩,⟨Z1376,Z5134,Z1376,Z1376⟩,⟨(R Z2289 u100 100),(R Z5841 u42 42),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u58 Z3085 58),Z6570,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4536 u96 96),Z7591,(R u79 Z660 79)⟩,⟨(R u90 Z1545 90),(R (R Z5276 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2470,Z6020,Z2470,Z2470⟩,⟨(R u127 Z3261 127),Z6721,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R Z6895 u74 74),(R u65 Z118 65)⟩,⟨Z951,(R (R Z4862 u36 36) u100 100),Z7764,Z951⟩,⟨(R u102 Z1971 102),(R Z5461 u96 96),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2694 u100 100),Z6266,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3747,(R Z7074 u74 74),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R Z5007 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,(R Z5739 u96 96),Z2134,Z2134⟩,⟨Z2891,Z6480,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z531 15),Z4052,Z7351,(R u15 Z531 15)⟩,⟨Z1413,(R (R Z5156 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,Z4688,Z7627,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2516 49),Z6062,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,(R Z6746 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z172,Z3620,Z6960,Z172⟩,⟨(R u24 Z988 24),Z4900,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2002,Z5499,Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6311,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3795,(R Z7114 u74 74),Z353⟩,⟨(R u24 Z1196 24),Z5049,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2203,(R (R Z5767 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z6516,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z581,(R (R Z4213 u36 36) u100 100),Z7429,Z581⟩,⟨Z1452,(R Z5195 u86 86),Z1452,Z1452⟩,⟨Z2364,Z5956,Z2364,Z2364⟩,⟨Z3177,Z6644,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4751,Z7663,(R u79 Z745 79)⟩,⟨Z1783,(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),Z1783,Z1783⟩,⟨Z2541,Z6088,Z2541,Z2541⟩,⟨Z3380,Z6812,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6818,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4761 u42 42),Z7671,(R u79 Z750 79)⟩,⟨Z1808,(R (R Z5369 u86 86) u96 96),Z1808,Z1808⟩,⟨(R u49 Z2547 49),(R Z6106 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z181,Z3639,Z6968,Z181⟩,⟨(R u82 Z1000 82),Z4909,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2024,Z5595,Z2024,Z2024⟩,⟨Z2753,Z6322,Z2753,Z2753⟩⟩,⟨⟨Z366,Z3811,(R Z7120 u74 74),Z366⟩,⟨(R u24 Z1201 24),Z5054,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2217,(R (R (R Z5772 u36 36) u42 42) u100 100),Z2217,Z2217⟩,⟨(R u58 Z2976 58),Z6525,(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨Z599,(R Z4264 u86 86),Z7439,Z599⟩,⟨Z1471,(R Z5203 u86 86),Z1471,Z1471⟩,⟨(R u102 Z2376 102),Z5968,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u58 Z3188 58),Z6656,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z6839,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4793 u86 86),Z7709,(R u15 Z767 15)⟩,⟨Z1897,(R (R Z5397 u42 42) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2622 113),(R Z6139 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3689,Z6989,(R u65 Z221 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4935,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u102 Z2060 102),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2801 u86 86),Z6416,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z406,Z3860,(R Z7148 u74 74),Z406⟩,⟨(R Z1287 u81 81),(R Z5086 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5818 u42 42),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3056 127),Z6551,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4328 u96 96),Z7575,(R u15 Z622 15)⟩,⟨Z1508,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6696,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z6872,Z88⟩,⟨Z922,(R (R (R Z4849 u36 36) u96 96) u100 100),Z7738,Z922⟩,⟨(R u102 Z1960 102),(R Z5416 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2670 u36 36),Z6242,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3726,Z7023,(R Z272 u38 38)⟩,⟨(R u24 Z1130 24),Z4964,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2113,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2113,Z2113⟩,⟨Z2859,Z6456,Z2859,Z2859⟩⟩,⟨⟨(R Z480 u26 26),Z3885,Z7332,(R Z480 u26 26)⟩,⟨Z1392,(R (R Z5141 u42 42) u96 96),Z1392,Z1392⟩,⟨(R Z2294 u100 100),(R Z5847 u42 42),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3105,Z6584,Z3105,Z3105⟩⟩,⟨⟨Z678,(R Z4551 u96 96),Z7603,Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5311,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u128 128),(R Z6032 u74 74),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R u63 Z3269 63),Z6728,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,Z6921,(R u65 Z130 65)⟩,⟨(R Z966 u81 81),(R (R Z4867 u36 36) u100 100),Z7812,(R Z966 u81 81)⟩,⟨(R u102 Z1976 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2700,Z6282,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R Z7097 u74 74),(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),(R (R (R Z5014 u36 36) u42 42) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2173,(R Z5747 u96 96),Z2173,Z2173⟩,⟨(R (R Z2910 u88 88) u128 128),Z6487,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4104,Z7368,(R u79 Z550 79)⟩,⟨(R u90 Z1423 90),(R Z5176 u42 42),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2339,Z5890,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6616,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z720 u74 74),Z4728,Z7635,(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5346 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6068,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6775,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z6824,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4767,Z7682,(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6120 u74 74),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3645,Z6976,(R Z190 u100 100)⟩,⟨(R u82 Z1010 82),Z4916,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2029,(R Z5604 u96 96),Z2029,Z2029⟩,⟨Z2775,Z6330,Z2775,Z2775⟩⟩,⟨⟨Z383,Z3817,(R Z7125 u74 74),Z383⟩,⟨(R u24 Z1206 24),Z5070,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2229,(R (R Z5777 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u58 (R (R Z2989 u26 26) u42 42) 58),Z6534,(R u58 (R (R Z2989 u26 26) u42 42) 58),(R u58 (R (R Z2989 u26 26) u42 42) 58)⟩⟩,⟨⟨Z609,(R (R Z4288 u42 42) u86 86),Z7445,Z609⟩,⟨Z1490,(R Z5207 u86 86),Z1490,Z1490⟩,⟨(R u102 Z2383 102),Z5980,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u58 Z3196 58),Z6667,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z6844,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z4797 u86 86),Z7714,(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),(R (R Z5401 u42 42) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2633 113),(R Z6148 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3694,Z6994,(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),(R (R Z4941 u86 86) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2076,(R Z5661 u96 96),Z2076,Z2076⟩,⟨(R u63 Z2821 63),Z6428,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R Z7154 u74 74),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R Z5092 u36 36) u100 100),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨Z2274,Z5824,Z2274,Z2274⟩,⟨(R u127 Z3063 127),Z6556,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4432 u36 36) u100 100),Z7582,(R u79 Z646 79)⟩,⟨Z1515,(R Z5266 u96 96),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6010,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6704,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,(R Z6885 u74 74),(R u1 Z100 1)⟩,⟨Z937,(R Z4854 u96 96),Z7745,Z937⟩,⟨(R u102 Z1964 102),Z5441,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2678,Z6250,Z2678,Z2678⟩⟩,⟨⟨(R u102 Z282 102),Z3735,Z7031,(R u102 Z282 102)⟩,⟨Z1155,Z4987,Z1155,Z1155⟩,⟨Z2121,(R (R Z5725 u42 42) u96 96),Z2121,Z2121⟩,⟨(R u24 Z2872 24),Z6466,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z3987 u86 86),Z7340,(R (R Z484 u26 26) u42 42)⟩,⟨Z1400,(R (R Z5149 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2304,(R Z5852 u42 42),Z2304,Z2304⟩,⟨(R (R Z3118 u122 122) u128 128),Z6590,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z684,(R (R Z4576 u36 36) u100 100),Z7614,Z684⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2505 u128 128),Z6043,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R u63 Z3273 63),(R Z6738 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z158,Z3604,Z6928,Z158⟩,⟨(R u24 Z975 24),Z4890,Z7828,(R u24 Z975 24)⟩,⟨Z1983,Z5484,Z1983,Z1983⟩,⟨(R u49 Z2717 49),Z6300,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7101 u74 74),(R u79 Z335 79)⟩,⟨(R u24 Z1189 24),(R (R Z5019 u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5751 u96 96),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6500,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u86 86),Z7381,(R u79 Z557 79)⟩,⟨Z1430,Z5182,Z1430,Z1430⟩,⟨Z2344,Z5918,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6623,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4738,Z7640,(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5352 u86 86) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2530 113),Z6076,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z6783,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z6829,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z4774 u36 36) u100 100),Z7689,(R u15 Z759 15)⟩,⟨Z1885,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1885,Z1885⟩,⟨Z2594,(R Z6126 u74 74),Z2594,Z2594⟩⟩,⟨⟨Z194,Z3663,Z6980,Z194⟩,⟨(R Z1021 u88 88),Z4920,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2040,(R (R Z5611 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2779 u38 38),Z6340,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z394,Z3842,(R Z7130 u74 74),Z394⟩,⟨(R Z1260 u26 26),(R (R Z5077 u86 86) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2240,(R (R Z5782 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u63 Z3019 63),Z6539,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z613 u74 74),(R Z4300 u86 86),Z7456,(R Z613 u74 74)⟩,⟨Z1495,Z5219,Z1495,Z1495⟩,⟨(R u102 Z2389 102),Z5988,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3212,Z6676,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z6854,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4810,Z7721,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1952 102),(R Z5407 u86 86),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2645,(R Z6156 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z244,Z3703,Z7007,Z244⟩,⟨Z1085,(R Z4948 u86 86),Z1085,Z1085⟩,⟨Z2096,Z5701,Z2096,Z2096⟩,⟨(R u127 Z2840 127),Z6437,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R Z7165 u74 74),(R u65 Z446 65)⟩,⟨Z1366,Z5126,Z1366,Z1366⟩,⟨Z2281,(R Z5838 u42 42),Z2281,Z2281⟩,⟨(R u58 Z3074 58),Z6562,(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4516 u36 36) u96 96) u100 100),Z7588,(R u79 Z657 79)⟩,⟨(R Z1526 u26 26),(R (R Z5273 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2465,Z6015,Z2465,Z2465⟩,⟨(R u127 Z3258 127),Z6718,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R Z6891 u74 74),(R u65 Z115 65)⟩,⟨Z948,(R Z4858 u96 96),Z7752,Z948⟩,⟨(R u102 Z1968 102),(R (R Z5457 u42 42) u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2686,Z6256,Z2686,Z2686⟩⟩,⟨⟨(R u102 Z291 102),Z3743,(R Z7066 u74 74),(R u102 Z291 102)⟩,⟨Z1174,Z4999,Z1174,Z1174⟩,⟨Z2130,(R (R Z5734 u42 42) u96 96),Z2130,Z2130⟩,⟨Z2880,Z6473,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z519 15),Z4037,Z7346,(R u15 Z519 15)⟩,⟨Z1404,(R (R Z5153 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨(R (R Z3123 u122 122) u128 128),Z6602,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z690,Z4637,Z7621,Z690⟩,⟨Z1659,(R Z5324 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2512 49),Z6058,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3319,(R Z6743 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3616,Z6940,(R Z165 u36 36)⟩,⟨Z979,Z4896,Z7849,Z979⟩,⟨Z1996,(R Z5493 u42 42),Z1996,Z1996⟩,⟨(R u113 Z2731 113),Z6306,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R Z7105 u74 74),(R u79 Z344 79)⟩,⟨(R u24 Z1193 24),Z5045,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2191,(R (R Z5764 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u49 Z2932 49),Z6510,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z576,(R (R Z4152 u36 36) u100 100),Z7413,Z576⟩,⟨Z1440,Z5189,Z1440,Z1440⟩,⟨Z2351,Z5942,Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z6638,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4748,Z7650,(R u79 Z742 79)⟩,⟨(R u102 Z1756 102),(R Z5360 u86 86),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2535 113),Z6082,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z6834,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z4787 u86 86),Z7695,(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),(R Z5391 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2598 49),(R Z6131 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z6985,(R u1 Z201 1)⟩,⟨Z1048,(R (R Z4927 u36 36) u100 100),Z1048,Z1048⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5616 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2790,Z6404,Z2790,Z2790⟩⟩,⟨⟨(R Z402 u88 88),Z3848,(R Z7135 u74 74),(R Z402 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5082 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2249,(R (R Z5786 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3045 127),Z6543,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z617 u74 74),(R Z4308 u86 86),Z7470,(R Z617 u74 74)⟩,⟨Z1500,Z5244,Z1500,Z1500⟩,⟨(R u102 Z2394 102),Z5994,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R (R Z3226 u122 122) u128 128),Z6683,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z6865,(R u65 Z65 65)⟩,⟨(R u90 (R u82 Z905 82) 90),Z4835,Z7727,(R u90 (R u82 Z905 82) 90)⟩,⟨(R u102 Z1956 102),(R Z5412 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2658,(R Z6163 u74 74),Z2658,Z2658⟩⟩,⟨⟨Z261,Z3719,Z7017,Z261⟩,⟨(R u24 Z1092 24),Z4953,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2107 u42 42),(R (R (R Z5709 u36 36) u96 96) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2849 127),Z6444,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,Z7296,(R u65 Z452 65)⟩,⟨Z1382,Z5135,Z1382,Z1382⟩,⟨(R Z2290 u100 100),(R Z5843 u42 42),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u58 Z3086 58),Z6571,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z669,(R Z4540 u96 96),Z7592,Z669⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5295 u42 42),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2477,Z6022,Z2477,Z2477⟩,⟨(R (R u127 Z3263 127) u128 128),Z6724,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z6896 u74 74),(R u65 Z126 65)⟩,⟨Z952,(R (R Z4863 u36 36) u100 100),Z7766,Z952⟩,⟨(R u102 Z1972 102),(R Z5462 u96 96),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2696 u100 100),Z6268,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z7075 u74 74),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5008 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z5741 u96 96),Z2135,Z2135⟩,⟨Z2897,Z6482,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z539 79),(R Z4060 u86 86),Z7354,(R u79 Z539 79)⟩,⟨Z1414,Z5166,Z1414,Z1414⟩,⟨Z2327,Z5864,Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6610,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,Z4704,Z7628,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5341 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6063,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z6767,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3632,Z6961,Z173⟩,⟨(R u24 Z989 24),Z4902,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2004,Z5503,Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z6312,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3797,(R Z7115 u74 74),Z354⟩,⟨(R u24 Z1197 24),Z5050,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2204,(R (R (R Z5768 u36 36) u42 42) u100 100),Z2204,Z2204⟩,⟨(R u113 Z2956 113),Z6519,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z585,(R (R Z4216 u36 36) u100 100),Z7430,Z585⟩,⟨Z1454,(R Z5196 u86 86),Z1454,Z1454⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5958 u74 74),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u58 Z3182 58),Z6646,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4752 u86 86),Z7664,(R u79 Z746 79)⟩,⟨Z1784,(R (R Z5365 u86 86) u96 96),Z1784,Z1784⟩,⟨(R u49 Z2542 49),Z6090,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z6813,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,Z6819,(R u1 Z6 1)⟩,⟨(R u79 Z751 79),Z4763,Z7678,(R u79 Z751 79)⟩,⟨Z1809,(R (R Z5370 u86 86) u96 96),Z1809,Z1809⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6108 u74 74),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨Z184,Z3641,Z6969,Z184⟩,⟨Z1004,(R Z4910 u96 96),Z1004,Z1004⟩,⟨Z2025,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2025,Z2025⟩,⟨Z2762,Z6324,Z2762,Z2762⟩⟩,⟨⟨(R u24 Z369 24),Z3813,(R Z7121 u74 74),(R u24 Z369 24)⟩,⟨(R u24 Z1202 24),(R Z5057 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2218,(R (R Z5774 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u58 (R Z2986 u42 42) 58),Z6526,(R u58 (R Z2986 u42 42) 58),(R u58 (R Z2986 u42 42) 58)⟩⟩,⟨⟨Z600,(R Z4268 u86 86),Z7440,Z600⟩,⟨Z1478,(R Z5204 u86 86),Z1478,Z1478⟩,⟨(R u102 Z2379 102),Z5970,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u58 Z3190 58),Z6659,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z6840,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R Z4794 u86 86),Z7710,(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),(R (R Z5398 u42 42) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2623 113),(R Z6140 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3690,Z6990,(R u65 Z225 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4937 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u102 Z2070 102),(R (R Z5656 u42 42) u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2806,Z6420,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R Z7149 u74 74),(R u1 Z408 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5087 u86 86),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2269,(R Z5819 u42 42),Z2269,Z2269⟩,⟨(R u127 Z3057 127),Z6552,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4332 u36 36) u100 100),Z7576,(R u15 Z632 15)⟩,⟨Z1509,(R Z5263 u96 96),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6002,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z6701,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,Z6876,(R u1 Z89 1)⟩,⟨Z934,(R Z4851 u96 96),Z7739,Z934⟩,⟨(R u102 Z1961 102),(R Z5417 u86 86),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2671 u36 36),Z6244,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z273 u38 38),Z3727,Z7024,(R Z273 u38 38)⟩,⟨(R u24 Z1135 24),(R Z4980 u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2115,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2115,Z2115⟩,⟨Z2860,Z6458,Z2860,Z2860⟩⟩,⟨⟨(R Z481 u42 42),Z3886,Z7335,(R Z481 u42 42)⟩,⟨Z1393,(R Z5144 u96 96),Z1393,Z1393⟩,⟨Z2295,(R Z5848 u42 42),Z2295,Z2295⟩,⟨Z3106,Z6586,Z3106,Z3106⟩⟩,⟨⟨Z681,(R Z4552 u96 96),Z7610,Z681⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2502,Z6038,Z2502,Z2502⟩,⟨(R u63 Z3270 63),Z6729,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z6922,Z139⟩,⟨(R Z967 u81 81),Z4880,Z7813,(R Z967 u81 81)⟩,⟨Z1977,(R (R Z5470 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2706 49),Z6284,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7098 u74 74),(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),(R (R Z5015 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2183 u122 122),(R Z5748 u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2911 u88 88) u128 128),Z6488,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4108,Z7373,(R u79 Z551 79)⟩,⟨(R u90 Z1424 90),(R Z5177 u42 42),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2340,Z5910,Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z6618,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z721,Z4733,Z7636,Z721⟩,⟨Z1712,(R Z5348 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6070,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6777,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,Z6825,(R u1 Z10 1)⟩,⟨(R u79 Z755 79),(R Z4768 u86 86),Z7683,(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R (R (R (R Z5375 u36 36) u42 42) u86 86) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2573 113),(R Z6122 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3649,Z6977,(R Z191 u100 100)⟩,⟨(R u82 Z1011 82),Z4917,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2030,(R Z5605 u96 96),Z2030,Z2030⟩,⟨(R Z2776 u38 38),Z6332,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z386,Z3823,(R Z7126 u74 74),Z386⟩,⟨(R u24 Z1208 24),(R Z5073 u86 86),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2236,(R (R Z5778 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u58 (R (R Z2990 u26 26) u42 42) 58),Z6535,(R u58 (R (R Z2990 u26 26) u42 42) 58),(R u58 (R (R Z2990 u26 26) u42 42) 58)⟩⟩,⟨⟨Z610,(R Z4292 u86 86),Z7446,Z610⟩,⟨Z1491,(R Z5211 u96 96),Z1491,Z1491⟩,⟨(R u102 Z2385 102),Z5982,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3197,Z6668,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z6845,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R Z4798 u86 86),Z7715,(R u79 Z789 79)⟩,⟨Z1911,(R (R Z5402 u42 42) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2634 113),(R Z6150 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z6997,(R u65 Z237 65)⟩,⟨(R u24 Z1079 24),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2081 u100 100),(R Z5662 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2826 63),Z6430,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3868,(R Z7155 u74 74),(R u1 Z420 1)⟩,⟨Z1341,Z5099,Z1341,Z1341⟩,⟨Z2275,Z5826,Z2275,Z2275⟩,⟨Z3068,Z6558,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4460,Z7584,(R u79 Z647 79)⟩,⟨Z1516,(R Z5267 u96 96),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6011,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6713 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,(R Z6888 u74 74),(R u1 Z101 1)⟩,⟨Z938,(R Z4855 u96 96),Z7746,Z938⟩,⟨(R u102 Z1965 102),(R Z5443 u96 96),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2680,Z6252,Z2680,Z2680⟩⟩,⟨⟨Z284,Z3737,Z7032,Z284⟩,⟨Z1167,Z4988,Z1167,Z1167⟩,⟨Z2122,(R Z5728 u96 96),Z2122,Z2122⟩,⟨(R u24 Z2874 24),Z6468,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z3988 u86 86),Z7341,(R (R Z485 u26 26) u42 42)⟩,⟨Z1401,(R (R (R Z5150 u36 36) u42 42) u100 100),Z1401,Z1401⟩,⟨Z2312,Z5853,Z2312,Z2312⟩,⟨(R (R Z3119 u122 122) u128 128),Z6592,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z686,(R (R Z4580 u36 36) u100 100),Z7615,Z686⟩,⟨(R u24 Z1617 24),(R Z5319 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2509 49),Z6052,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6740 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z162,Z3613,Z6930,Z162⟩,⟨(R u24 Z976 24),Z4892,Z7830,(R u24 Z976 24)⟩,⟨Z1984,(R Z5489 u42 42),Z1984,Z1984⟩,⟨(R u49 Z2718 49),Z6302,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R Z7102 u74 74),(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),(R (R Z5020 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R (R Z5761 u36 36) u42 42) u100 100),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6503,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z562,Z4140,Z7393,Z562⟩,⟨(R u90 Z1434 90),Z5185,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2345,Z5930,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6624,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4740 u96 96),Z7641,(R u15 Z731 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2531 113),Z6078,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z6786,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z6831,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4781,Z7690,(R u15 Z760 15)⟩,⟨Z1886,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2595 49),(R Z6127 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,Z6982,(R u1 Z195 1)⟩,⟨Z1023,(R Z4921 u86 86),Z1023,Z1023⟩,⟨Z2050,(R (R Z5613 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2781,Z6342,Z2781,Z2781⟩⟩,⟨⟨Z397,Z3843,(R Z7132 u74 74),Z397⟩,⟨(R u90 Z1262 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,(R (R Z5783 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4301 u86 86),Z7463,(R Z614 u74 74)⟩,⟨Z1496,Z5221,Z1496,Z1496⟩,⟨(R u102 Z2391 102),Z5990,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3223,Z6678,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z6859,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4811,Z7723,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1953 102),(R Z5408 u86 86),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2647,(R Z6158 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3704,Z7012,Z247⟩,⟨Z1086,(R Z4949 u86 86),Z1086,Z1086⟩,⟨Z2102,Z5702,Z2102,Z2102⟩,⟨(R u127 Z2841 127),Z6438,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7167 u74 74),(R u65 Z447 65)⟩,⟨Z1369,(R Z5127 u96 96),Z1369,Z1369⟩,⟨Z2284,(R Z5839 u42 42),Z2284,Z2284⟩,⟨(R u58 Z3075 58),Z6563,(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4528 u42 42) u96 96),Z7589,(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R (R Z5274 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2466,Z6016,Z2466,Z2466⟩,⟨(R u127 Z3259 127),Z6719,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z6893 u74 74),(R u65 Z116 65)⟩,⟨Z949,(R (R Z4860 u36 36) u100 100),Z7761,Z949⟩,⟨(R u102 Z1969 102),(R Z5459 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2688,Z6260,Z2688,Z2688⟩⟩,⟨⟨(R Z294 u86 86),Z3745,(R Z7071 u74 74),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),Z5000,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,(R (R Z5736 u42 42) u96 96),Z2131,Z2131⟩,⟨Z2886,Z6474,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z524 15),Z4039,Z7349,(R u15 Z524 15)⟩,⟨Z1411,(R (R Z5154 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2319,Z5857,Z2319,Z2319⟩,⟨Z3124,Z6604,Z3124,Z3124⟩⟩,⟨⟨Z691,(R Z4664 u42 42),Z7624,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6059,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6744 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3618,Z6941,(R Z166 u36 36)⟩,⟨Z980,Z4897,Z980,Z980⟩,⟨Z1998,Z5494,Z1998,Z1998⟩,⟨(R u113 Z2732 113),Z6307,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7107 u74 74),(R u79 Z346 79)⟩,⟨(R u24 Z1194 24),Z5047,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2197,(R (R Z5765 u36 36) u100 100),Z2197,Z2197⟩,⟨(R u113 Z2952 113),Z6512,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z579,Z4168,Z7421,Z579⟩,⟨(R Z1445 u96 96),Z5191,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2352,Z5954,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z6640,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4749,Z7655,(R u79 Z743 79)⟩,⟨(R Z1762 u100 100),(R Z5361 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2537 113),Z6083,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,Z6808,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z6835,(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R Z4788 u86 86) u96 96),Z7703,(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R Z5393 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2607 49),(R Z6132 u74 74),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,Z6986,(R u1 Z206 1)⟩,⟨Z1063,Z4932,Z1063,Z1063⟩,⟨(R Z2054 u38 38),Z5644,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u102 Z2791 102),Z6408,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z403 u88 88),Z3849,(R Z7137 u74 74),(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),(R Z5083 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2252,(R (R Z5787 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u127 Z3049 127),Z6544,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,(R Z4309 u86 86),Z7472,Z618⟩,⟨Z1502,Z5245,Z1502,Z1502⟩,⟨Z2397,Z5996,Z2397,Z2397⟩,⟨(R Z3227 u128 128),Z6684,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3542,Z6866,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4836,Z7728,(R u90 (R u82 Z910 82) 90)⟩,⟨(R u102 Z1957 102),(R Z5413 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2665,(R Z6164 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R Z269 u38 38),Z3722,Z7018,(R Z269 u38 38)⟩,⟨Z1096,(R Z4955 u96 96),Z1096,Z1096⟩,⟨(R Z2108 u42 42),(R (R (R (R Z5710 u36 36) u42 42) u96 96) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2850 127),Z6450,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z455 u74 74),Z3882,Z7321,(R Z455 u74 74)⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨Z2291,(R Z5844 u42 42),Z2291,Z2291⟩,⟨(R u58 Z3087 58),Z6574,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z671,(R Z4544 u96 96),Z7593,Z671⟩,⟨Z1553,Z5299,Z1553,Z1553⟩,⟨Z2478,Z6023,Z2478,Z2478⟩,⟨(R u63 Z3265 63),Z6725,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3587,(R Z6897 u74 74),(R u65 Z127 65)⟩,⟨Z960,(R (R Z4864 u36 36) u100 100),Z7792,Z960⟩,⟨(R u102 Z1973 102),(R Z5463 u96 96),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2697 u100 100),Z6272,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R Z7079 u74 74),(R u15 Z309 15)⟩,⟨Z1181,(R Z5009 u96 96),Z1181,Z1181⟩,⟨Z2163,(R Z5742 u96 96),Z2163,Z2163⟩,⟨(R Z2906 u128 128),Z6483,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z543 79),Z4072,Z7359,(R u79 Z543 79)⟩,⟨(R Z1415 u26 26),Z5167,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2329,Z5867,Z2329,Z2329⟩,⟨(R u63 Z3136 63),Z6611,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z717,Z4709,Z7630,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2519 49),Z6064,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3326,Z6768,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3633,Z6965,Z175⟩,⟨Z990,Z4903,Z990,Z990⟩,⟨Z2009,Z5505,Z2009,Z2009⟩,⟨(R u113 Z2743 113),Z6314,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3799,(R Z7116 u74 74),(R u24 Z356 24)⟩,⟨(R u24 Z1198 24),Z5051,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2210,(R (R (R Z5769 u36 36) u42 42) u100 100),Z2210,Z2210⟩,⟨(R u113 Z2958 113),Z6520,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z586,Z4241,Z7432,Z586⟩,⟨Z1465,(R (R Z5197 u86 86) u96 96),Z1465,Z1465⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5959 u74 74),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u58 Z3183 58),Z6648,(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4757 u96 96),Z7668,(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5366 u42 42) u86 86) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6092,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3413,Z6814,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35109 ok35109)
