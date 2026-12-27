import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s20009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353267253326) (lf 57349) (lf 57349)) (node (lf 35737416622097) (lf 1062972122102333528) (lf 35737416622097) (lf 35737416622097)) (lf 16711950553) (lf 1958111)) (node (node (lf 1206973497100812292) (lf 1004418174752014344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 136352328261814) (lf 7969759141945038684196) (lf 136352328261814) (lf 136352328261814)) (lf 1876133) (lf 3359031)) (node (node (lf 712727) (lf 1004400584444756004) (lf 712727) (lf 712727)) (node (lf 178127595151364) (lf 101159633616944) (lf 178127595151364) (lf 178127595151364)) (lf 8855513644349823500462) (lf 3457393)) (node (node (lf 1826977) (lf 1004413779524010034) (lf 1826977) (lf 1826977)) (lf 1513262256791076880) (lf 136905775325369) (lf 138548935098396))) (node (node (node (lf 2483101701) (lf 8855446057362144362542) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376620322962) (lf 936823494652854280) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 68725987057693) (lf 17249050817)) (node (node (lf 9731956871) (lf 122604942295052) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 7453313358275015016484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712081637) (lf 3547567)) (node (node (lf 1269787) (lf 90166329573412) (lf 1269787) (lf 1269787)) (node (lf 1630345) (lf 114354578554928) (lf 1630345) (lf 1630345)) (lf 7852679251) (lf 3416479)) (node (node (lf 270353) (lf 1062972119954849848) (lf 270353) (lf 270353)) (lf 16174948497) (lf 16980598971) (lf 2031736))) (node (node (node (lf 4765048839) (lf 9150548944137946316878) (lf 4765048839) (lf 4765048839)) (node (lf 7852204053) (lf 738671705970737172) (lf 7852204053) (lf 7852204053)) (lf 106390194929471084095537232) (lf 3326217)) (node (node (lf 82209907429036952849072140) (lf 860278798225293332) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 139101174472891) (lf 7969930278730879074340) (lf 139101174472891) (lf 139101174472891)) (lf 16846250187) (lf 3260747)) (node (node (lf 51129237020685) (lf 1004421475300212774) (lf 51129237020685) (lf 51129237020685)) (node (lf 15772246155) (lf 6936804531906789441586) (lf 15772246155) (lf 15772246155)) (lf 13724936103172250681444) (lf 138548129792016)) (node (node (lf 15302172804) (lf 122610042732612) (lf 15302172804) (lf 15302172804)) (lf 133605361344659) (lf 139105067180221) (lf 138552827412566))) (node (node (node (lf 9731907717) (lf 1004384089891045384) (lf 9731907717) (lf 9731907717)) (node (lf 9076653869361651925158) (lf 6936777493816350752788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892581) (lf 3359007)) (node (node (lf 10403094675) (lf 972882532805312532) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 828755793683021866) (lf 1564847) (lf 1564847)) (lf 16980517101) (lf 3318163)) (node (node (lf 720662262378037388) (lf 6375899184) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 100949364644900102929465358) (lf 1098981670956597308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712130743) (lf 9150566924451595370512)) (node (node (lf 129205167022219) (lf 972888576562495562) (lf 129205167022219) (lf 129205167022219)) (lf 9076798002144061571270) (lf 974959) (lf 138550679928886)))) (node (node (node (node (lf 155659) (lf 136353804124246) (lf 155659) (lf 155659)) (node (lf 1369129474381430800) (lf 1099008059235991647) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 51133398278219) (lf 8658067569)) (node (node (lf 86321394720907) (lf 1062972116733624328) (lf 86321394720907) (lf 86321394720907)) (node (lf 16644571321) (lf 90164517273636) (lf 16644571321) (lf 16644571321)) (lf 6912794663) (lf 3522871)) (node (node (lf 12282159239) (lf 1004406082002976804) (lf 12282159239) (lf 12282159239)) (node (lf 1468229559387799623) (lf 945857082320945200) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 13577380161132323242064) (lf 3277173)) (node (node (lf 1826971) (lf 972882534818578482) (lf 1826971) (lf 1826971)) (lf 14027448465) (lf 136905641107641) (lf 7896134290838605381660))) (node (node (node (lf 2483200005) (lf 8855301948771138011194) (lf 2483200005) (lf 2483200005)) (node (lf 7852204083) (lf 828737102790721544) (lf 7852204083) (lf 7852204083)) (lf 1567320846287716380) (lf 17248952545)) (node (node (lf 13892706443) (lf 936825694683004940) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 9002839860469435924516) (lf 1548349) (lf 1548349)) (lf 136355549855972) (lf 3260741)) (node (node (lf 6107144219) (lf 1062972118612672548) (lf 6107144219) (lf 6107144219)) (node (lf 118761216065672) (lf 129749620391984) (lf 118761216065672) (lf 118761216065672)) (lf 16846332147) (lf 3383707)) (node (node (lf 6510092321) (lf 1004411581171810364) (lf 6510092321) (lf 6510092321)) (lf 1522266157846519826) (lf 16846250171) (lf 138550948364346))) (node (node (node (lf 13355786375) (lf 9150566958536455831630) (lf 13355786375) (lf 13355786375)) (node (lf 7852040213) (lf 738671707312914452) (lf 7852040213) (lf 7852040213)) (lf 1153045214564909264) (lf 3326221)) (node (node (lf 88520417976457) (lf 81370236190740) (lf 88520417976457) (lf 88520417976457)) (node (lf 138551351550138) (lf 9002983975657512042532) (lf 138551351550138) (lf 138551351550138)) (lf 1941613) (lf 3211601)) (node (node (lf 85837127663781805736280084) (lf 1004403883382341674) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906513099) (lf 9002857882564526833714) (lf 15906513099) (lf 15906513099)) (lf 139104933028069) (lf 119856431841296)) (node (node (lf 1324114369164140550) (lf 129757338239044) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 16443400341) (lf 139104664527037) (lf 136354475212896))) (node (node (node (lf 5033271307) (lf 1004396184519131144) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 7674674278363839266836) (lf 1515577) (lf 1515577)) (lf 1990887) (lf 3227941)) (node (node (lf 14161207443) (lf 1062930883168428052) (lf 14161207443) (lf 14161207443)) (node (lf 96718788228421268019740704) (lf 1098971775351783466) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7584211023) (lf 3473761)) (node (node (lf 846764701413179532) (lf 118760074313776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 113813078204559) (lf 936857579513495620) (lf 113813078204559) (lf 113813078204559)) (lf 16577781943) (lf 119857237147676)) (node (node (lf 128655344099466) (lf 945870277333106768) (lf 128655344099466) (lf 128655344099466)) (lf 1777753) (lf 2105595) (lf 131953878499386)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (node (lf 7718002739) (lf 6051198663690790535176) (lf 7718002739) (lf 7718002739)) (lf 1126021967331868874) (lf 8658034785)) (node (node (lf 9731940485) (lf 860277698176778252) (lf 9731940485) (lf 9731940485)) (node (lf 94905178124558541550665770) (lf 1062939679261065252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1892519) (lf 3506491)) (node (node (lf 5972860937) (lf 1004411579561197604) (lf 5972860937) (lf 5972860937)) (node (lf 14430101703) (lf 1098979471933243440) (lf 14430101703) (lf 14430101703)) (lf 16175194349) (lf 3424633)) (node (node (lf 1564815) (lf 1004406083345154104) (lf 1564815) (lf 1564815)) (lf 1843409) (lf 9445854497302812229816) (lf 1490998))) (node (node (node (lf 10000343173) (lf 8043744292016778559552) (lf 10000343173) (lf 10000343173)) (node (lf 3422855189) (lf 738667309266403340) (lf 3422855189) (lf 3422855189)) (lf 778327) (lf 3187075)) (node (node (lf 7600842263877932630150) (lf 972854491702034444) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094124061) (lf 8707709969688055742500) (lf 4094124061) (lf 4094124061)) (lf 7315742763) (lf 3211591)) (node (node (lf 12550643867) (lf 122606686961702) (lf 12550643867) (lf 12550643867)) (node (lf 1486246156383641610) (lf 1098987168514752560) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16577880243) (lf 8264843985735028801552)) (node (node (lf 12953329809) (lf 1099000917242314812) (lf 12953329809) (lf 12953329809)) (lf 14698602707) (lf 68727329366077) (lf 117661569302606))) (node (node (node (lf 13355901063) (lf 9150566962934502342742) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 828743699055116308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9445746397715736690848) (lf 3408153)) (node (node (lf 936836693155233932) (lf 105013293121556) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138551351550108) (lf 846767993437683750) (lf 138551351550108) (lf 138551351550108)) (lf 1639378441600868458) (lf 3359063)) (node (node (lf 86322065875085) (lf 972882534281707562) (lf 86322065875085) (lf 86322065875085)) (node (lf 15839396042) (lf 7674692312553558081592) (lf 15839396042) (lf 15839396042)) (lf 1135043461982863588) (lf 7895990169053459496976)) (node (node (lf 100067236438150) (lf 945864779774967878) (lf 100067236438150) (lf 100067236438150)) (lf 134154915823764) (lf 1153060609606910140) (lf 102266258800686))) (node (node (node (lf 10403029131) (lf 1004403881100640264) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023607) (lf 936830091722784788) (lf 66524816023607) (lf 66524816023607)) (lf 7852630117) (lf 3211559)) (node (node (lf 1220629) (lf 860278799299035172) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 828760191729549360) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175194343) (lf 3162467)) (node (node (lf 221199) (lf 134153237332016) (lf 221199) (lf 221199)) (node (lf 8781650092566125265038) (lf 1098992666072973380) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872528070710259515448) (lf 100066027552796)) (node (node (lf 131403384971431) (lf 1098992666073096272) (lf 131403384971431) (lf 131403384971431)) (lf 8120967257) (lf 2105535) (lf 117660629778496)))) (node (node (node (node (lf 80273610948740) (lf 7896071250339426730030) (lf 80273610948740) (lf 80273610948740)) (node (lf 102266796662930) (lf 738665108900970504) (lf 102266796662930) (lf 102266796662930)) (lf 9224371956382669815962) (lf 8657838145)) (node (node (lf 1171471) (lf 122604942131212) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 7674647265562168016932) (lf 103916399648923) (lf 103916399648923)) (lf 15503777959) (lf 3440961)) (node (node (lf 10330573028833030750228) (lf 1004418176631062564) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1035945575865442438) (lf 972880879511109680) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175177937) (lf 3539321)) (node (node (lf 270365) (lf 1004417078461595704) (lf 270365) (lf 270365)) (lf 15101206673) (lf 8255135803) (lf 1753174))) (node (node (node (lf 11074183301) (lf 9150593972437638709312) (lf 11074183301) (lf 11074183301)) (node (lf 4094107669) (lf 76970377740300) (lf 4094107669) (lf 4094107669)) (lf 1827031) (lf 3318163)) (node (node (lf 26939175837705) (lf 1098955282677751820) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389140541) (lf 7674737337554715590692) (lf 8389140541) (lf 8389140541)) (lf 15906726091) (lf 3342663)) (node (node (lf 14698111115) (lf 1004403883113906214) (lf 14698111115) (lf 14698111115)) (node (lf 15772278987) (lf 1098992666072973360) (lf 15772278987) (lf 15772278987)) (lf 9224480056519836713138) (lf 113259361976336)) (node (node (lf 160535408844804) (lf 114355585286212) (lf 160535408844804) (lf 160535408844804)) (lf 14698569875) (lf 114852675792889672658288700) (lf 136353267253326))) (node (node (node (lf 1140924423) (lf 9150593986731289870426) (lf 1140924423) (lf 1140924423)) (node (lf 135802102669491) (lf 972858889278455828) (lf 135802102669491) (lf 135802102669491)) (lf 876647) (lf 3391773)) (node (node (lf 3422724115) (lf 1004411578487455764) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 6936804525309719674918) (lf 516143) (lf 516143)) (lf 16175177963) (lf 3490139)) (node (node (lf 103914654638229) (lf 122607894986800) (lf 103914654638229) (lf 103914654638229)) (node (lf 15839346828) (lf 972878680487919672) (lf 15839346828) (lf 15839346828)) (lf 7986667575) (lf 8043744265628499492880)) (node (node (lf 1400875) (lf 1098987168514957382) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 1056863) (lf 138550143057966))) (node (node (node (lf 11476885643) (lf 1004411577682149384) (lf 11476885643) (lf 11476885643)) (node (lf 991289) (lf 6789149506826970382372) (lf 991289) (lf 991289)) (lf 7852564517) (lf 3195179)) (node (node (lf 10537312389) (lf 105014366699556) (lf 10537312389) (lf 10537312389)) (node (lf 21744091205) (lf 936846584397054000) (lf 21744091205) (lf 21744091205)) (lf 16040943791) (lf 3244397)) (node (node (lf 1319067) (lf 105015306387506) (lf 1319067) (lf 1319067)) (lf 53331750412305) (lf 13872528070710125068344) (lf 117658213859356)) (node (node (lf 1071961176664260774) (lf 1099000918718709842) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16711885015) (lf 2056383) (lf 138551351017536))))) (node (node (node (node (node (lf 90117) (lf 119861129461846) (lf 90117) (lf 90117)) (node (lf 62126769446959) (lf 1098997069152944216) (lf 62126769446959) (lf 62126769446959)) (lf 2040025) (lf 1958079)) (node (node (lf 1206980094371930122) (lf 1004421473286946824) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 136352328261814) (lf 801730896981262372) (lf 136352328261814) (lf 136352328261814)) (lf 16443613413) (lf 3408183)) (node (node (lf 5838921751) (lf 860288694903832612) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 891813885987192880) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 3482023)) (node (node (lf 1269911) (lf 936846585403932722) (lf 1269911) (lf 1269911)) (lf 1712335) (lf 17249018101) (lf 8855274910680699322396))) (node (node (node (lf 4630585349) (lf 9150593962542034059310) (lf 4630585349) (lf 4630585349)) (node (lf 4094107699) (lf 1098953083654111240) (lf 4094107699) (lf 4094107699)) (lf 1567320846489067610) (lf 17249018097)) (node (node (lf 11745239183) (lf 891789698409218060) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029082) (lf 7674674287159932289060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1974501) (lf 3178821)) (node (node (lf 1946378259) (lf 122606553104420) (lf 1946378259) (lf 1946378259)) (node (lf 1777873) (lf 115454224400432) (lf 1777873) (lf 1777873)) (lf 7852679219) (lf 3506557)) (node (node (lf 532513) (lf 1099000916973879352) (lf 532513) (lf 532513)) (lf 132506252353681) (lf 16846315739) (lf 2064508))) (node (node (node (lf 9597689991) (lf 9298122896727891165262) (lf 9597689991) (lf 9597689991)) (node (lf 4093943829) (lf 6567779561946705330196) (lf 4093943829) (lf 4093943829)) (lf 106390194929471084095537184) (lf 3178765)) (node (node (lf 82209907429036952849072136) (lf 1004393986301149204) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 139100906021021) (lf 936838888621211684) (lf 139100906021021) (lf 139100906021021)) (lf 16846250155) (lf 3359055)) (node (node (lf 51131384569877) (lf 1098983323579875366) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 7674674294856513683506) (lf 129207314800843) (lf 129207314800843)) (lf 139104933028083) (lf 95667175669776)) (node (node (lf 1368103) (lf 6376095812) (lf 1368103) (lf 1368103)) (lf 1089990970954113170) (lf 141304224719085) (lf 123159932829786))) (node (node (node (lf 79174032212100) (lf 738665112055087112) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 7674647256766074994708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925349) (lf 3440927)) (node (node (lf 12013707411) (lf 972858889748545556) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 846770192460939306) (lf 1581121) (lf 1581121)) (lf 16980484325) (lf 3375457)) (node (node (lf 846764701413228692) (lf 14965833776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 100949364644900102929432590) (lf 7969930291925018607676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880279) (lf 9150593946049359642640)) (node (node (lf 102266259726474) (lf 1004421477716131914) (lf 102266259726474) (lf 102266259726474)) (lf 9076798002144061571222) (lf 974943) (lf 105565599039546)))) (node (node (node (node (lf 1161938600137375748) (lf 138552827412566) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1466419) (lf 6051162634893771505672) (lf 1466419) (lf 1466419)) (lf 104576584825608357357961242) (lf 8658067553)) (node (node (lf 9731940491) (lf 1098953083654496264) (lf 9731940491) (lf 9731940491)) (node (lf 1531963) (lf 909817289648767012) (lf 1531963) (lf 1531963)) (lf 1958119) (lf 3359035)) (node (node (lf 14429642887) (lf 105014366863396) (lf 14429642887) (lf 14429642887)) (node (lf 1468220762757849094) (lf 972878680487821360) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13577380161132323242032) (lf 3309941)) (node (node (lf 1237135) (lf 1004421476105519154) (lf 1237135) (lf 1237135)) (lf 16174948559) (lf 17249018073) (lf 8043708243428550230044))) (node (node (node (lf 4630683653) (lf 8265069188806141919290) (lf 4630683653) (lf 4630683653)) (node (lf 4094058533) (lf 7674674271766769500168) (lf 4094058533) (lf 4094058533)) (lf 1826911) (lf 17248952513)) (node (node (lf 11745222791) (lf 945832893937762316) (lf 11745222791) (lf 11745222791)) (node (lf 4362575931) (lf 7674692301558441803812) (lf 4362575931) (lf 4362575931)) (lf 1925227) (lf 3293509)) (node (node (lf 6107389979) (lf 1098983323445657636) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 134148203774000) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 3506559)) (node (node (lf 10805813393) (lf 936852082962071612) (lf 10805813393) (lf 10805813393)) (lf 1522279351986053138) (lf 16846119099) (lf 113262583201856))) (node (node (node (lf 11208351879) (lf 9298140911126400680014) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950966112276) (lf 7674584206371291693076) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 1013431976446263456) (lf 3457297)) (node (node (lf 114909770817677) (lf 1004400583371014164) (lf 114909770817677) (lf 114909770817677)) (node (lf 1135012671898730652) (lf 1098968476817260580) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13429788193594314408036) (lf 3244369)) (node (node (lf 85837127663781805736280076) (lf 105014769516586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027415693) (lf 1098976173398458418) (lf 14027415693) (lf 14027415693)) (lf 16980582645) (lf 131951059927056)) (node (node (lf 100617059360903) (lf 134148203995204) (lf 100617059360903) (lf 100617059360903)) (lf 16443449493) (lf 1153060609606975724) (lf 138553498501216))) (node (node (node (lf 5033385995) (lf 105012487651336) (lf 5033385995) (lf 5033385995)) (node (lf 466999) (lf 8707691946493453205524) (lf 466999) (lf 466999)) (lf 1990891) (lf 3309861)) (node (node (lf 12013756563) (lf 1062972117538930708) (lf 12013756563) (lf 12013756563)) (node (lf 106115557171361) (lf 7969840210036866383914) (lf 106115557171361) (lf 106115557171361)) (lf 7584210991) (lf 3490145)) (node (node (lf 270359) (lf 6376095792) (lf 270359) (lf 270359)) (node (lf 8781650092566125297862) (lf 972886377069330500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577650871) (lf 123155772080156)) (node (node (lf 1053944579064422538) (lf 972891875097378896) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 66526963769431) (lf 2105591) (lf 136351925076026)))) (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 666607514862911496) (lf 102816619585683) (lf 102816619585683)) (lf 999919527894007962) (lf 8658034753)) (node (node (lf 10537279629) (lf 738667311078342668) (lf 10537279629) (lf 10537279629)) (node (lf 94905178124558541550665754) (lf 1098968476816900132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911047) (lf 3522875)) (node (node (lf 5973155861) (lf 1004413778584485924) (lf 5973155861) (lf 5973155861)) (node (lf 15503843527) (lf 891816085010481200) (lf 15503843527) (lf 15503843527)) (lf 132507192107217) (lf 3449251)) (node (node (lf 1826959) (lf 122607895085112) (lf 1826959) (lf 1826959)) (lf 1974481) (lf 2056315) (lf 1523770))) (node (node (node (lf 11074084997) (lf 8265105220901695832128) (lf 11074084997) (lf 11074084997)) (node (lf 7852154917) (lf 7674584201973245181964) (lf 7852154917) (lf 7852154917)) (lf 778319) (lf 3195139)) (node (node (lf 1187857) (lf 1004421473555382284) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 9002857874867945439268) (lf 8389107771) (lf 8389107771)) (lf 7181262891) (lf 3227975)) (node (node (lf 14698127515) (lf 860285396503117862) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188947978) (lf 972888576092618800) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16846315731) (lf 1179664)) (node (node (lf 15100813457) (lf 108858027065412) (lf 15100813457) (lf 15100813457)) (lf 16309215443) (lf 68727329235005) (lf 119860592590926))) (node (node (node (lf 13356032135) (lf 9298140915524447191126) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 846758097833033748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 843877) (lf 3424537)) (node (node (lf 936836693155233928) (lf 81370236354580) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 532543) (lf 891803990382477350) (lf 532543) (lf 532543)) (lf 1639378441399517284) (lf 3424599)) (node (node (lf 103914386186389) (lf 105015306240048) (lf 103914386186389) (lf 103914386186389)) (node (lf 13960298636) (lf 8707709980683172020280) (lf 13960298636) (lf 13960298636)) (lf 2023543) (lf 7896071233846752313360)) (node (node (lf 126456052433063) (lf 972886377539240006) (lf 126456052433063) (lf 126456052433063)) (lf 134154915823764) (lf 1139548161054703804) (lf 105564793733166))) (node (node (node (lf 11476770955) (lf 74773166587912) (lf 11476770955) (lf 11476770955)) (node (lf 8120639543) (lf 1098959680724041748) (lf 8120639543) (lf 8120639543)) (lf 7315693637) (lf 3309863)) (node (node (lf 172051) (lf 1004393987374891044) (lf 172051) (lf 172051)) (node (lf 9445602264933595545760) (lf 846774590507466800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175194319) (lf 3309923)) (node (node (lf 778267) (lf 134155384815664) (lf 778267) (lf 778267)) (lf 8781650092016033906830) (lf 113643749955258445950812216) (lf 102265050841116)) (node (node (lf 131403384971407) (lf 1004421478253002834) (lf 131403384971407) (lf 131403384971407)) (lf 1549304248956297302) (lf 2056439) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 8265105211006091182126) (lf 1089541) (lf 1089541)) (node (lf 133053390700723) (lf 738665110243147784) (lf 133053390700723) (lf 133053390700723)) (lf 68725987057755) (lf 17249050873)) (node (node (lf 5301739535) (lf 801717705861644300) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 9002812838871671652388) (lf 138001394393267) (lf 138001394393267)) (lf 16712081639) (lf 3473729)) (node (node (lf 10330573028832359645192) (lf 972867685371600932) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 14564335815) (lf 1098981670956531760) (lf 14564335815) (lf 14564335815)) (lf 17248952529) (lf 3187075)) (node (node (lf 2214830097) (lf 1004418177973239864) (lf 2214830097) (lf 2214830097)) (lf 16174948497) (lf 16980599027) (lf 1785946))) (node (node (node (lf 1105927) (lf 8043744299713359953998) (lf 1105927) (lf 1105927)) (node (lf 7852236857) (lf 1098955282677366796) (lf 7852236857) (lf 7852236857)) (lf 1827023) (lf 3350935)) (node (node (lf 44531361882121) (lf 860277698713649172) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311901) (lf 7969885242734605287460) (lf 68723839311901) (lf 68723839311901)) (lf 15906726059) (lf 3162443)) (node (node (lf 14698373275) (lf 122606687125542) (lf 14698373275) (lf 14698373275)) (node (lf 13893197963) (lf 1062964968028782640) (lf 13893197963) (lf 13893197963)) (lf 2007157) (lf 123154966773776)) (node (node (lf 1867941) (lf 122609505796164) (lf 1867941) (lf 1867941)) (lf 16309182611) (lf 114852675792889672121417788) (lf 138552290541646))) (node (node (node (lf 1140924421) (lf 9150666047623862812768) (lf 1140924421) (lf 1140924421)) (node (lf 101717107859607) (lf 1062930883168043028) (lf 101717107859607) (lf 101717107859607)) (lf 942183) (lf 3440925)) (node (node (lf 5570207763) (lf 1004413777510744084) (lf 5570207763) (lf 5570207763)) (node (lf 1581247) (lf 7969840207837843128358) (lf 1581247) (lf 1581247)) (lf 16980484331) (lf 3178845)) (node (node (lf 103914654638221) (lf 105015977410608) (lf 103914654638221) (lf 103914654638221)) (node (lf 15839395980) (lf 7674737348549831868472) (lf 15839395980) (lf 15839395980)) (lf 16712130803) (lf 8265105194513416765456)) (node (node (lf 1342130966160039946) (lf 1099000917913403462) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 48934106587207) (lf 1007735) (lf 102266795671606))) (node (node (node (lf 13624500363) (lf 909801897895477256) (lf 13624500363) (lf 13624500363)) (node (lf 8120705081) (lf 7674593222366639472676) (lf 8120705081) (lf 8120705081)) (lf 6778560549) (lf 3211569)) (node (node (lf 85771907383428) (lf 90166329212964) (lf 85771907383428) (lf 85771907383428)) (node (lf 21743837188) (lf 1062947375842476080) (lf 21743837188) (lf 21743837188)) (lf 16040911055) (lf 3309933)) (node (node (lf 1319063) (lf 97862910771250) (lf 1319063) (lf 1319063)) (lf 62127843434513) (lf 16712130805) (lf 123155772080156)) (node (node (lf 1071961176664260750) (lf 118760074346584) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15101272279) (lf 2023663) (lf 119860592590926))))) (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (node (lf 62125695688721) (lf 1098997064119607384) (lf 62125695688721) (lf 62125695688721)) (lf 16711950553) (lf 9445859000902036996286)) (node (node (lf 1206980094170578948) (lf 74773166784520) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16644513974) (lf 828752495148138532) (lf 16644513974) (lf 16644513974)) (lf 15906676901) (lf 3424567)) (node (node (lf 12282159251) (lf 1004403882979688484) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 909828284765110320) (lf 56630687948871) (lf 56630687948871)) (lf 62129856946225) (lf 3506545)) (node (node (lf 1269903) (lf 1004417078058942514) (lf 1269903) (lf 1269903)) (lf 15101206735) (lf 16712114393) (lf 8265006121918684200988))) (node (node (node (lf 2483134469) (lf 8855301946572114755638) (lf 2483134469) (lf 2483134469)) (node (lf 3825623077) (lf 6789203534629336137736) (lf 3825623077) (lf 3825623077)) (lf 1567305453124927516) (lf 17249018081)) (node (node (lf 13892722831) (lf 1004411577950584844) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150619963546) (lf 7969822192339821985828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2040037) (lf 3195205)) (node (node (lf 1946378251) (lf 1062954526426628132) (lf 1946378251) (lf 1946378251)) (node (lf 1712265) (lf 118753161936944) (lf 1712265) (lf 1712265)) (lf 7718199347) (lf 3539325)) (node (node (lf 794657) (lf 105015977476156) (lf 794657) (lf 794657)) (lf 1728595) (lf 16846315707) (lf 113261912113206))) (node (node (node (lf 10134560903) (lf 8265123242996786741326) (lf 10134560903) (lf 10134560903)) (node (lf 7852236837) (lf 6789140490831622602772) (lf 7852236837) (lf 7852236837)) (lf 106390194929471084095471648) (lf 3244301)) (node (node (lf 79724190736521) (lf 1004396185324437524) (lf 79724190736521) (lf 79724190736521)) (node (lf 139101174472861) (lf 9002947946860493013028) (lf 139101174472861) (lf 139101174472861)) (lf 15772246187) (lf 3457359)) (node (node (lf 51131384569869) (lf 105014769352746) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410416439435) (lf 9002839868166017318962) (lf 120410416439435) (lf 120410416439435)) (lf 16712114419) (lf 102264245534736)) (node (node (lf 56628003266567) (lf 14966030404) (lf 56628003266567) (lf 56628003266567)) (lf 16443449555) (lf 141304224719037) (lf 138553095848026))) (node (node (node (lf 1138699) (lf 1004392885984198664) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 9002812830075578630164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990885) (lf 3178789)) (node (node (lf 14161191059) (lf 1004421474092253204) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 93463052156970) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1135039063399416036) (lf 3408225)) (node (node (lf 846764701413228684) (lf 111063492804656) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 114912858300615) (lf 9002947960054632546364) (lf 114912858300615) (lf 114912858300615)) (lf 16577880247) (lf 1277980)) (node (node (lf 128655344124075) (lf 111057050501194) (lf 128655344124075) (lf 128655344124075)) (lf 9076798002144061472918) (lf 909407) (lf 113262180548666)))) (node (node (node (node (lf 1106053) (lf 131956025983066) (lf 1106053) (lf 1106053)) (node (lf 3959873587) (lf 6789032397843495747592) (lf 3959873587) (lf 3959873587)) (lf 138003407855819) (lf 8658067521)) (node (node (lf 10537246859) (lf 1099000913752653832) (lf 10537246859) (lf 10537246859)) (node (lf 33539064487979) (lf 936838887815643172) (lf 33539064487979) (lf 33539064487979)) (lf 2023655) (lf 3391803)) (node (node (lf 14429905047) (lf 122606552907812) (lf 14429905047) (lf 14429905047)) (node (lf 1468229558850871302) (lf 101161244229680) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 111225898279995991998988336) (lf 3252619)) (node (node (lf 1564823) (lf 1062972119552196658) (lf 1564823) (lf 1564823)) (lf 14027448465) (lf 17249018041) (lf 8043744272225569259548))) (node (node (node (lf 4630814725) (lf 7896134310629814681664) (lf 4630814725) (lf 4630814725)) (node (lf 4094058517) (lf 9002677717688710758412) (lf 4094058517) (lf 4094058517)) (lf 794719) (lf 17248821441)) (node (node (lf 13892706439) (lf 1004418175020449804) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026781) (lf 7969840206738331500580) (lf 35738222026781) (lf 35738222026781)) (lf 8255283307) (lf 3342661)) (node (node (lf 10537361555) (lf 1098968476817285156) (lf 10537361555) (lf 10537361555)) (node (lf 1486246157188972619) (lf 972886377069330480) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16443662515) (lf 3539327)) (node (node (lf 12953329821) (lf 972882535489667132) (lf 12953329821) (lf 12953329821)) (lf 1522279352254488594) (lf 2072701) (lf 117660629778496))) (node (node (node (lf 13355835527) (lf 8265123247394833252438) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 9002749779680795328532) (lf 1499191) (lf 1499191)) (lf 1153045214564909216) (lf 3490065)) (node (node (lf 720655664502898824) (lf 1004403881905946644) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1135012671898730652) (lf 9003074047650059616292) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13429788193594314408036) (lf 3162451)) (node (node (lf 85837127663780156267462668) (lf 122606955561002) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15906463885) (lf 9002947954557074407474) (lf 15906463885) (lf 15906463885)) (lf 16712114405) (lf 136349106503696)) (node (node (lf 127005875364007) (lf 134155384815684) (lf 127005875364007) (lf 127005875364007)) (lf 16376332498) (lf 9445872513900345131196) (lf 136355548954736))) (node (node (node (lf 5033517067) (lf 122604673695752) (lf 5033517067) (lf 5033517067)) (node (lf 8120639543) (lf 9002839851673342902292) (lf 8120639543) (lf 8120639543)) (lf 133056612319460) (lf 3326245)) (node (node (lf 14161240211) (lf 1098959680724262932) (lf 14161240211) (lf 14161240211)) (node (lf 141300197728441) (lf 936842186350690346) (lf 141300197728441) (lf 141300197728441)) (lf 7449731119) (lf 3514795)) (node (node (lf 778273) (lf 129755190755376) (lf 778273) (lf 778273)) (node (lf 8191291231262545068174) (lf 972888576092618820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2039929) (lf 138548935098396)) (node (node (lf 1433647) (lf 114355585384528) (lf 1433647) (lf 1433647)) (lf 6510288983) (lf 2105583) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 666607516205088776) (lf 133603213631667) (lf 133603213631667)) (lf 1126021967331868826) (lf 8657969249)) (node (node (lf 10537246853) (lf 1004392886252634124) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558541550600218) (lf 6789203550022498926628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040911015) (lf 3350935)) (node (node (lf 5973155849) (lf 936838888822538276) (lf 5973155849) (lf 5973155849)) (node (lf 13893165191) (lf 909830483788398640) (lf 13893165191) (lf 13893165191)) (lf 16175194321) (lf 3473785)) (node (node (lf 8191210140627507527822) (lf 1004411580903374904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1712273) (lf 8389615707) (lf 1572928))) (node (node (node (lf 10000375941) (lf 8855401031261475225664) (lf 10000375941) (lf 10000375941)) (node (lf 7852154901) (lf 801717702841729036) (lf 7852154901) (lf 7852154901)) (lf 1843423) (lf 3219847)) (node (node (lf 26939175854093) (lf 76972190040076) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570860061) (lf 936838887815807012) (lf 68723570860061) (lf 68723570860061)) (lf 16040960235) (lf 3260743)) (node (node (lf 14698111123) (lf 1004400584578973734) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694858) (lf 1098989367538040880) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16846315699) (lf 100065222246416)) (node (node (lf 15101075617) (lf 122608834625604) (lf 15101075617) (lf 15101075617)) (lf 14430134419) (lf 68726792364093) (lf 123159127523406))) (node (node (node (lf 7305658333200028598407) (lf 8855446079352376918102) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957927) (lf 81368424251412) (lf 101717107957927) (lf 101717107957927)) (lf 876645) (lf 3490073)) (node (node (lf 936836693155217544) (lf 122605479165972) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 516155) (lf 972868784883105830) (lf 516155) (lf 516155)) (lf 1639378441600868452) (lf 3490135)) (node (node (lf 103914386186381) (lf 122607492284464) (lf 103914386186381) (lf 103914386186381)) (node (lf 129756332376204) (lf 9002857885863061717048) (lf 129756332376204) (lf 129756332376204)) (lf 8121147479) (lf 7896134284241535614992)) (node (node (lf 126455515504774) (lf 108858027245638) (lf 126455515504774) (lf 126455515504774)) (lf 16376283284) (lf 1153060609204256956) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 122604673859592) (lf 13624254603) (lf 13624254603)) (node (lf 532537) (lf 9002947938064399990804) (lf 532537) (lf 532537)) (lf 7315693605) (lf 3326247)) (node (node (lf 237589) (lf 860280998322323492) (lf 237589) (lf 237589)) (node (lf 1153027620231151776) (lf 97861098684464) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16175194287) (lf 3178861)) (node (node (lf 188431) (lf 1004403883919212594) (lf 188431) (lf 188431)) (lf 1712209) (lf 13872496543863466033208) (lf 105563585773596)) (node (node (lf 131403384938639) (lf 1062964968028889170) (lf 131403384938639) (lf 131403384938639)) (lf 15101272279) (lf 2056431) (lf 131954281152576)))) (node (node (node (node (lf 872488965) (lf 8855401021365870575662) (lf 872488965) (lf 872488965)) (node (lf 133053122240658) (lf 801715503818473480) (lf 133053122240658) (lf 133053122240658)) (lf 53332555816989) (lf 17249050865)) (node (node (lf 5301985295) (lf 1004403881369075724) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393259) (lf 6936804524210208047140) (lf 138001394393259) (lf 138001394393259)) (lf 1974503) (lf 3506497)) (node (node (lf 10330573028833030750216) (lf 972882533879054372) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1712327) (lf 108856349327408) (lf 1712327) (lf 1712327)) (lf 1153054011731837136) (lf 3219847)) (node (node (lf 4362346525) (lf 972882535221231672) (lf 4362346525) (lf 4362346525)) (lf 16175079633) (lf 16980599019) (lf 1835104))) (node (node (node (lf 2617319431) (lf 8265105228598277226574) (lf 2617319431) (lf 2617319431)) (node (lf 3825508373) (lf 7674674273965792755724) (lf 3825508373) (lf 3825508373)) (lf 1843297) (lf 3211529)) (node (node (lf 44533509398541) (lf 738671709124853780) (lf 44533509398541) (lf 44533509398541)) (node (lf 8389107741) (lf 7969903257133114802212) (lf 8389107741) (lf 8389107741)) (lf 16040943819) (lf 3195211)) (node (node (lf 1286173) (lf 1004413778718703654) (lf 1286173) (lf 1286173)) (node (lf 15772377291) (lf 1062968266563715120) (lf 15772377291) (lf 15772377291)) (lf 8121131123) (lf 131951059927056)) (node (node (lf 15302172804) (lf 115455096930372) (lf 15302172804) (lf 15302172804)) (lf 133605361377491) (lf 139105067245805) (lf 123159664394326))) (node (node (node (lf 1188959098322862084) (lf 630578720997998600) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135802102669479) (lf 1098959680723877908) (lf 135802102669479) (lf 135802102669479)) (lf 942187) (lf 3490077)) (node (node (lf 5570453523) (lf 936830092729516052) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 936839987327434790) (lf 1564859) (lf 1564859)) (lf 139104396091621) (lf 3244381)) (node (node (lf 103914386137229) (lf 122608163455024) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695823) (lf 7748569360841078079544) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 8855401004873196158992)) (node (node (lf 1342130966965346314) (lf 936859779543466058) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 103367511432038939215151126) (lf 1007727) (lf 117659958689846))) (node (node (node (lf 7453250302387237781643) (lf 1004413776705437704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136902151184567) (lf 7969741127546529169444) (lf 136902151184567) (lf 136902151184567)) (lf 1941733) (lf 3309873)) (node (node (lf 1237015) (lf 122606552743972) (lf 1237015) (lf 1237015)) (node (lf 178127595151364) (lf 1098976173398310960) (lf 178127595151364) (lf 178127595151364)) (lf 16040911023) (lf 3342701)) (node (node (lf 1319055) (lf 122607492431922) (lf 1319055) (lf 1319055)) (lf 62128917192721) (lf 16712130777) (lf 131951865233436)) (node (node (lf 1071961176664227982) (lf 1062968272133914712) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16711885015) (lf 2023647) (lf 123159127523406))))) (node (node (node (node (node (lf 90119) (lf 131955757547606) (lf 90119) (lf 90119)) (node (lf 62126769446929) (lf 129749620613212) (lf 62126769446929) (lf 62126769446929)) (lf 1794139) (lf 8658067577)) (node (node (lf 1206980094371930116) (lf 1062924286098661384) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 136352328261814) (lf 846766893926055972) (lf 136352328261814) (lf 136352328261814)) (lf 16443547813) (lf 3506487)) (node (node (lf 14429642899) (lf 860290893927120932) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 936849882931986480) (lf 47834057990151) (lf 47834057990151)) (lf 62129722499121) (lf 3539313)) (node (node (lf 1564827) (lf 1004418177570586674) (lf 1564827) (lf 1564827)) (lf 16174948559) (lf 16712114361) (lf 8855301932278463594524))) (node (node (node (lf 4630618117) (lf 9150449851752004452406) (lf 4630618117) (lf 4630618117)) (node (lf 3825623061) (lf 6936804508817045258248) (lf 3825623061) (lf 3825623061)) (lf 12839492374438441861148) (lf 17249018049)) (node (node (lf 11745222795) (lf 909804096918732812) (lf 11745222795) (lf 11745222795)) (node (lf 9224227823600260169882) (lf 8707691955289546227748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2040049) (lf 3227973)) (node (node (lf 3959660571) (lf 1062939679261450276) (lf 3959660571) (lf 3959660571)) (node (lf 1777801) (lf 6174572592) (lf 1777801) (lf 1777801)) (lf 16577896691) (lf 3359103)) (node (node (lf 6509830161) (lf 122608163520572) (lf 6509830161) (lf 6509830161)) (lf 1522279352254513235) (lf 16846250203) (lf 123157516910646))) (node (node (node (lf 11208302727) (lf 8855419053356566134862) (lf 11208302727) (lf 11208302727)) (node (lf 7852236821) (lf 6936714443421567451156) (lf 7852236821) (lf 7852236821)) (lf 106390194929471083827036192) (lf 3293453)) (node (node (lf 114908697059469) (lf 105013292957716) (lf 114908697059469) (lf 114908697059469)) (node (lf 105565801365660) (lf 8707836070477622345764) (lf 105565801365660) (lf 105565801365660)) (lf 9224444023324234301610) (lf 3490127)) (node (node (lf 85835946946058649289785356) (lf 1004400584847409194) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1053962173398212746) (lf 7674692309255023198258) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16980549875) (lf 105562780467216)) (node (node (lf 1324114368627269638) (lf 129749620613188) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 14564352149) (lf 141304224653501) (lf 131956428636256))) (node (node (node (lf 2885787659) (lf 1004393985495842824) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 6936804515414115024916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925351) (lf 3195173)) (node (node (lf 12013723795) (lf 81370236551188) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288176160) (lf 972870983906361386) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1957999) (lf 3440993)) (node (node (lf 846763051944411276) (lf 122609505796144) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 131405532717255) (lf 8707836083671761879100) (lf 131405532717255) (lf 131405532717255)) (lf 16577781975) (lf 117658213859356)) (node (node (lf 128654538793098) (lf 1062960569982378058) (lf 128654538793098) (lf 128654538793098)) (lf 9076798001593970114710) (lf 115457138689183988937637950) (lf 123157785346106)))) (node (node (node (node (lf 1138821) (lf 131956428636256) (lf 1138821) (lf 1138821)) (node (lf 3959840787) (lf 630578719186059272) (lf 3959840787) (lf 3959840787)) (lf 120410684874907) (lf 8658034801)) (node (node (lf 86321394720901) (lf 666609717040283660) (lf 86321394720901) (lf 86321394720901)) (node (lf 94902964506261946789871642) (lf 972867685371478052) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1892551) (lf 3440955)) (node (node (lf 3825377289) (lf 891802892548751396) (lf 3825377289) (lf 3825377289)) (node (lf 1468229559387742214) (lf 1062950674377408560) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 13577380161132323012656) (lf 3375481)) (node (node (lf 1826967) (lf 1099000916571226162) (lf 1826967) (lf 1826967)) (lf 132505178595473) (lf 16711884985) (lf 1425454))) (node (node (node (lf 9463472261) (lf 8043708263219759530048) (lf 9463472261) (lf 9463472261)) (node (lf 7852236851) (lf 738667307924226060) (lf 7852236851) (lf 7852236851)) (lf 778331) (lf 3162371)) (node (node (lf 13892968591) (lf 972882532268441612) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311931) (lf 846766896073637924) (lf 68723839311931) (lf 68723839311931)) (lf 7315742795) (lf 3162439)) (node (node (lf 10537361547) (lf 1099000915631702052) (lf 10537361547) (lf 10537361547)) (node (lf 1486237360290619402) (lf 1062958370958917680) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16577880275) (lf 85771570872336)) (node (node (lf 15100813469) (lf 1062952873400983612) (lf 15100813469) (lf 15100813469)) (lf 12470512453668972421138) (lf 68727329366109) (lf 123158187999296))) (node (node (node (lf 11208417415) (lf 8855419057754612645974) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 801722100888240148) (lf 31339772796967) (lf 31339772796967)) (lf 1153045214564843680) (lf 3375385)) (node (node (lf 936828446616682632) (lf 1004406080929234964) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138551150198940) (lf 828753594659766310) (lf 138551150198940) (lf 138551150198940)) (lf 1639371844329750628) (lf 3277139)) (node (node (lf 85837127663781805736230924) (lf 936842187357421610) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906513037) (lf 846777889579302968) (lf 15906513037) (lf 15906513037)) (lf 16980549861) (lf 138548129792016)) (node (node (lf 127005875298439) (lf 936857580520210502) (lf 127005875298439) (lf 127005875298439)) (lf 14497235092) (lf 1153060609606975676) (lf 100067235512366))) (node (node (node (lf 9597722763) (lf 1004400582565707784) (lf 9597722763) (lf 9597722763)) (node (lf 4362543159) (lf 9002857866071852417044) (lf 4362543159) (lf 4362543159)) (lf 1876069) (lf 3162407)) (node (node (lf 14161436819) (lf 1099000914557960212) (lf 14161436819) (lf 14161436819)) (node (lf 869299194305118368) (lf 972870983906525226) (lf 869299194305118368) (lf 869299194305118368)) (lf 16175194347) (lf 3539297)) (node (node (lf 221207) (lf 129749620613168) (lf 221207) (lf 221207)) (node (lf 8781650092566125297806) (lf 972891874627551300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259515480) (lf 95667980976156)) (node (node (lf 26941189349415) (lf 1062963868517261392) (lf 26941189349415) (lf 26941189349415)) (lf 8120901719) (lf 2105567) (lf 113262583201856)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (node (lf 133602945163411) (lf 9002677715489687502856) (lf 133602945163411) (lf 133602945163411)) (lf 1126021967331803290) (lf 8657969217)) (node (node (lf 702640716170477700) (lf 105012756086796) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 6936777502612443775012) (lf 103916399648939) (lf 103916399648939)) (lf 16577781927) (lf 3408193)) (node (node (lf 10330428900450144256008) (lf 1004417077119418404) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 15503909063) (lf 936852081955274800) (lf 15503909063) (lf 15503909063)) (lf 17248952557) (lf 3506553)) (node (node (lf 1318945) (lf 1004413779926663224) (lf 1318945) (lf 1318945)) (lf 16175079633) (lf 8389615675) (lf 1687630))) (node (node (node (lf 11074117765) (lf 9150548936441364922432) (lf 11074117765) (lf 11074117765)) (node (lf 4094107685) (lf 828739301008605196) (lf 4094107685) (lf 4094107685)) (lf 1827035) (lf 3285391)) (node (node (lf 26939175854089) (lf 1062926485121916940) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362575901) (lf 972867685371641892) (lf 4362575901) (lf 4362575901)) (lf 16846266603) (lf 3293511)) (node (node (lf 12550627467) (lf 860288695038050342) (lf 12550627467) (lf 12550627467)) (node (lf 14698537163) (lf 972891874627551280) (lf 14698537163) (lf 14698537163)) (lf 16309182643) (lf 105562780467216)) (node (node (lf 1351717) (lf 111057050353732) (lf 1351717) (lf 1351717)) (lf 16309248211) (lf 114852675792889672658419772) (lf 131955220676686))) (node (node (node (lf 1122313) (lf 9150666042126304673878) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 936830091722620948) (lf 101717107957911) (lf 101717107957911)) (lf 942181) (lf 3375389)) (node (node (lf 1204243) (lf 891794096455729172) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 1098969576328527910) (lf 516151) (lf 516151)) (lf 139104396091627) (lf 3277145)) (node (node (lf 88521223348365) (lf 105015708942384) (lf 88521223348365) (lf 88521223348365)) (node (lf 129756332376204) (lf 936849882932084792) (lf 129756332376204) (lf 129756332376204)) (lf 8121147447) (lf 8043708236831480463376)) (node (node (lf 126456052375686) (lf 1062958370959122502) (lf 126456052375686) (lf 126456052375686)) (lf 16376332436) (lf 1056887) (lf 136351119769646))) (node (node (node (lf 11476787339) (lf 891787499385962504) (lf 11476787339) (lf 11476787339)) (node (lf 8120705081) (lf 9003074038853966594068) (lf 8120705081) (lf 8120705081)) (lf 7852564549) (lf 3162411)) (node (node (lf 10537312403) (lf 1004396186398179364) (lf 10537312403) (lf 10537312403)) (node (lf 1153027620231119008) (lf 909824986230177840) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040943823) (lf 3195245)) (node (node (lf 86441664369572614215221262) (lf 1004406082942500914) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 62128917192783) (lf 13872528070710259286072) (lf 113260167282716)) (node (node (lf 855780147877691534) (lf 1062972121699680338) (lf 855780147877691534) (lf 855780147877691534)) (lf 1777879) (lf 2056415) (lf 136352327729216)))) (node (node (node (node (lf 1409359877) (lf 9150548926545760272430) (lf 1409359877) (lf 1409359877)) (node (lf 133053390676114) (lf 828737101985349640) (lf 133053390676114) (lf 133053390676114)) (lf 68725718605853) (lf 17249050849)) (node (node (lf 9731956875) (lf 76972189843468) (lf 9731956875) (lf 9731956875)) (node (lf 7010609527555859234970) (lf 7305739405685070168100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2040039) (lf 3522881)) (node (node (lf 10330573028833030733832) (lf 1004421475165995044) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1777863) (lf 111055641018416) (lf 1777863) (lf 1777863)) (lf 1990771) (lf 3391869)) (node (node (lf 6509830173) (lf 1004421476508172344) (lf 6509830173) (lf 6509830173)) (lf 15101206673) (lf 16980599003) (lf 1966192))) (node (node (node (lf 4764803079) (lf 8855401038958056620110) (lf 4764803079) (lf 4764803079)) (node (lf 7852204069) (lf 936825693676273676) (lf 7852204069) (lf 7852204069)) (lf 53332555800657) (lf 3293449)) (node (node (lf 44533509398537) (lf 1004392886789505044) (lf 44533509398537) (lf 44533509398537)) (node (lf 106115557187741) (lf 7748569349845961801764) (lf 106115557187741) (lf 106115557187741)) (lf 16040943787) (lf 3244363)) (node (node (lf 33537050976269) (lf 1004418176765280294) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698504331) (lf 1098997064119550000) (lf 14698504331) (lf 14698504331)) (lf 8389599349) (lf 136349106503696)) (node (node (lf 15302172804) (lf 122609640030276) (lf 15302172804) (lf 15302172804)) (lf 120410953375891) (lf 139105067245757) (lf 131955757547606))) (node (node (node (lf 9731907719) (lf 1004379691844468744) (lf 9731907719) (lf 9731907719)) (node (lf 135801968418983) (lf 6789203541226405904404) (lf 135801968418983) (lf 135801968418983)) (lf 1594336947366314084) (lf 3522845)) (node (node (lf 10134659219) (lf 1004418175557320724) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 972868784883269670) (lf 1564855) (lf 1564855)) (lf 16175177957) (lf 3277149)) (node (node (lf 6936696433977169445004) (lf 12818350128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535523139655) (lf 9002947957855609290808) (lf 44535523139655) (lf 44535523139655)) (lf 16712130775) (lf 9150548910053085855760)) (node (node (lf 102816082649227) (lf 1004418179181199434) (lf 102816082649227) (lf 102816082649227)) (lf 103367511432038939215052822) (lf 1007711) (lf 131953610063926))) (node (node (node (lf 1155085) (lf 936823495659749384) (lf 1155085) (lf 1155085)) (node (lf 12886417590) (lf 6789167521225479897124) (lf 12886417590) (lf 12886417590)) (lf 2007269) (lf 3424565)) (node (node (lf 450583) (lf 860285396368900132) (lf 450583) (lf 450583)) (node (lf 178127595151364) (lf 846777889042399280) (lf 178127595151364) (lf 178127595151364)) (lf 16040714415) (lf 3285391)) (node (node (lf 1564833) (lf 1004411580500721714) (lf 1564833) (lf 1564833)) (lf 1513271053890756686) (lf 16712130745) (lf 136349911810076)) (node (node (lf 8781505959233624260750) (lf 1062968266563772504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843417) (lf 2023615) (lf 131955220676686))))))
set_option maxRecDepth 524288 in
private def p20009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8434646638e52198a319c7290c651b4639486d08d871ca4361468b8e521a2a340c7290d011bce37f87088dbf1bfc36f46d78dfe1b5a36ec70d0db91b2e38686ca8d7f1c3435f46458e1a1912364c71d0d9119ee38e867a88bf1c6c22f462f8e3618ba366c71b0d99179e39685e68de31cac2f346638e4e179a22fc6f108bd1986379845e82ef198c0bb46338cc205da005c633001518be317800a8cb3067c21684450dca1c8432c812702921c7c2cb85b90dc61ca43458235052531ce1a3836506b50a3e16a828e85270b54149429585aa0a52205c42f08150f7621883dc87bf10c41ef436388660d8a221c42d08851106216844098a706a46294ba3886e2e8a1cec43507390bde0da82f698670b746194c0b834e302a5efc61917bd31c60d88c12980314dc6004c6f835e2f6a095c2d502552f9621b8be4974f0b845d341f985c207e2208c43708210db621d836c86d710ec1b5437188760dc2130c2df04c1099616f826484cf0b7c13342a785ba0a9a150c2dd05410a7e16e829e87cf10e41f343e588720f921f1c43907c5098e16f826297030b745c043e188720f82178c2db05e10bce16d82f285df0b6c1774b8389e62e0a20cc4370831105621b8414882710dc2094417886e105a225c4350895112621a8448889f10d42274c6d890a00da635c487037d30460d68c10976f10e45db4bc585be2f12634c47f0aa1319e0498c1298cb034c02581d498c70464630c6e70ca71c4c3294c5f872a033a62ec47f0952316e23485508dab1bb436a46858e261a12385c6ab0e1531660d682f498af012c05581d483eb18140fa819498ab014c24c8318815702ac053801898a710b430c8442889b0ffc2264c5185c2028c5d34c4f89222ff4626c00d03ad312e0cf86ef0292197e350865e98931ccc103879e888f10b42234c4789e213bc2364c458dce1c463898710988712442544c41808e30fe0188062987b17ac2f985ca987710e42b3831707c90a8e16e82a2987300540314c37808e075a61ac497092a1812619c5a1054518fe370863e986312440e942a585ba0a92617c2dd0b420a92616c13102c930ae262807b03d130a6303853f0b7107f617081fc984f0b6c0d682ee984b121c0e04c2383f2308627e84f908d9114603381dc873b0e74314845085ef18b417b4a0d941a287c05d8a36941b02f405f8a0c983f18242dc4c1d804e0bf2318c4730962019c01386308d571b843554c1b890617242a84b8589322e120ffc5f90bea17cc0e68267031607fa60cc62d0732113a60bc6210ba1143e37487030e02143a60ac62d036a0bd2609c0a301a130461628c0f8c420bd2606c60d05c9302e216861506fa1112604c1b105e90bf623982fc980f167430d8604980b10ec21c831897df06cc5f74c038c5a300a06ac57f0b1a1812067c0d502fa033a0dfc039037d300e21a81b508a1300607783c284a30b5c128463d8c7a1a925ffc023003a28fa5fec48103792f7e1698bde97f7008c17e4bf9890200de01b81bc97ef10e40858019025a06525fac6e517e71c8432c4ba587e22e922cec59d0b3611b25f8c1b117df028c0694bed897a14025f5c2db0c4e09f417b4be985b60bda5f3c47f0b0e12a21b7c43b015e0dba5f2c5a3076e10525f1c42d03522f7c2228be18d3a1bae37686ea97bf06a4174412b8b3204ac1494bdd85ba16a4277860497b710d42264bd9886e0b742d5860497af14dc077821c82d3028c0d880cc82cf059c0bc81689793117c5e484d297ab1224020830e8c7b1c7431e463989ea147217fcbd50cd618e43558b5909022a9401682fe97ab2d642408aa5005a11bc0dc4bd3873e162a5e8c5a10c092f3e37c8668979b16bc2694bcb8d5e1a8a5e4c6f50e361bc25e3c09702a2055c0ca4bc385fa134c35386f98e1a1be20adc15b0192025a17fc46f05fd19de5e186768c63077433b86310d460c025e2c56b021a098a35dc6bb17871c6c3514bc1804e2efe23d81b8977b11dc01583009777145c2888604977314d42d5821e976f15ac08683e2976b1aec38d8642976715ec2c18604976304042aa811d175f15dc5d6c6550dda1c5a5d5c387175313cc28e4ba789ea07f25d2c2d701fe155c12985770d021ca43874ba38b3e10525d0c48103752e7e03980968b1710d4228457d8afa162c3024b9d89222e6e12d84d5809e075a268c4d508aa13425ccc0df01f5175625784d281bf038406f819486df13fc1b741fb85c207ea1b9c43b09fe0dca2e9c5d30bd217525cbc10b032919d621d836e8c7718ec33a46b78dc21ada5cac71b0d751abe31886ae97271c6c33b4b918c6a1af25c7c0030d9f12c40ed46b188120f6c41d46378c6e1b3a31ac6350d6128c600e8a308ce31c7433841f785c207da33cc6710e3a19e2337c71b0cdd2e36374864b8e06192a5c5c1ab011e0582085c107021600625c4c109020a006217ac2db05e92e1e23e851c970b014c0eb4b83886e0e1c19b836e97030afc0d682f485cf0b4c1734b7f81c60872413c27904ea09ac4134b7d81c62dee296821c96f305ec0c18164968b05f40c2816496832d145a08b79156608945a44b45968a08ec111823715352dd65ba823b046e2a4a5bcc229047e2a5a5bbca8704662bca5a0cb41168b2d14117824515292d16554822b16892dd6542824516212d0654e8b4104662d525b9c1a905c9) (ReplayFast.packedGroup 6 0x172657c02d08f632ba6bac78f04021e525d6c1011a862eb408c4d73817201726b8c46b0aa10206033808083d7131403d81ea998333043434d6f87e221323b1c6370d691d6e1f783f10eb51d7e3af83ed0ec5191e03486468cd701a404242cd8b5a0b32323c66b0c8e02126b6c2dd05be03bc29b8220899b1be426641e385ba0b840f14d6b85ba0b8465d4d6982ba0b1a6b3c52d043524de16e817f030e0b6c49b4d658b960b226b1cccf010919a6033808488a312c422846458c8a19a24a1c589050524de0b082c683c701cc0f149338a4a03741d548f185be0b6c13f48c19ac624cc16f82db118223c41128d649183358c49982df05b6359c4a182350452230449b81bf094a0a026b3cd6312660b7c16d8c6b1182089c6b2c27f126d30960198c249ac70b7416f821b0432344c232852d002223040de8943049223c20e8c2df05c2011c0e843dd87de0f72370c2b90dc135860168caf85f232bc0dc45318a6a14c26afca6916be092455143a383660e8c314858a9abb05f433a4d17834e026c68b84469ab7024c0d58164975f15540808611034a2ebc08c4d59827616ac20a4d578c36152c2c846898c161a226aac09f01420062637c62518dd354e2b482669aa3182c20d844497a706cc5e94d4f83fa32c42f68b809a9b10840a543dd820215541ee45e18dce1ba438887010bc215da6a5c693088517862f085089a930f141f34d4784e603fc2ab82529a8b04341f3411d834a04726a1c5550ae51f7607f81010fb903b607680e9032935061d883e098c3318408b4d3f8c2206941f8811c97e30e545f8460d83460ae4306827505c934f616e81310329338e05684f319c534ee09882a49a7304cc69bc33d082d34d604a835a9a6717a42d285a9170e11b23b0c84906f21d82698c093019d34ae27f80af06e11c2e6958812882711dc180870b0a81040e08184129a5f344c5a04d2d80e634a2695c81106fa1d32694c4bb03cd349e0f3807700e60342692c13118652f8e2318485001e0d1c1ac465b971a030232bc02f012d05de1d883e2816f10b41f6810117c6111a05ac12705aa066c05b8147016a02e40bb8653022d02de32d86570ca618cc05b81169a47120c2a84d2187720f3a68fc4c303d1347607a81990291346e2ca85ba9a3308cc5114d1786c21b1636286e89a2b04b407b81608257083409545e78206179a689c0e30431303608683e48d13110c60685b88bcf10c416a8559041a094434485e6867f02ac0fe4175867e0ec42f98414818705d406144138ab2094219fc3b108260f8c19f810a9a230dbc6158c229a1f0e446014c938722324a686c01501f5342619b8d0898f331e40a34d0b8cba0522684c5e90bda341e20b8d05830a19d2681c65302ed340601a8b9e99ff00d404b46598842196267ec2d50d1618cc14980fd0416098a67dc185082d308e0578c2299f3020467bc6490d5931ee01f8c7b060133d6356830099930b746644cf380622f3400c4cf1806233be5e6806299db06140694ceb8a760e941e94ce9866e0ffc225844902f217a420b4ce7890e06ea672c033090a0702671c31506e133865c4828499bf197434e4cdd82fa0bd2109c1cb04260062604c62b1811336e096812f003133661f483e4981f06c46074cd78266059266ac12d01ee058a669c44718c2047a668c5eb0be61742667c6490df9333627085d09997158c3024cc98b4a0a8c298c5310c09331e0d68cc58c560bd2661c69d19831bac2234cbf876210542f983e2997b10843058444997712ec0f2444f8c52113a65cc6ff0d2d2e0e5c18337015a02a420983b9003132de0d78c92852b02640b882948e0b1c14286411d888e318408e4cb5812a03e40b04cb386560d82658c1f703fa13e40f44c978b3e325a644c61f191132be33686ac995b2e241324cab813a0d8a654c61f19170e4464546ed836a1bb263ec4e918f932961c88ca4994f02840694ca587fe300a392c62918ed197e32f87249947151c2e54ca1808e075264fc49103a9113e0d7844e993b18a46444c9b890a06ea64cc133082d325e1d88410992b13241ad4c9387fe112a5e7cbcf09a532460d7844c991f0cdc646c13b0b56105a645c3ff089132260da844c852b0a540ec81fa85cf185c1734c87814607ea642c07f06560d62641c4e31903153c2e54c7f8146319a63ec09b06c11c1e34f870698f718bc3514c7997e6194263bc1b308991c16382844698eb195434e47058dd61c12633c4f503f5308e27f81fa983318dc3544c0d8dfe1b9217bc2db05ed00e601c8bfc97c718cc3714bcd808601140ca4bc7891e2ec623e84a8974b004c0314b7388fa310a396c31107c91cae0198bfc8e532a2423b8a928e4f13d40fc46938d261bba390c0ef0a6e087a38fc07f019d07d617081f48e3b00d45e3471b85c2308a389c3ef17611c362388bcc85a70b4c5f1470984e62e92381c1ad18cd113621a844c8ddb10d460c46e185a630320adc02f02b50ba616982e8888b10b4222425385ae094a148c2d505211b661698b7285cb0b4c17246a180560bea1b0c43306c11a7e350869e8d271a8434946898d421a2232ec6ed0cb91b1e37686c68d2b1bb436c464d8dda193232ac6ed0ca919b634a866c8c931a5432446418d2a1902323c6e10c8d1c0638187008d8b1c0c362467f8e2619fa369c7130da51bfe390871e8d1b)) (q (ReplayFast.packedGroup 6 0xec41e64aa7888e1b9c32986850e22381c08c82350ae5246e023804504cd201630881a507e2111a256c00d1b310c16182879e873f024400c4305890212b41cf85ed17d205ec5f8847f08de139c2fd8e5309fe12943d085b50c1e2a9c7208323063a0f94182439f890212b4252839e8e2709d43ca45b584f21e82256c4810b6a394425284ad064a0c841938c03100a141c3898ac0900b300c56387138f420a141f883ef181a2012256c2eb159612b229ec3f107de2012256cacd094a1e84307847f04d211bc27382851c820c8c18e8ab1181a13fc182c7330f321e5c0d0843107de1554389891b15922adc55d857700b614f4182870f0602198c35184ad08bd39062838e4115892b3623f8acd094a1e84720c5f50bda390272bc81107da202272ac155012d2ac623184610a020e347294679806a2ac20e3c679038d1ade33986b717a9394e39982050f1d394625282889c9f06a4661439f8f4238bc7228aa70a0e2a8c191839f05fe39361f8879c9c9702fc31e4e49873e2fba723c01f143538f60d18e3c9c8b09ec3ca4e438c06180410e821b0532039c0ca4c6398c6111a720c53f1c3d38fe3ca82030f1d38f61f88cc29c771e4413987a09c73180c300815d173138de05c863c9c6b02942804c5398a638ce5f086d89987186466186d897e306c45f44acb88c611845f88501014a0e240694ab182ba03ec00b80968e871d0c10282030e8d1d0e3e982070e8516d6558847f0b692abe3ce83ed0f3116d62fa85ed0b9a12042da8aae810f155c2bb4083810e000c04145b58f4616d42d88aca955f12042fa85ed0b9a2abc5594e3197962fea557caaf0f451ffe1bc87fe955f16bc5574e2f8e66081c3ca4e2d988a111a558c47f1561388605181f6956338845584e2b85721e8a284c6e90e021422710c5f50bda17347104ab189022ac2714c2010fa91fb671482b905561fb2714c7e305661fe2713c0a30356034a712c179030a0332711c1ab02bd38862f687a305720af43ca8c590ec9387e64187a29c3b1e8c3b282bb0f29386e03c81e69c3307c40f24c498126312462c8794975b0fbc5d64cd3834a334a699c5f51a6502de0d280b69b4b11c46d24d1786f2345a6a6c19f1a99196615986589bf3122c6fc414b883a052a70bc02503711d7e16e875e9c2b009c18047098c221c22709c62b17d136362798d8c941f00b45074cbd833e32f2226c61f08991b6630c86d899d30e146744c6f880231ba671c38b19c538460bc818501a1383e16482d102620a9a367c0670d9d383623b83009c170cec054836c981b15ac6064e09891612343024e078aae0942702c07300de07ea701c4450d8a0d8a700c133082937fe0d7844a9bfb17ec2fa8539188d0ef62d18133077a10526fdc4bd068d37e625a847d08d9013602681949bef37dc1188249169937de53a823314c537d6298821e9be710ec05281949a870fac6a1424b841a092a6f8c4f708d91c0e1cd870285a718641694def81360dec27483629bdb01cc0f44deb8bda17d42e542f3835a0bca0a5c129029537a60cf81488297067c0a54d438c22350a6f3c6ef0d3e2f7a6f2c249046a24026f1c3db1265378629583c29bbf07ec0ea4ddd8a5a1542368c6d10e1d050e4918143121136266c48901048625da6c4c231045a24226bec4091b1235f26edc0170022025a6ecc0010601375e6d185f70bde062421b843b0ba20a9425c821f002e0d1a6e0c439087637026eac54b05a1133626686a69ba701cc0f34dd1886e10ec6e7c075068d37363578bd49b9710244cb4dc9823231d663a82e49b4b16bc2a0470d9b4a1c326e3c0e301f537161af830c9b8712ec0f44dc191e631544884dbf8f2a06a430c82e917c2314a6dec6bb060133d621c84371b1d021601380850c9233d26ddc4bb09c936e620489069b6f038c10f4cf78cd233dc17e4db58c6e366a186c04109120c326d9c43708760d7c204878a9b630bd41444daf834a18442218c450aed35be21a8439086e0fbc6b74dad820206941f6860b18c6110a6d5c6bb05f936a623982f89b4f11ac1e14da58df61aac60e4da3886e10ec6d0c07b098a0d1a6cfc0e31b3b14b410f4d9b8d520bea6ccc013012d32e665c85b69b2f121c01b4d95887210dc6004d9385ea0a0a6c8c61506fa143c60545b9835218642ca841b05721b8465c85b89b1f03941e14485890a06fa227c5ab02760a921cbc397089d36361c5837097a331142b9475f8c3a2f423adc75b0ebd362e02081c68d1b1a341494d8988ba0eb26c3c4050739361612a81d69a8b15ac6a24a0f804a0084507492b98320c02111ccaf044524960f7896891a3088c65788d0921722442b948d1844636144bc823111a1241e06e8525075923fe23d88f5805a0c02448c69f0e31088e6c282231122240c47f8907045e24ac16f82db1177161c14148919b0a23fc485889105ba0b6c47a8d69117523d64488d8711ea08d449548f58df60b7416d81e3059223d42d685c9124a11cc269c4b109a5361e01582dd05b61aac11a892b0592172417e8924844723fc6c3889111760b7416d82231ad2241a6c3c22711fd36166b682dd05be344c10d852d07a9360e33781c69b030b7416f8d669aff0b7416f8d128e1b12c43864d7d80d210241994d7b804206e26bccb910661230646082df05c230c26bbc15d19fd18f601183010c7a) (q (ReplayFast.packedGroup 6 0x194c5f98cd9023119c6210853f0ae715cc221463f891612a22ebc503001638ba2bccbe50e9115d61888e5887eb0fd45ed44fd89f637c2267c27505c7068c171430787f632c2171c0f5056e372216bc54508d908260868267029a2edc0b4c31f1a89053629b846c80b309c4043400b89ea002c6cc814d09ea1e7c005812102d213fc2f685fb0f3a1e5c610837700b2100c2a2827f0b21016602c87a082d3002c27f81210bea17b427385fb0f2a1e743cb8c210c2e068c1bb8253155e1e6463a86ef0d3e05a43d084030a8a1644134860d19c2330c3d184c9099d05a63ca81a31c8a048e71486e70e220fc42aa857681e70c64028826680b3391455387908017002c2f68c7709ea1e7c2f6800b17e209a405982e309fa13fc0f681210f3a1e5c1048c21034a18541bb867d0c7e03cc201854504fa016455787dd023a318c02b80f502d2048c3b240f384d21e8414280f30f32094e1fb8e4081e7069471486e70da6194c1f8855502020f7c69f8119060e007c02e40b782160f92005cca5001501ae2bc85d70ae9002e72d85ed0bf6397420185450b2209a413e800a80b317d42f685fb076639641f18539170a05ec0c5810703ee0bd414b8218801713d43ce81a509fe1ffc72d81ed09ce1e7c3cb87330f22185404d82d701fe397c3cc8aaf1b06156405b8c751a2e0474079801f00d61b9c02c800b0da61a14338825307bd397e1d983cc9cbb13d427e81210951396e0908c209cb30fdc1d983e09c830ecc5db47ff9c821ffa72bc74d04021f5a220c53f0c221102129c30504a5110622085738dce1b9438886ff0ae6176c6144e5580ee079a729c65f029138f613d8e3c98cb32846324e398fb208043fc4e33852e07926fbc0f51bed38a61f88611088d35d66ba87329c3f04341334121894604826fbc2bd1ca9179e3d187930f221e743cc85970c16179a6c5c1b517b5334e0d284470dca2fcc07a8c6319a605bc05c81468b6f16dc08c4c4b989611126c1c79d0f2e18541bb84470dce194c3ee81188fff1ffc3a54d4f834a068439d4d4d9bee2b145258235153116de29f86070ca2195437f87170b6e176c2b946b78d6e0c126a3c1790829346e40a877d1a07108415d8c5299c30ddc0d2850899830fa4658c3910891320607f8e06989318446244c798aaa0f7a624c1a5189131d630a844698c3066463c81189893351c1f88cc08e871d0c3a58b8f9c521fd2090c47d02411c8e01a8e388dfb02445c445098c2a1424223467b9a060462333c1a301ea0adc63a811a8a7b03ac0ca44cf855217321dfc10d04c90e7e5c986ce86c3360c332432b8962133c37a86fd172619b45c781b8860b12246c541f58a7a395a0a5c0eb156d04860908c61072a0d6a096ce3f0f3d04961bb879c824717b40d882f5011205540d885ed17e2028c0fa8d4e82433184182879f0bda04b45f8814d039638fc27f87970f3a0ddc3ca81a90c2e01fc23785f509ce1e8c04987651c3a108465e8e550dc61b9401486c317e606e40a58d4d0cca1e6c0b881210246049470183610c5e0cac01d830708321e641df808b073d04b6630812d0f3a05362f68c76825b31840968305012617b42fa8c830299072e2fa85ed1901053603f87650bda06c417a82a905c61e7c059846508c611bc23086030bf60b3c3d181cb0a02374c052814d0712022c04880d319c232846f9829906c7099c142414d8f4610840cf86150bda0bd415485f504fa390c15380f502422b1c0a68e550f36197428387231a35072e0cf81ed09fe08243cb867b06ee199c72a8029037104b6134879f18c217b43ca8e3f0c2e13fc3cb81cb055204b41688765033a0b9434e86eb1962153c624412d814606ac044808f025a09fa0e5c79f04d231842f681cb196238fc27f87970bea17b41bb85d106c532c663b879c98930ddc65e8e5c839717b4624412d8c0618045c48d3d032a32c409681cb00310d8e3b287950f4638747198cbc82d70d8c08fc30307c9046e08f816b023533660b7814898c311fc71784ff1b3217d42f68cd905e20bdc5f48197035a1e7c3b28e1f01ea1e7472082a9084232f43728bf3029205bc63084a50b6933663cf8e5319b21d94399819b1c5e13fc1348d9901ea12943d08e591cb614fc72ecdeb0f45396e3d0860f175a1e641fa8d0e9cb3183c07a8733033639043ce8e5907e202e46694c6181ea1e5c2198733055202d43c982c10f46066c720879d1cb232f405c8c609ca71e7c6cc8cd9058a1e8c3048e2f09fe0afc15485ed19221e4c2cb873303421e5c3ce84a50f4214fc1f886890836394c099879a99b309a471784ff1b3217d42f684e70bf6305417a8c590b9a065c0bd87330f2e1e7c720879d0eca1e8c04d861501ea0af42108dad1caa380c3cc80b9060633646694e59855217d42f68e410f3a03d472a8e5883eb17d430085ed0bf62e6c0fa4e598b961e8a72ac421197a2fd40a74e53834217d427383f11a2e1a24195841b082e1e6a728c70f0ae13906399837b0f2d38be729879e9b3338bc3cf46598c161962609c85b10af0fb442b473d9826366239cc73d0e7238d61bb873a9b3338d40684bd180e239525cec72104cd014e02981d48b1316241444acd8bea18042f685fb173a07d2565c2e5112215da564c53f17a2111a563c13b02660b3a55bc299043d2a9e0d283f10aae03fc3088aa69563) (ReplayFast.packedGroup 6 0xaac41482b10f0d175e3098aca8af305ec2eb457383321e12278c81f040620da0a7c4f11035023e15b808f19be053a289c4730c79051e0ce82b7011e337c0a342ab856e0aac3c144f790b620e4101882289e32154101883280df01c403781948163003400780b082070834081444d830a10521fac17919d90f761e783d70a5615421cec3cd01ca03ea183c10d029a099a171c17b0c6505c62ca841f025205c2150c53f0c2215ca147c13b17c9094e5fa81468413067c0938c750d260a3a08dc395065102660da8d8680171c8c253800a811f067415b82e48017026400585ed0236023c63b85e6811f023c64e8812823702642f68c9102350486234846b0a01046e04c820904f217b463b82e300160a84090811b001617b412983071982066437086990e222a9a183c607033217b407a853f175a0c1c3f842e3811e002c2f68b8f18ee1d2a150c5790e5d094e71c874e841302640da844d01320bdc13481b5011e17b410483ff073908263be88150332181c29f80f5175a0fd440341718292197c61440998f42023c09082090132046c407409982e20264104825305420e6c04984e106b50a86005812c837b00dc0de8033019d094e1f8861104120264047812104f20a8412982e30242046a171c77d09ee1f7a150c09904f20fc43088209011e002c090825305c60f7427882a909de17d41508c4687bb17d42f683dd058e33321eec6d90d321b4c1f88c53188e17d42fd8547042a14e41d283b707660f74401841d0ef113c615b82ab0ee50b8e3be82b705c6314c080841d100e194c40642538fea046e08d8c4684131e7413c817104a6082404c83f10c2213c43f087f90f0213de07f82e289e30fc430881a509ee340c3b885570d1108260b8820904a706ac04c808f0e92094a130c26304c204240ea425383561fd440a82b91c7a0dd4327420987e202640478121041213c427783f10c22144c3fc878108da0b8c08082531015144e1f88611034a13dc6818c470d1215541298778854308541508e1b054513de30886710ee9082668d87f48237151c2fa85ed09ed02662f6817117e20a1400580990fae023c40984f31002027440881a5085a048462384f109de0b642f6817103620bd45f882690bf61dbc60882c10efe1fac07a81270a8e1d142898c650412046c40445138bea17b428985ca8edf02642f6817117e2023c4098121188e20440d882f5055209a440b87450c161dfc3a4c39b0c9d182e30580f50842110a3a2c3e91c8207d22ebc18b01a5046e080867a81331e740b880990bda32c204cc5ed02e206c417a808f0016048408d8375013213bc2788d2718ca175c1ba81b10c9f024c06780d11c2234540b080311aa918ce0c580d08baf17d42f68c47023e175c167411f8bea17ec10a811f04cd02660d880990efa30445c280931a6a034468a8d54813317b45f8826903620bd415487d505b20fc430881a5085a19c407a881508860b0420e87e9101a049c329880702020464630864f00fe18cc04c80d08ca717d41d88d450822124c19b8bec823717b40b88bf104d21c8c0d28e290dca2fcc373865307e2046c3b28c110f46069471486e70e220fc4553411b8bda2fc40d281b105ea0aa413480f50232046c0b78057028e01fc1cd80ce8e47023c3cf468984f6183429f890a8bcf395c3fb4171801605c46ba45798eea08043b7417182e21e821dec2b1016905c63ce83bd02e1021e308808682e317b417882a917d206b40bc861107e209e400581211c5e1d9427784f309e203d40b8844308da10742bc43bd8bce17b462c82a91702304413487a30a7e0fc40d2800b024238bc27784f1077a1d1423685970d12106c3a4844182662f921dec00b1c5e13cc0908c4702d614fc1f881a51c521104373841b0e22350c3cd83bd0f3119f60bc82f48bcf1d941f881a504d2184433887a3001604842fa85ed1c5e13bc278846d0baf151c27bc4e10b9505c6669816b86f21e5a08ec607023905561d8817703062e8a08ec19f0ce1023e0058e3f0bae17b463b808e822f10145e9408f8bae06c408b808f19c21e5a047c5d70bda1e7408b81b105ea17ec08e83e907da1e64047818503160f8c1da8d5501f22e2a047c603011e017c0308bf701120c94068411d8cfa175c3ce83770bda2fc4134827d0f2203fc30a811718222e040d281b105ea139c223811d0dc6015c36185e707f2139c2fd808f0132062c0b5408f8c061804066808f02aa02245cb41178f3a04842fd876502e2045c1f684fb09ee1e642ba846c82e319f42eb86150bda2fc4134827d0f2203fc3b281710a96045c05280f5034a06c417a8c6306ea03443918cbd88060f5a0b8c5d7001619f43b28117014a13dc30a85ed17e209a413e80f503620bd415485f50bf60b3c3d18421088636b41f4879906220e3472c83e51a4e390c08fc183054d045e005867d0a061e5c08b87a30a96127c28084b51bd5045e1bb867d0bda175c5f880f5034a185413e879101fe06c417a82a904d2139c2fd8421088636b41f48799197a37dc37386e500fe194c5f981171bd2015c0b880cd1c06062c08f4ce1814a024c1c480d099b30edc19b84109987106c3444cb1850a2fc2622c03501f52e1625a84e4954f14fc03547ff897e374a3eecc4500d51a162fa85ed0b9d19c615e86708cfb0484281863e8887066422186e70dca)))) (q (q (ReplayFast.packedGroup 6 0x106619e841086d306141b484188aeb189464543e588de10bc21883750aea0f943ac899d10a51d661ba846f0aea300c218842f07ca20c401985e502da322c314884f196e1e3415d896b0b5e112c17381b3040e1d624b5c43107ca10bc2ba837508de322c314884f180620c422581b30eb2081c4b543e586ea11bc2ba83e5062210cc217896f1096267630f844892df10cc1ba803308de15d41f28311085e324c0d98757196e1e2c601882f0bca05cc0b682bb1916189431483d71092211c078827b040e18cc173869d0b5e342a1f2cc9302f60f942f58c8a8e5b10cc217843102f605f461d883b062613ec1b84575885a10bc219884508622134237804906ea1b6c2ba8371031620e439685fb0ac60dac496c33908d9249e1b5836d0bf623ee0c583e691db0dac1b685f519f511be1fb83ff08de0124219842f086210b41ba884d107a23b42fa84fd076e0c7c20c818506d923b6218842d07fe10cc41e846f06ea0c7c1b548c98b46169c236446f91920cdc21883f7086611ba464c3f70d4922f60528370905311dc41448b98cda1262445c48d0ac611b2001c433085e000a442c13d173d218e2198431085a210441e8625089120d60138dbd07011bde219842f00da12cc19a46db886610bc218842d109a0c44422437f8a161b6c3654049809200cc23e89c7138616bc4b08433085a141c37b837e8e2b12c45e746c986220ca2352c42f086210b41ff884c88df10b41ff883c80071acc35786bf0d460cbc0018300870310cc2178ab6809300cc024847d09020e042378bfb110e218c01682fc87031aa436f8381110e1b2c44243818d521b7c23786a50d960e0405f896a8d4b1c544cf80bf12dd012601988b908de10cc21886a50076012417c86a30d521abc36f830b0d962752352c88b187e22e42408433085a20d445e8bbd0d4a1b241bf850711f520d645c88350a0e092446448b988de1c54016882911fe1a8c3568b950cda1abc23e89f5117223b412488e891db10cc217803101ca0064032832f13ce01d45e088b6917310cc218803b00920c2c4eb488b816611bc1c048298602306421784310a420e9a38ac47d0902249a1c0c433085a0e0441482f88d9710bc21685af0845142e219842f095e0cb2019c9cb133a23b42198431085a2b243658a050d421a8c35686a90d4a1abc33686d70d920fcc1bf83810222222c50a80b30bca178c2ec857100c61c5401780330e0222e449680bd0932142a365c99d11da00ac2198431085a2a3c47f82fd060224b45048453063e0c9c4ec888b18da0c2445c86b301761b2a547c43308621a8c357831f064e2a3a564c99d11da044c502899d11da0c9c087888a956f01a41974aab885e10c406d83a88db72e5436d499d933a272a553c0e500312a3e44589d9147b00fc185499f886610b44cf4a15886610c401d8049061627624cfc8ff10520e024cec039195e24b241ac433085a20d2365c6cb0701242e31082f0866712bc199485b8c2a111242bc2df0ac2181242acd5d089520e62b383e4853b0a7468f45338a6614bc30248378ac6181429983e6906b23fc414837e906712440eb48298d961a9a411c5290a4e181240fc5a319b120762d082a6903716a426282a48c47188c31c455d933e26740ca455b8aba156c236450d89d20dec28643ef8aaa0fbc2bb48198abe205e188872d03160dc240ac2070e89203e08083ef18f120363138bf09017127c40548038c2a200a405c4a50b39202630d85ca900f0c446954803834e0df422347f984f62f7a3fbc55f07c9199e13a86668fd712e41a347e9803202ac02381fc8fcf0f5c6f083ce8c8b191433447e1835e0e4422547d788c2119c27247d5896e13923c3c49d094616723c2c10d181a2edc0298b9c894317d42f4851c8937128424d859c8b1718942c5478388fa119c25b80d509511e063e5841f0ed509ce1398c808efb158c72c477b89da32aa3bcc4bf1c311dd60118e0c893311d470b41178c4a045a1dfc56b077d014e24c80528ee7169c69c4771858634921f5c3eb175d0c1e1838bb68edf0c44606475d98560d4a3a9c4230dbb1b7435347519b9a1a8a092c1250f3d1bde36486f709a1125624a81d28e531e5413d87a0824b04943cb47078e0e1fca35dc72908f211ec59543318d760cc23a7c03f007a2b4a3a5c029142915ce0d181a50ae51d26094841d1bd11d1630b82e88e5f2c946578a8e8e0b185438247078e5e1dea173c6170a161c1c173472f855a1f9a37ec08b0df91c8e07783d288171654094841f081516ee72985ba8cff120c6ee424b8cfe092a370c61115910a4e703816f05251a3651e80b91455072602081c88d0709e41f8860a877b03d407f8273041a049c1de8c810bbe1a3434146998bea17b42e84171857a05c2047c0f5011d0fee1fd84488baf06a422341238c22048a138c55704e2175a349ccaf16b1080e0d7858a84030804101875084031a4c102820110691a4e40c82071039080e3a982030eb915d62fd857509f91a2607283cc8ce31c846cf83ce8cbf0c5402a465397d205ec132453d8bea17b4651435587360d52073c6030c0217ec1338195156e180c30080e70a7918ce30982e48bcf2d341158ac489ef2aac5a3823316c913c660983f107de21520a7c14f09e2215c27b44f189e2053e1f883ef029d13c627b83ed09e1124e24983188557) (ReplayFast.packedGroup 6 0x120c27244b7896a12dc3024683857a1a0a2f1c5e305e91a9600585cc860f0c5c2b583068d37308423684bb03f51a3e10b85388113336c0d5819501a202245c446658b7a0f5a32cc5c307ad19363ce87950eca1e843d183f11a0519162318d70853b0a7417686048c671edc1bc87c681df03bc5db454984d618ca2a1c5430a9211b22f2c37d0cb10ed61da85e48c6709d4412462d82ba31122f2c55f07c502f601380bc8bbf12ec2ef40bd817a02022f1c17d03f9177e6e181e500ee07f22ecce050fd1124e27984928b9b028c0fe450d8366324a228c4bb1bd90e7e2b58e1e86572bf41188a5c859b0e3445e42cb83ae30c402581fa843708cc122824914c10846108823104862d22108ca6f045629920e2c47503de141c19541b9855e06e40e289891b0235b41e941c5842201fc0dc89370372238411689ac837306e44fe8485038908460dc89fd038a31b445741c5838a086c457821111a1086e0dc89fd038a35ac4a8821b0b92247401682dd05b60b2c09e8645177d07164d6891d038a08ac4c4421b9406173448e421185ba0b6c6b441c59ada360416e82df1a260f4a0dcc2dd05be086c50181b91ace26220dcc1c50436280c0dc8d97123906e60e2807f036e23442868951005a11cc16e82db045626b40ae82cb0b5a1c540dc41c58a1a25442588473118222bc0138067042204f433481c50c8508462868951115e0e7c48e822b135a019c01384b108e6230416681c5972611443678211041e117c0e2862e859b0b7416d86f5059a134a1cfc8af004e14344a8821b140611cc2ec813d073e26b409f8c6b11c10e7e46082dd05b60b2c2d684d312d21bd40f7839e8bb32304334864317262494367450d85c20b740f581e309920d6210dc2dd05be0b842ec89510a1a238411a8247131226b410d846b1c65143628680391239143616e82df046614322ecc5df0bb222ba2efc70d13f517662e68bf91239173616e82df049208cc470850d9a2626221abc69d0d8e0dec274809b1966026c1bd869d0d36193438080c10a1a01fc26483568b5710e4665429183b20a422b8cae115e20a3457f41c1890607022a6c031154d143e2028c0288df0e0c40344598c560bc2225c5a1182d10ae11a8a92881f1f5c5d843fb8c562fc20b9c2b302e50f9631383e486d30814275861510060df4287436186a61fac1ad435588ce118c25441db86be076a198cc0d00a60efa188c56104c50abe198895f05ba0b8416d82af1856078c09683551ae90abe198895f12960c4415789a505be0b843e782dd0fa20d84106897886c317e416e85f105b636046b242af85c20b743e882db0fa617e42f882a9055e0a343ec89791b0217321a1c017001e03ea198c95f1ad60c44170878e862323040f7894a85d3009c17d42d780ce18ba149c2931742248a149ccaf138909b667c8bfa83b70cc447f41c780ce09b422a8453038e076a136c1b90496199422c8b9303b5092e1b081b882e709b410685570b2e181c29f8e510d021a2c149416d84961a3a09cc80317c22052024c54d05ad00ce01983ff068500ce09c843302e610bc1ba8343180620bc019853b0bbe05b42ec844b1bfe11240d9878b0c4a18a430f87571092211c425820704f60aec02482e8827300cc23f8375068637fc0b98433086204e4225817b062230ec3c4431198760dd41a1899d180605cc019853b0bbe10cc0b685d9086220b442182bb0892218c314827b062220fa024c049197104e61ba8343006604e4294852b1a8e112a09cc3750686112c0bc88c91a6e11b209ac13902690d0e0b98433085a1ff20b9c17306860dd46844311809232e43194173868610bc218842d06ea0c4442683f702e50c461ff803308fe0d0c18885ed06ea324c396892d10a90126019853b0bc605b42ec850700910d160d9844a86230d0c1fd862d0c3e18941b48311086210bc428883110a600cc29d85e30bb20d142b887190d3e1832188c343006614ac2f685eb06ea0c421fdc369006614ac1a185ed0bd610bc218842d06ea2134188c31107f50da6019852b068617b42f48375066e0dac1b4867487f723ec1b8434386860c441a1877d0686103c1fd803306ea13f41b8818b067211b42b38d491071103e23f803287f70d0c019837507f6103c493836b0a5613f2207c31106850fee019837509060d421dcc3371a0d0d0e1dc842d086210bc426803306ea0fec40f833706a2120c27e8d0506850fee217842d0862213419b842f085a10c44268375062623b21f2c27d05e50d0e464846d0686105a1dcc37507f60dd42248ce90d490d16217843104f620c2173c33706a10b96294852b1c0104ee09d85ab0545023e13a808e80930ba4448857080670dd42378049089200cc02483e508de0dd42f5817702f6112a0b9c5ed0bd6205a019c04907ca10cc218803302e61894674884082e70dd42378449009100ce1ba846f0092300c01985e5086605cc0b685d908620d14416899d089237fc22588430c521e240d9827b107e0aec3aa82e5040e1a74173865d0b5e052407883d6868b012467483e48093012423783cc80931d641f2846f009210ac1ba884f06520ee41db84fd06d60dc41a2840f02fa064467983d6909f1d641f2804906ea0c4c46483b709fa11b41a18d06826b04d400c478d885a10cc2188ab110791d66219842d086220f41f2846f1561)) (q (ReplayFast.packedGroup 6 0x1f62433c8ff0d461b3435783030a32223402a83c90b0e0ca41a58867007e220449f8941127a0f6c204830f08b60e9a440c8ff0d4619bc2f781810392093433c8d9290cf220c433888111430f6c5ea475180aa0f2449d89bf1382010424483db061e1ae435a863b0c6e24cc4be8b7d049a0722363c519111a01542c385f70bde25742478c0513e2004c6e886451aee174228cc055079227ac46185190d8e22843a8895d995e26d2450ccaf11411d463a888b907b6251e65789be917332bc4e04751995e272449d8bd511721ae2363c8f31252244448688951232247c60e83db0ea1146644689470a3201542c385ef03021b1c2e48db08d8f01542c386450d8e01524a3c8c3086e10ec1b083291263003c5d248c3886e10ec247831d180a004c1b04899886a10e40fa488d832606041ca80d1072a015444683511ba2119c30085ef0a3a2f9a446c0550b0e17bc0c0888d183636c2446c587031e17f41b1c52d06c501560c9818113be01541ca80d101a6022c193805f0a9a0f3242cc58f050d12be05d826c80ab21644f58601032607f402a8327079a365471788c280ab12bc02a89eb11320d3c19183cd1b2a230c446803f0a4224bc486889508ee38da290c93104661482498ccaf12f92236432886f0466223244cc9df095e27ac4a389730d7624c447e896710da258c46182450082257431e896b017622624a3c859032618040fe8e2e918725cc47e823312a9216602a84e1086a10dc3b0c7a30f36106c3ce4661886a10dc21d876110b1148e21b8439135a30044dc88de895f27ac25789db122226d423c8d60895f27ac21b843b091e0c8418e8c05063e00ec00983d7079a0d846ca8471095e251c48644af891e301401d832113d611dc257848f063a245c1908865180a00ec72588fc895f11dc119886f0c7a0914059867912ed11c61e68d9507ae24bc4e6888d131e11ec31e80b3045619e44d84055895e01544ed831d13f627c202ac471095e27b4119852307aa0f3418f80548a4736544bf88cb063a27c467a89f906b512be23889ed0606198423c898100aa235446183d511ea12241d28d95095e148c46540558b1e063c2fe8327064601541ad8351006a01d400c80e306c526061e689ab074a365428f8981091208cc49a498188f212bc47a8947846625f2257c4790d46117c119898d095e12c44c08da3128d19862388521995e2732238c9ed13d624bc4798929117e11c429089ef13ea27cc33086ab05f224324fac92f125216bc290847113ea244418e89fb863e0d6c4d589f988d637424fac9ef09122f224f9c489122227c618e835093df12bc25889131b4623da4f6c0f113bf27ac4f64981887210dc4c08c0113bd263621c8437131a30044fb49ed87aa36544d645218a3e148467a8918937726ec657891683830d841ad800f038127ae21b843b03762ff45fc8be293d30444089887093c7261c1ed897e93bb244c204891893b30f241e589e3081227ca4e7c91f1382262c4f9875713c5272e0808788938b262c118891e937327e41248918935b26b447788bf0466232a4d6cde5131e08c449749ab87ae33d41e649a5834609c24cfcc21067d262626c84df08d9260e26d84e30ab525e60178cee92df0b6c315853292d7038c316496988fe161c6ee495f8492297a416c1291059254657c8b3904662a324a7ca2f146a08cc51d494b965608cc57a493796222a141198af092572a346578b208183069c06049279432346450e492594ba293c1198a4080ab063c0c9805480a311f4272404d80a20132491c4a5093e11b248ec59f0a96186c0d4849f079a320c26d83b708d92456679816091f701ec26281e682db05b409548ed956608d454b47bf815a00623d8c7bf06ee1ec2470c37b1c6923760998b83066e02541a948af856604aa358c4371b82247c489891712320d7c35845d980c21764068442b88562a0a40cc41506c10f4620183d08e030aa438041a98b3e172a09cc1a9027118661fe88188803189420043b587f20ed22ebc6190bad0bc631382f0915311dc70a48918c5618e2019c03311b921fe01989b890c700cc43f4855806627b2429c03313052146019894e909f00cc48a484b806622a2424c03313dd211e01989dc908700cc4f44841806627c241fc033139d20c601989ea877b0ac41de408f8346023a305c2bd0c15197e056865e80b3184c02c44cb88e6132a417c0a50ce920b620f8d1c8cb700cc4d544458cb61112412c6291915207e0d68cd6902f1b7417c4401880211220d7c1af192520561f882a0900f124461b47d9854a17dc69e47d385460a7c2618dd28da30fe43fb43ef87de1b4440747d196ee2c6a3c5c6190f151f3e15f82f28f6f17cc2e7427b84f6068c40a474981ea1d223c5cde70bad1e260d28c628eb318845f846d98646147213bc2b904ee1b6233bc02719ed06765428caf160105260ce81290291077603484b303ba19dc47f4757805a11ec4958db8875f19bc0e4421b886210bc1d741c7804a071a0e4c4890391084610d82108eab09740eb472d84f20faa38cc5e905e91c1627487048cfb1884160867d186510161c8840513391c560c1817b02c50dce057837285e309f4178470d84fa1584131817b17d51c06380824504211c063808a4d045e290a380c22d048e2a6a367c1b117d5067e0cf841d189506ce0d9858a8d8f) (q (ReplayFast.packedGroup 6 0x80408a886c80fb064c0c481e1011a01f20efc4910c02064c0238031003207540ef81fa861f036c1e783cd017a06fc02a8c6b040a12440c785fd054e098c296846d01c610e421d82e9008e0c94018801906821ac2174c11510c90a9e1e783cd017a06fc635820516fa201c1538919121a24044328de3004636d2153c2a7044a261a153c2a7022a21d2153c8ff0d461b346f1811510dd081602a818f0bfa099449f88f312762df447f89350d461b346f141c997d2209a0dfc3cd079e0c0c02a818f0bfa070c1328b7d037e2f5410288a113c626fc12781c90ce61aac17c88ff05d211cc48c88ad18da27da102c3cf079a01542fe818f038609945be89c11316093c10282f9075e1a8a102c9c1079a0f3c23d8c6b123d06fe1e683cf0d5e1a8c0df89c105f223fc1748473123e22cc6368a00837f1abc35186b50c6e01542fe818f038609945be8303037e278c4be898705f20bec22b8005075506fe35c863b049e072205ec0550326063c0c081890aba14641878975081224e405e81bf133502f602a8409127214641538993079233d44d1846b08ee0be435186ad0d5e192410289991b8a265c6d18dd11292227405e8958840b01544c982a70792268c23b82f90d4619bc2fe85ef0b2214642048939008206240c9818f0302157421a843907260c9443884f1060a18f41028958881301541878975031e17f4131851906060a9c4c98189032606042ae80db0bde201c19488710726008c17d86a30d9a378c4cd83c90b22310a187c51906060a9c02a89930312064c0c781810aba036c21c85fd086e300407183cd13362df46cf852d07b60994145849118d611b448288ff0d461abc3668523064a21c401f830f08b60e9c20489971b460d2c1a48949113a18c44d0452380aa06240c9818f0302157421a8439086e0ca44cc8047006210fc00c884d0682372a28cc2a700aa063c21c85fd086e10ec4ca8c5504ca14644ba852198022df41e6451980aa264c4ca88c3064221c418e8999091e301401d8521132e008c17d86a30d9a0a9c6dc899b0792268c23b85188a4301541a689a108e614667258958854f015421c843708761f9c00a82a7132a132e2478318854f01544c981890326063c0c0855d119a1a8435186af079e36542fe8263087210dc3f380170c0217bc21a843b054e0c94403899906c224e421f8dc503fa25644cb8da3069a25244d0851d03de141c41042a780aa06240c9818f030227a42ae41bf87b622843b1893282c301540c9818f030206242ae891f16fa08944c540db88fe06fa02ac161036e036c21c843b00aa31543008193054e124423f858718860e4c19480471942361414488910d3607ec2958da31132273a214c03101f50d8e13e8c4d01f50a9e0b080db079a365429041bf88ca26aa0b0c16113d624320b0c2a702c2015406d83d7135611940df892f08ee0be435486f308d6147c621856d0a8236942d684e51251058602a80db054e0f5c4d5816101ca10e421d8c55094e11a41b1839306510d8e0188c4119420a2438180fa854f058402a849113d60f24295847f0b0e22fc236855118861a8425584d90b5a140c35389290df2132a0b0c0db087210ec02a8c5503860f341e7849113d611fc2c38c4307261ac41948da3188231fc65040db80aa070c30085ef086e10ec201832706c60f1423f8323188627ac28c81611b8221944868919003e00fc17d80db0d461b341428255120236e431784291225058628c840300aa0a1412a8161046225f20b0c51900aa100c142825506460a9c19384390876315423d823102c221bc4c2803f1c96255228cc36313d6100c02a847f18860c8c1e282a7064e10e421d8c550c0217bc21b88d510c2236446f802305f600fc35188bf050a0954465875701ba236c317842980ca1fac28e43a5887210dc21d8013002a369c1a34363854e0f541d2840300aa18040c9843708761244191836306a60d846d180131bbd0d8e1b1835118da148a1b1c6010bde10dc21d8075068e0d3428e8354854f100c02a86010bde10dc21d83cb078e0a9c191851d06a20d6c1aa8dce854f17dc2fe84911762262429c82a584aa0a120b0c8d9046225fa0a1c41b0ed101564f582a5064601540b089ba80ab050c152832300aa161c0c785fd06a20d8c60d4161854a060402a81430b0e0f2c2fb81891b4610a44b48645054e37440b082ce8853368c02a82a5028627ac2c383cb078a0c7c19184290b9232bc49d894d139207144b14429886e10ec47988bf121a246448889170056036c02082fb0d461a9c357862f0df2371403289130fd60d1c6d189290c8a23dc23985ad09a5050e1528323063e01541e283cb13d606040c48163085222fc48c8911122e050c6c48db312d214b46eb891288530a9402a83cb195e235412189a6854b0a9402a858711320f3c6ca89eb138a2392152c0550b0e27ac2fb81890792223428c80350d8e0d341a786610ea227044ec89cf11fe367c4b486a90b5a172436f8429110a0a923a8c0550b0e2262330c91f13ba245c6b786608d8f146401a888d00aa0f242c389eb0bee17bc36388f31252243448c891f08e60be435186af114224442478c0513e2004c6e886450ba2057404b46c7911a14643ec86c710ce1d423ecc03500aa161c0c9818f030206242fe8063064a0a1400a835104ce31146d18d9f12d6) (ReplayFast.packedGroup 6 0xcfe131833f0bd617ec5c346318d8e18c411f8a748e630684398433f8eaa098a14ec2db003e0ebc1ea415b805e2e940ad400f85c20a740078013002e20cc19f4823894e36620adc15b104521c6191835a8ebf0ebc3af47ad835a384a263c4c708d916a61f687ac8b4b16a42d2892290df11f441b46438c862ec2436c30f17cd21a602f8ca690cf129c144486588fe0ebc2a84861875e0f6c1e9485f87ae0f340728c44836f17ec2f6859081df03bc5e2401585ba067c0db801490af35dc468483788721392411c02f17a211c233ac4e309b61d520b8c0f502e10cee19d8674902b069440a482182fe064406647f98e420f523ecc0cb018e06523e7c8fb06a11eee26b861d09ba17043dac755033d075e2f9829b04c5012e02581d6801b004c00647b395522a5411a8a448f070bac03c47698c360e9224bc2e1033e07f43aa849703ad00562d2846c801b003400a47639a2231523afc3db07a91d5e61583588eab15a42b2846c898313040cf47518a9e11b20fcc5df03f11c762e085c7033d1c0e0bf819101a5144e01e80bf0a251be67128e22812f01c404b46f3892e1d520e4c1c909c9005600a87e88d8f18c452546b180e613146158d59068d156e5aa824914cd07262ad81c88d4f170c1d7467388fa127431585110ce503460d880d08d3709045594673840211b2215c0e300310cae195842a8cc308f41208a928c9f23242ae4645847a2a32276c4ed1a2d04d609a84148c87170418744119192104231dc5eb0bf61472318c23d04822b12195c249065518160c28ba68c03022c00c45fd8a020a9a2fbc5ff0be216420c7c049031d01f6277807c8bdf2f941a342d781020b5c321457d854e08722aec4c1068d105e46484168a831c846468c008a73090c1228a5c8a6714cc11e822514c514ce5348231168514c656181411465071658c8aeb16c62ab456d81c516cd0e3e1c78ba88a5f20145f087f8842308444768a468a47222c05b441987621062027c04f00960652257c023095d077e022805f0086077a12dc5a10582173a057c0af1b1901e616d825d04b60a7403c81948a43065466d843a8a331ecc20d87ba803f007c4b7404d803e013225bc01f19dd11c600f897888b7007c48a443b803e2e6221cc01f096d0a7600f829c8113007c0444437803e15f221ac01f106d102600f8df480df007c03743db803e14ca1d7c01f10450eae00f8782874b007c42b430f803e3822174c01f0ebd0a9e00f85308527007c69e40ed803e03b2109c01f19e5081600f8cf08403007c66441e1803e2f320efc01f0e39075600f8c3481ab007c06a41c9803e301a0e0c01f176506fe00f8bba836f007c5ee40df803e037a0cfc01f0c09065600f8194832706ac327418f8ab616420c4c01f02a22e620c0c4690a5e32841334161887e1d4c17c401f803e0a4a08ac047193d036e1be87b4817b04a40cf40bb88ca12a203ec4d90a3901760068d0c80ab00340ea403b972a1b346be401f8076007c1e5805d139a01544c9823f0072243202ec03b064e32bc00f80bb00ba00e4432405d80ba08a411d8477195e007c03e803f0c7a00e4480890912d6225405c88fc817732bc01d801f079600e4497405d8076015402e832710e1017600f805500ba00e4482405d8076007c1e58055134611dc5fd86ad0c82008c02a803b003e0f2c4d18245132208cc4ba807d007e01744b58323113a02ec4cc401f80aa007c1ea8d95017a23344778229119502f66ca8055017a268c11a8974817b36541208227131d007e05e801f064e00ea00fc01f0056008c430401f91aa007c43a40bd81b6045405e890c822b036c46a8055047a264a06dc0bd01b600ec2c2847f00aa045448288bf044e24046ee85ad0b9224a423989ef1785045601d858508fe015423d88f50d4e1be40b0823d046225d46ee85ad0b92268426981151291058601d858508fe01544668225119637742d685c911d6134c46281159b460c8c1a840db80aa036c08a88cd046e233a08ac23d0486264206dc905117e08e448440bd80760c8c21b843b1b2e070203ec03b063e01544ca80bd0796236418f810f00f902f601d831f017a244402a899513b600e412088d8817b00ec18f8055132a08f446c823f0796276a03ec32710f100ee02a818f087217f421d80bd030201f462a832104ca062401d8c6b0326036c112886e81b704540b0403b80fa036c4618321017a0f341d289f1007631b40c9c2e9123d00ee03e80db0076230c19080bd036e08fc2384189887210dc290407d830201f405e818912fe08a411289db18d624420c4c07d136a060405e8439086e30041e68c6b122223fc11b86ad135219b44b58bc11149060603e80bd087210dc3f383cf002a365406d88d9044e25fa06dc4390876132a03ec18101b601f46ca80bd0312044c46541898302036c05e8227044a22fc395811510c1060606d807d1b2a02f44c5822711c9036e03e8d95079217f402a85ef0b22063c13180bd00aa17bc0c081c880fb0f3c1e68c6b00fa22e448f407d861e251c18780db079e0f3405e81bf00aa31ac1028491031e17f415382630a5a11b46cf828b01c60c0c1ed81df06520e4c1ca807d1b460d2c1a4811510ea2224434863110bd01f6145807d006a0d6425d811510ea21f443481dd10bd01f60c780550bfa098c07185ef087203ec3e7807d0426))))) (q (q (q (ReplayFast.packedGroup 6 0x12e4395835d040a03841908d2b022a0c34394849f00921cac1ae820501c20c846958115061a1ca424f847d06a612e42fb81b703910c365808a8516062b3c18688fe866f0d6c1028497096a112431284c6838b188445240e1864234ac3a1401786a6005c07083370c4e06c4068809f05b60b8c7088df30806161c2bf849f073607141a380d5081a0f321cdc4bd0981038600b83370a1e0cdc2018017066e125c2c3832101c20f5a19bc285002e0b6c1a98205064e0c841aa83371c220b8c0308c71036203441f181151be6027c1a38d2101c6354c5d8835a866f005c1938285181a0d4c008839b01c20cdc3f3439b802224c400b8205064e0d5416d8353068e0e6c21481ad103e0f060a9845a873702ec16d83d706b631a41a0cbe70c4216f41874339814a0342070c01105b600c42148063035a010c0708371030317b462c401784fe0a240c082e300c2017c25283210ac2005a0c0c32104fe0e6c144858706a608141a08d2b0672248c498818107ad0d0620080da842f018402f82e3093e161c2c6856107820d0403d89230bfa04540058c8681130e6c13f83210512161c2c6893100221d0c6958681067a248c22083d6802f005c45e8d2b1c1613f408a8019042e099a00bc353051209fc030805f0736161c2c682df0782005c04f808908520f5a2fec2df1c4217f413343c1893e12942b080190d02193c19e892307821a3a0c0c031171206041e64441888210a2379c00b190e04b2340c55d1bf60e9233dc5ab079919863308a41047e2972322c247152508be1178245153115263228a5684df152413783770f4d18ce43c8a868bc32a2c57b8233166916ae07284288ac732bc5b7453781c61c8a278ca5704922ce2263c0bb07ae267469144b5802232dc214449b955e1cba24bc20501b5119616f8561087105a60b48924889b0b7c3da4373984630ac1b94387805a0e1a20cc00b0fd238ba1f1cd5501a10c365e5830c817711a405d426f8f4a09bc3d543b588ca13921bdcb07161615c4278875b06fa0dec41540db8e7218cc39c88e101b50eae27e837083fb30840fe4387804e28ba008c011187108161c9800c81c303840a9820483bf004c0ef433f87da272a183c38711b9060629b818084db169c20c425b8c42096a101c37b18f9041e08383b483ab070c0ea41e7804609b20edc60f0bc10716007873c83230c1c606411f896a0eaa085ca51150a0924588400d893a07144c485110a2e0c9c253800d05120b6c1d7801f079902be72687a0801b003c19084a7064e0714288851719ca24c4057802f0a86195c1a6806302161164101807d008e00346e98d7503ea19ea057c00f064212742538327038a144423e851719ca24c405782db18062fa40bc817b02fa36344c4807d003e10d4153833f100e2e9c0f3811f03ea131c657849a823f193c40c40af838a145c645800f064212742538327038a144423e851719ca24c44c4807d015e06440f38d75023e209c0ed419185c20034031803110c102be28b847d0a22003c24e8989015e129c49887eb0c9e06441f18d75023e209c0fa89570b550f8e170800d092e0f6c2264191864e144428b81b907b60ebc1e640af801e0c84253832719c636340578063031606446ba80310ac60ebc0fa83e28cf72cb45738b37166612cc56a40e18852038410241db950a28dc5808b03160e2b84582806703b519565e281cd029918c6121824514d907160e2861d0e561284007835b0a8617420e2c72b06420c9c253863b0942003c1ad802f00c6004c0218047016e195c5d383970a86331c3e78d3b03ea1fb40e24543805e018c009807f10ae056a263caef16da2b7c5b584b316dd126e540888115810fee52a8a8904622bd21f1cb0b14b2090459f43a396562a241248a54874318c46af439b8b1e0a220b8c19902e103ae48d80ea871f2a8c6578b5686570f6c1f142d78a861642139c0dd05ad027662384c680b30f3c07687e6801f003c1fd84a70e520e8402c8791001e1c9424e84a3065606f4005819c80b3129c3d083a3001e0fec3ca81a301fe016413887170e1e19543408119045a09ca03ccb59195e2a92007c39b10ce06c443481b11812027464f86f318fe13d40518079001d0cae16f861d10ea14720b4c0f10655027662882690f1e0b6446187250c3a126c14484e10f423024608838f07460b043b287970f26066407a81270866027433d81010f3215ac1cf87850e4205a224dc72511860b7c2bf8587093606fc40447258f46129c3d088950e4a1e72461c4a70509225634188950ec922fe30e85d091730b7c28b84d913121d5415382669167128c23645ef8bde11b2456c29b08111f8e1688afe856b0ad43f148a58b3e067a1d1c3e907e20e8c3ce453d8f2a09bc3c841cb839614f20eac8c103a914f629e8c46913b0e7c0298d4491332b8c58b8ad1162612cc58a4215842a09fa075c2df171200640ca80eb04cd22561cd81928f4f1ebc13787a68b5316a43d7488d8f820fb43e5483980260c622b1c435107211b2085c10b016e20e42b189889113252c544488595c22c1c5678b0509662c0a441c0df01da0f4a02ac1bb17fa118402a488194fa2aec2598abc90fb0fc46d744b3896601b41af8d791b89047e16f846d0eaa0a9c13040e7823e039a43cca5304922c6a43ac4d709ba16743da41db8966076a363c02b1481) (ReplayFast.packedGroup 6 0x2b3c5838a3715c20f6c1538023007a2834584827315e107be1f4806283c3151c3a841df987611b4445832a822f2d4456c8a2715fe2d3c2898b5280c7018c02282f7094e045c6cc8c6f080a1c4c02282f70fc6011417b8e1c80c701141c8899d0fc20bdc168804507220ca40ef82f70e52123c41284a90902018c6cc8bef0259077e247847f104a12a203cc07916850746160879283932f6416741bb89960ca20dcc615017901c65ba806300e22c6a0dbc19f061e1402056c371015a327a0c7ca0d0d1a2c1a0c6c30f08d905b63aa826482b71244165414f84c230c2089c47f095103b60298328815f1d8c0294045808a16d4057869301d902be02280ae81df0e5469840ed85fe06ec55240eb82f630ea03ccb5f04662a8a024c3830c3101163ce81a5008a1c4c06482db0c4e15842c880490a96189c2b085910a760b6c253879f094a1e8c03c81c10e1a14b4610878f101a0da43994079893e12942c985a511921e4c3cd82b3198501260758aae808b2e8403c879d094e1e7c24f84a517422abc2af8d57020e1e8c022879100921e5416d86270b22063c29d8b7b101a1ccc07681c109ce002c6c8841b01dd03b624f84a50b4a23243c9879b056608340b68111144901262af8d570f461e740d284a7093e183434e86eb01da14ec02485b901df09b43cd40ed8f3a157c6ab87a3036e2ac43cd8d5106ea18640924045894e1dbc0228125063a0e3a075c4a5077e0cc45e280ef176e19546ce84f90b4a070206fc229150503261358790818b156c54e4071847e2a1a031cb7515fd017e31382f2808f11ac1da404587fa3032021c3770e09010612b8299032900be3808210802f0c4c496401186f21fba006c0df093e0c841938017001a05ec0bf80c90da224c4008865702261f9c65e87730091003606f8325001a0c84193858b005e160c2c3854b17d2010c17082dd031a06e409682c90da201044ad404381be127c01780490b06152c2bd84a5064a003441b839b06a100be06f8327005e0b6c16f827f0bed00be00b8043018a017c193802f0391010e06f8047064e005c017893100c6195c0ad804500860a4c65e83cd0e42077c07585f6808f0c9c00b8325005e07440238115029e018c44180190bb201c456681b681bf0c9c00b832501be03244988657001a03b46ff81ad005e018c023811317f2150c008841902fa02ec1aa832107ae0f3c23f81fd0756148c6e983c3089e0a2410f872906f5037e192800d01da037a0a7c185018a11c2076c2db05c20b7c096814e81bf005c0f080c500be0c9c017808b0032037c07683ce83c3005c192800d06aa00bc498801100c6195c20c81e105b60b7c0a7c287029d07861908327005e077c0f083d7026611fc29187e68393220c30041b3801e1a94096415b9262005c32b82db0c4e06b40ad82f48327118462d41618c8a29020a7c2df104e255a089c02f02a2055c25b40eb84fe15fc07540e1890610e42de84e481a3167c2ae83588167198408540898e420f32041ca51162208d457840618486018200bc325002d020633b8ae080c308c45794041911a0ae42d4401786b6018416d804104d2005c70881b101a20ce44068bf10eb2078404f85e91032153423e832707b9005e020826919ca018400b8931002202041938083195e08f453840839582044c525404199ca0c840308017011202cc638804116ae0c9c08a8082808301843768ce500c231c408a832701660584190801706a6020c5b48ab5147e2dbc56e8025008207bc0704083995e28cc55c8ac114f6009c17d86a30d5a1abc32488a101062afc09e85310b56292a070c8fb15d902261a984b919ca018400b820500220224551847d01c210a4534824916be14cc0c9814f124619fa044c1b3040a018423e8089064e300c67281610642005c5b78b69156a28fc56e8025008207b471740418082122412586b708f20f645b8858703e906ce10281611c5e0814030847d01120c9c008893119ca0c8400b83531a561fac20381b3195e2ae45258a7b15822b0c29886a10d461aa435786df17aa0fb421241b3806211044cf4089900e09f462140618e560c9c03087290642022417187f7002e06cc2b18ac0836706cc557408982c208146cc4061802e0e3c144808906a609fc0b08205042e0c840304089840a0584044835283270e84296853282c31cac4958017864e005a0a7c5c91215038660884e481030b6c21481ad0782309a030cd2b0259005e040801706a6018419080e10c4e127c5f4817d06e212f402481b681c3005c040806106b6081405d83390642004449882db1bf20dc40c2817d05de084c60d83d680c3020416d801706a6081419b8e11101a2fc40d880d10bd2078404f835500c20d1c6aa8d210a9a2062040c35b01c2020400b8353040a12e419088bd1bf217b427d847d031e02ea040c0e101020d6c394849f06a612e40b0408186b60204395820501c2005c1a984b9029e127c0b0c04907ae064c33d414f88fa0b8c5d88c430c7e30ec2e68079068a053a040c35b01c2058408b80b3002e0d4c25c808108fa127c024820505c6005c1e6814d062209ba040cb0b01022c020b0c0e10166005c1a9872916162c041ad8081946e009c6728a8508f623fc35686a90c921b7c0b0808115c105866d08407161a10fc0b084250b5a04f40a287e281c30d6c19b801706a6)) (q (ReplayFast.packedGroup 6 0x163c2c3857f0b1a00f4405849f094e11f416d811f033e11b400d8329048e32f42e782c50cf20d0c0fe401b8a3e16342bf82db033e002c2538587063a0d3c1c181210b9e07b4162858704b6129c16d811f193609f42d6849f0b1e15b414c828f1a260d0c1b180fb03d2006c4448927129e104c3a78ad71526071c574403d894e11f40288047106e36ec25c846505b60b8416e88c1055e35d44b8886b128a259401e8775004601b4351862f01ae08844a980d90466231c24288f8803f03e4079801f0b8616f411a82b105be0a0207ec4db03c103ce00f80f30c0617b42fa823481e703e400f801705120a142e385c105b603ca07cc01f081d03ce33a819e815f17ec1cf82670212124a00fc4e1001a007a008c0110fe5007e23e849d0a2e1444142801f03be043445c401f85120b6c14285110a2e127423e829d015e0bac07c84d9131222e43aa801f054e060c0828015059e03f419480f3196a02a207ec0af0a2211f428b849d050a13643aa8015059e0e5c14480f9117203f44c482a904d213241f481ff01e21e8c3d08d4f0b6d03e614482eb05b60a142888517093a11f45cd82cb04ba11b400a82cf03fe054c07b80f918ae0652057c2850512144424e847d198a05ec45c8289198a05f40bc851718b20a14288849d08fa0a74165846d089a19cc46480af1b1a07fc1a18cff06c1077e23e81c317360b2c460846d03be0c7c21a42cb8386230425d843904ba056a14ec29d051105ce3c987a30f2205cc3d0429d853a0bb416d83930c860e4c207429d87260a74158c2db0682103a14ec393002d0a1e2168431086620f213cc58718b909ce5468b170486295a079cbb701e5099602e849284c30c5c4644189830e0622123c403123908ee13c8814818b34bc06240eb8bd203aa106c56705f9071616d81c483e712fc0f941ff8c560a720c4c179031103ae2fa88ac802f098416d8017079a0a3c20784db09c618841328685038a0bd41ed80eb0785066e00681818512018a054c383015104be27f80a981520b2a075c0eb08d903a60628b7f168102a618a80a8802f098460a8016805f0af43d1401781d2005c6ed8c45069a326c1fb802e81d309cc13082db023e30440284017825e09cc13082db07ee06041a980e90686103c271868504ca18840e285cf06c2166c00b8cdd06e103a614283d5081e138c12d86210476173c39080e90b3a310c6a9418187ee04bc139828504d2098416d8c9b07d213241ba8383069200bc0788343041a138c342825b0c42173c09b8dc30b3a07fc717819b0fa20a1c0b3c2b10f2500be01783d4825f09840d681671a2a03e440f8247025e0c8c1b08315030202a2139c26104e6326c0628b4101c60bbc16d868504b6188420442ef993608363b287a1041a1e8a139cc2704c3326c1448d9900e1091e66d8164825f04bc0b2401981f203dc00c423d9bb63112106c53f0419066e3bf880110221d34409819b0e0908ee16d868504e61884177402f8a8200ba108cb01146e2b8450f8b1104222c1a0f9c1f31ca908de234856504c10316062823704761a6c523423b847608e452640c5818a18c45548247148908de11e8237047e29ba17ec31707c10bce1248a1885df1d7c1e142e384b20a6c0cf40a981520dc210cc2dd04310b2e00c80a906750b261e6828f078501360ab804c85731694151429987ae1964332886c851f1a241eb4245962e2ce41228a8c83ef0abc65788f881571c6c1dd80ab03ed0a1e3b583eb0ecd09ce16d8265038909c65eb816884df008c0158a1083cf001c0f3422d845a0184541426d96fa2f5c1e7426b89d61bc2108c477042102a605487be839f059c5bc8b4501f2354c0e7852084cb17ac3db4197832e13da106c2bd0419092e5e38328846b0c3c5d8422f9a262dfc29a8d3a842f2e24133421180ce12ba106cab3195e2d82100cbb91c0107f61a9836706c107be6578b4a832f08bc2f340138026370a0c7c6111c5a18442b7406f80de33fa09bc0e30811045e005851c808b209402240bf988e147204ac79d0f161e52022c4a7012a0114394849d0a2e11f42888be902f622e471d4095808a045c31d87291c7618ac329407382d61e72022c393012a011418f8073001e02fc0c78732817f31b41a6820d110a1ccc65780be80e702541c985110a2e12744c48045063e04dc15484df09b207bc00785df1ad634cc00a83db075e11342a9828f00e6063c10884e1001e2fa45c0819702fa363439f873b0e8221f410b86e080e701cc6bb83d4826f003c22c8235026e1c9c6ba81fc826f177c1008185026e2e9c694423588b2003c1a682350e4e35d444242358bbe34b4302820084231cdc0d187370e7e09c439a40bf96ae02fc5144095812a045e1918062812b0d6c11a81ef001e018c191831f0c76045c108861d05521e7439987a10f2a19340d38271012a02346568790822f018c191831f046a07bc08b8795042218747154211801e14745d4863900161e5c1088b0706be2c0a11ac0630c560c8c28e8be902fa2e9c0058b01143e2b3c0118b0f08e6128c191831f0a3a2c1c5818c4705fa122428f86a30d5e117c6e284b1160a23ec57042178a32050c1bc874084231e843c7879d0e6608443cb404d81ee0544026801884231844276420d953e29fc5518a7909662a820a1c4210285081623984cd05f907f65808957143e) (q (ReplayFast.packedGroup 6 0x256c4a281eb12ca32ec0f181e512da225c2558473020e057c09f8764820f0b7416d803911f2041c0a982bb056907be03681ef03be256c46388f10472255a0f7c06d03be35fc46082dd05be256c4a988f1051a07bc4ab413f827e231a0f7c24f0fb501b603681df9182070c17082db03bd01b603688c703de36044b8824111e2255a0f7c953118e23c4113895680db00e40fb80390bf20b742f882db03fe01b46b281ef02b501b62f881f104020b6c2ff85f900d90806006882083ff0abc16f82db195e22ec16f82db0a7a240a0a7c491029d07f628d851510c906e60dc835a83f3163c0ad413f827e256a0fac37710090626236859d0872174208dc11b18c906160c2818883e70b04225404d806a0132068c5bd01a1079e154822c80df07c40374129884218540948595017a141c2dd41978a96202208ac4510eb904264d287de8173045450b8a5d14e6079c53b8473021228b405c8196821304245fc8a4c83cf29cc64d8caf1499065e0f3863c825f10dc06a8062822b04243958a4c821332bc53940db844a07b2062c01303f102a60c582630095022611e83cb02ba02242e984e1018902260f8815702a2023400c804f02ba335410983cb0152022402240a982ba0f2c05480c58806005a054c1af03e2055c0a8808d0032013c01a815d19aa0c8c1e583c700720d4420180a90d6203142ae83471a7611ac6db80db032d03166ac8201082a17cc2f48217018a316414140a983e2055c0a8808d0032013c109815d006a197c054812f021217b400587ff022a08bc71d81f31aee33fc62c828883e72bfc5888b0f0ae216c43d441f1855e01fc5fc822283df23040e182df05b60c9c42c804482db180c2f685fb0a2221ba08dc0a301a501a60348d62822b04c4117829e81d30dac0f9836c812300341ca80cf012217b41ca834d105e022c310861f001a171c69885730c3611f4264800f07ea2dcc254824b0366173424783e91a5230bc08a8898812307c4006839502da0754048811b080607bc0fa859b0b822fe414280e883eb003c11a41ef801a1c0a048c1d5012200341ca8d31063e07ba0eac00d18bd05b616f84db072a11f4006800f019e15e4049816d0eaa07d431f871d03a907d6201885e83e311f40068395019e0244698800f03de100c62141ef873a0f5a0eacc0f051106562f985eb03aa06520adc1c7013d004e419801302b507b65d081ef1535077e0d98d748377188430e8d9882c318cc29c816083730d641c18da0831b0e0c1ad4179900a0fc43ee41358dba0c02040cb0f146e02045804107804a191c70b40f78cd2333c26940e58c3a11fc2de84d70a221a9c0c640cb801e0222063c53b031d028618188bc813f0034031405d801a033a018c00d18be027c00682a903be00c407881b105b609a403f815d0c5a25ac02e843b01ca028c05280c70142032c20181ba819710f400780cd03ea032c07b83eb02f1032e0d2833f0f12111c3b3816f04a50286083889d0509027e0d8809f01a600c40d882db013e032c21d409f872a00c46aa80e5013e028421580a5014606140ef843d01e206c40078d5b03da0bd43e985e9023e04d40dc41ed8062355407280a5013e06140d887191031077e376879c82f31f341bb87b881ef1ec43de40d3801a034a066c1790f8e183c3e440cb801a00c40d882db01ee355406580cc806300d40188c5e836f0e6c0db41b98f3e1e6c3b2812503721e720eecde3183223fa0e9c61b1306136c16b40eb83a61dac3e587bd076203aa0e9c1d3084210743e083b10f89074e3b3876d0762050a0e3c00f0035065612e81d283071fbc1bb87f482f318440bc40cb806a024c06380cb087504561558707008604520bcc6151025059e0d4855d0b95054e23a8bcf093105360348332826f003c379411f82ce1d9208ac7ef0eee0ab43f2410d8a96174a070c5f30bd2038207dc2d1058e168440440f98f4610843ce40eb883e10843e140e784b20ba2044c0890c3a006c058c7870b95022643380f9021a03ec29b8115094e0224175862b1afe03ac6e38285054a096412b819f09de13cc27a80b11c66039c1674089857e022208ac0fb021a03e400d8393094e219c44880ed0c5635fc251849d050a096408f84ef0322003408a8328823f005409b41158c563164132851c821b219c07d83930036129c44880ed0c56003428e8285015e0ca207dc0f9078e100c1c9801b051218ac28e84a31bfa03ec33c835a81f7006c144862b01c63164622835a81f303e443340ed822a03b207cc01b0c560e4c07c83d3094e14745d4849d094613bc0a68c4707660a14006832918aa02ba07cc0f90726006c20182890c562ea4250863b11e2067c1ad835100ea37ea07cc3930036128c20182890c56128431d88f1033e311c1db83d481e708ac52740d994260bcc511409784e20f52036c00b0e860b840cf406183ea1cba01eca5300c22a1a00fc2190af9006e006801f093e11f42c785870afe163401e84a71016006c6cc8c9b00da136c23685ad048e173c1e6814d07660364194809701e60d4c0fe83671071025e0ae8d01006a0b1c04b881c81b3129c2c3856d063a0d3c1c1834901b203ce0fb80d481b3147c35d812103da222449385e1129e0be41c380690d46104c3378b3115262bf401f862f041e077457481f1060a2b5a036c01f0b0e163c1eb401b803e) (ReplayFast.packedGroup 6 0x1de03b8dc280d307b400d80099bd60024012cc1104fe0a2440587688013174c01f8009007207b460885ad027a0b0c040861b03761ca45428b11161e28dc012847901ee2b846158b0500d21752040cc110b9602044058728810330440f6803f00120b0c3ab813d1bd600e4040819d1aea0d6461180a702cd02060fd8d75010100fe04181ed182236640058d75007e0b0c0628d99037602c2062c1f10189020e0418ba102d1020e01f82c30e420f44608803f05861ca414487f9010500fe2e98c9b02c207b4608803389c2366200ec1ed003500260ae85d2800f13d411b84950089001605481fb029d000e23f81bf08d900060008003000a0c744184005863e000609a8001000a001c6cb890e800f000400189d3026a001c000800313a626cc09a88ff0d461b3455583cb11ad001e1e289d08007001c0048003063a218a004c321000f00040018877064a20fa001c1110006234c0018135079221fc4de81410d8218dc10d801d12f5000e09a8003079200cc1c8800111ae1b6c0018225070600ca001c0030002235c18e80328007000c47f86a30d9a2e5409a847f000a00d40008433085e10c40038843107e0ea41d3821b091e002406b845d0a3e214c0c2862d066a11b46cf881b108d001e0018001086210b447f86a30d522e5436686d70dbe0fcc2b68007063a2742003c433085e10c41d483a70012035c22e851f066a001409a842f085a3114634813d0b5a109c1194003800a04d40018d97109d000e0008003063a243a001cc6b026900060a2800102821af431a803e800300140a2834b041e000435786a3000e1acc35f8433085e000c22a832c800f36a44f34001800a05141a58433085e10c4100830b0612001c000845306021a8c5ca832f064a21ea0a2c20f109200340a2420f800a10cc2178431069e0d3443f8847041e1154229832d17220c22107c433085e10c400182230616001c197414590fe218c2398e3104010506002834f0696084c4e3403f807e21fa002c141000a10cc216820e82830e44002401d826a367c5be8433085e10c421683c9079635645db884d070a20ea002c1410066007409a842f086210b464a8849000a196c24283c9109e210c47f86a30d9a0e9c1d489070a3e035c4298c1b16fa367420083cb176e3564426400590aa00740a08033000a04d4217842d028a109436f86a911fe31ac4274141800a0074013842f085a21540a084250dbe366a10bcbb50cd5007643f8005063a26cc00e887e807f080401f401d803a00fe1928872803b007401f82010d7219046b98960800b227c00288a3044222ac10c83e9042e223c4258135086610bc2188227112623fc3518b950d9a241c1d383a9113611740048d9f04da0cd46ac8bb7114e0d9441d400584561abc35186b50c6e085c4478135085e10c41e488ab074e0ea422b8005060108ae100800d10b9089e10b8039111d086e29280dd0435086610c88b08443085c44783c90269086609a82170796223a10bc84b064622c4425832502222172109c50b136d04d610c8239004608b411a822b0442084c1a58135140e089c4f24135842e11dc18086a90dbe084c217842d026a108c2d98679135d08ae10c8239004608b4110821704820444117824706960c6c11542478426085c4ea813513ad0906109821711ce04d44744219844208641098241042d08e611082190426085c11c8241913e271c4e1837f069626da11cc2410442084c11c8a070496239c01c8921005a091a125c213140e08840158247844e08ca11cc221042608e419288868473085c23b82388483085c23b8219042622dc45a8239902e1b2a11ac221086610b41cc83890ff908ce1a589e4826b11dc09a422f84022f2c5de422d842e11dc10c8213116e22d409ac1350d9508ae10989ff11c6278401582279b56142a110c2170426212442a887f0d961b7c35488ff177a213c01c80328433084c10b8219109221542d7822110fd08961d8828684330c8c219842f085a0e441c1878d1089084e10b8219044a084c23b884b004e20d44148847108612e442a82210b5a11f4028816d093a145c0e0846c844b0864219843110fe227c192831d10e626cc01f830b0d661afc1a48381136d088e21984310d7a2e5431a86a31bb20c2a110c42f085a1d4c4544219842e08641a7834d10a2211c43f86f7172a1a8c5de88ff006612144274219869e34b4219842f069a0dbc3fd8c8d08a1085e4208213886610b41c8820f87061ff2100c433086228f20afc2790b8a057a0ffc131057e058a056c31f015a0c9c02241ed801a03ba008c0110e8d0626226801e81731ecc0c480b9046207b20c4c23312bd01b6036818883fb01b40fe40e580da03920dbc06d036d0106036804083ef01b417141f180da1eea0f7c06d04690136036804c839f01b40e740e180da03820f5c06d07350166036805883cb01b438e41e380da21920efc06d0fb1013e036804e838301b41ed41bf80da0eba0cfc06d1be5061e03682a681ab01b406a417f80da07020bbc06d037d05be036819e824301b409083da825f01b4097415f80da21b42df8278828f0fe42af817680af03d415b84cf0cce393c0b7805706ea1c7c0a3413f80da0c3a04ec34b013903a669588fb01d102b62798d2b015903de012847501ed041e16c826a80db077c0f7806d055e0b740bf818705c2)))) (q (q (ReplayFast.packedGroup 6 0x1b8c345850306fa069c3d0860f1c5e01dc28284e9031e076c3cb82290522308a019c04b002a00c439980270f3a200c371868b0dce1c4428187a11c5e002c2ed82950066049c3b280090f46014e29f85b500d5012e145811f0566015a019c01500621e842ab87910bb6154c39980270f3a200c37387110dc6069c008800b006600243d1853f05660204134806a80670a2c3728bf30eca047c2f287a3038a1d243cd4031802200c43ac87a3004e1e74006806307d216d430580ef0ec900c6008803304d2009c3d0879d00620fc40088c0f0f46003408e876501261be2019c00b002200cc025819500a6070c00a81b1004e140c3d0879d00621c243c8825500aa0e5408d88bd024a353403481928097005400580110066009c28180cd0f421e3c00881b100960196052838d01a5012e3ce80150a061e5c09281f50dc61b0c3bd8303072a1b9c38881a507e20034008800b0af2012a02bc0090f45012e17682690246021c2bb87990f22154c1cf80b107cd00ce2e68c8701461e0c1424027994a004200ac011004e0bdc00a828500221e7c04c80278f3e129c008879f002a1e4400787330f42009c3d180090eca0a141de81d108b1009e3ce85ad0f420054008879f0c5605cc3418b810ec90056008879f001e1ccc0d080150eca00240d680e5198e1e8c5f582a90f4214fc013879d07e20a843b083070f2e0de40bc40278f3e00541cb8764802b00443cf800f0e6618ac005813d004e1e8c07a803304d200543c9811f010604043cc856b013900ce008879f004e1e8c006862b0016116403181f10db1009e2d6813d00221e7c315800b004e2fac17883a504fa05ec0eb82ce804f00443cf80f50b5a04f40078733034218ac00587a10b6a181c29f868302e22eb43ce879b0f3230542b581c8802b039c33e4013982a322416740118022100c00a40118022003c0968729004e1e740098375006618543d0804b030634ac237830307de1fc2025c011001e009c3ce80330c2a0034096801306ea389c3b28729002a0fa402b40338022003c013879d0e5200541f4800d025a004c1ba8e270eca1fd4409861300ad004e008800f004e1e74394801507d204b40d98033039a01943fa88130c26012c009811a8097003c3fa81ab00950196013879d0c2a004c3ca8011001e009c3ce8729002a0fa4006812d1c4e012e02b876480670044013879d0366070c3d08c490f21009e008800d001e392409640158022003409b800b033604bc26180150b4a37b200ac1d50021004e1ca80119b320e4c6cc80270022045c31480131aea208c695831f06420602009c79d02d61cca008cd990036145c0198d990016056c1f48b87004e35d426c80e3093a0c9c4c48003008a061c1ff80110e2601943b280130eaa0054054811518cd004e3898d990016313c009804b09aa34cc09882930546056405c40658f3a340c3d140279b3235d4013806503f2188a032c289004f00346cc8027022e18a40dd8d750c46018c1f487950f421e8c3ce85d70dde1a7c13b40279b32129c0078d750a2e056c26f84d900160c9c0e3831f008a12744c480030382061c013844d0eaa34cc054872918ce28ac5ab8b5b16be2d745a1845103d22ffc23b80dd00ca31ea013c827189e01e2011c027004600b450540e5894e09a43d6872881c70e2c0ad81c7015902fe634847f0c3a039405f40d78a2a0d6a058c1f70e410086010874a814f0cf42084085882e363a01fc03f07f60814042409d8f0e05ba033c06704da003403380630a96153c296825900d2311c31f4067813a019c296814b014e02c437e81de816316fc2e28067013a003c05883a500d215a408940b18b8a02742df85c90a9e14b427e8c210bf6003c0db835080cf019c053c0a70b920d6a033c0a71ace0b041618b7d0b9216fc15480670162161441340b192860fa40cb8765001e03d45348a5114d6141c40981090fe9029e1ca809d8b9221c4033c067052e029c2e285bf0a5a153c623813f013a1472053c54b0a9e14b40048ddb043a17142df835503c2122c2264067801214b46ed821e803b2e34401400998220024006801d01ae018a00ecc1103da002400e858901c603cc2df85c50586003405385ad027a11fc2c2813f0e520c8c25480450a3a02b43bc8067016103ce2e280f31b31038e608801d03da038c6cc81bb01e70c8c08b40e3982200242c480a701c61ca45428aff0796090c52840e38a96002206bc54b0511007600480c5001a00740318585001103162de85c301ca07ba05ac787117d02c651b8a85161e03dc57040a799ce0022042cafb152208c452d40018002041a041c001016902060008cfc80ef000433140698b8a16fc0b74067801217b42fd808d06a207ac6fd82e508d900fe01f86c7151100fe016802914a900f601e81e701e62902012c24915190026004801d18221c4c00481ed006600240128081058601dc01f806900cd02060348b45004901a6004803f007207b4608815d006601c2012c03f03da01a400680250112018a012c03f00d20574342802480d301a46088713182207b40418085007e019e01c813d150a2c4451b8ae108f2019c04040859b32319c6ba4083801200fc01c81ed182212ec04185a10ee20b0c07180711b32002c0dd84dd0311020e004803f007207b4608813d1b86019438980330d7628dc040c0851601) (ReplayFast.packedGroup 6 0x2e84017404f82fe044a023c079021901162a38046807f101c3c08143083a1db201ec48d091607943eb403384061b14605402d80323112014c31f01d10096059896b005d008e06287d6800f161c14480250b0e001c0118c5c800f009400385870036000c23f85470c421a646688c1703e601b40e28671091e12441428267181a05ec0c5810500b20d0c622818d01a100960af858708fe00b400d82850512003417680250726072c28e40258006078c0fe84f5065203b40574007800e00a42c3800905da078c0058ba10006343c23f85510036009400c80330efa0182012c587001211fc2a8852b004900a623f8587001215442958003079e161c003800908fe00b42a882e50a52006c00c80090372383a003c587051211fc2c38007198e12a2012c003079d001e0d6858709220a1401e8cd51b3a354c0e780190e2900160148a4880070f1418f8323000a000c003858506aa031402840038b0a127401280c502da145c26c8002804b0c7c1918005000f0d441ad80e90d61001619183270b0a11fc012846908d614a429685270a8e02ec0bb835106b6009c03a85ef068e00145638022800b11a40228007000900962c2847f004a1542002c63b00090096009804f0b0a14ec0128009017e0fdc1ff879f0e161d942da860f007e03d45d68798809f161423f800f001a0c7c02783c50a8e0c8c1aa8053018a01a41a8808b068e0fd45d1405386460172027c00f0b0a3172024c1a7088900fe0cc81a50e6100f60d68015003230b201dc40300a6127c00d81d2804f129c0568ba90c560a22011c0130046003401d800f007a12b464f84a709461274013815b07260ca41428393051218ac5d4807d03220c62013c0131742003c01f8089004d00fe00980238046032a01eccc710cd00ee1c98867038e2242013c03d003602d2011c01b009e02d45d085ad0a0611fc2c3802d0046009c255803e804f18742df813f01ae000a011c47f0b0e00b45d083cb0792008c5948afb15222cec59e81dd00662cba011cba1001a161c1e483cb08fe00b42d6850300461cbc26886f50df61b3435582fb164e2a2451c8af51646149406e803b1bc60eb40138b1f163a101c0248ae4809f006c2c381fd06b5006e00d804f0122013c2e185bd027e03f2027c47d001a003c0b687d5025e103a026c0c31a7d00d60d68133103e058c00cc15702a2023400c804f0102161c026807b079a00d42bf8393063a02dc24f84a50b1a0d2c02a8383010a02ac0904081806a02340ae807b009a0a24663831d18b217ac05b85e90176002463482c90696326202ac15d02a2055c2c680551bda0bd4491821505710136026800d01010136046804c81030ca403dc093011100f601e896902c1019e15e882c805b019c6ee4021805a008203ccdd501f500460088094806f004c1ca803680af18ac02b406b801a1b22034c4fd0599015e0718baa80ab12fc26180d4805f24dc01780df1525014e40581968097127445940238046283c5188a1a8093131403d8c728073004c01bc039009200dc2a48b06806f012401c803714ad01263958025166e00e452b8111144100e601c892a806f2a34078804909e100961938a21004a2ce41e58a57006e043c5834037804a2ce401b892a804b014c29d804b004a295a025c327151a08fc583853b12a209144b5804a80a714ec012803914ad00de2438037184a012e067801b06b5012654680f104e608c457c806712d1009659c8ba1004900ce18e835a8063004c542402b805a09ba014c02b0052391a017c23f01b5009e2588152802b06b40ff4013801600440138627005e00543ce81b505ee30545f5826905521e4407f801317020b043b287a3033203d408c865117e620b43cd8bd90b022f6a009c027002a1e746378011002a004c3ce4015805e00440138627002a140c00580310f221b3c5f5870d05e20e94717873302fa06b410582a9053607ec1be87650f2607641044031805e004401386270016093406480330f32157c0b78031170216840254031849a0324018879b034a005430a802f0f2601240048765023e03d420e844280931e6c21e87a30ec2352c4574033801600540088027005e069407f855900921a1c12686270192040c128879304162e0433e804a8063004401381a5005e00343138015001600c43cc81010066018c134827d0f2215640248687020609443c9820b170204ec160804b8eca182c3d140498c2a10f428186eb0daa200c22383df0e660dd405081248067100c013403180160044013855f0c4e05bc2d385a3124500be00880270c4e002c1f48031155e157c0b784a5005e09846a0402f8022009c0178793001a0fa403180150a0600c4557879d0016189c2af816f10161e8c15981a504fa1e443cd876102561a4402486eb024a216a018c011004e0fa43138d8a805f004401383e90c4e00bc6c5879c805f0044013862717021d9407a8199002a002c21e8aaf0abe05bc5ec880b0f361e8c0178128804f009c3d0879d07e2005428180311c5e004400580330f26014c3d185a10095014e00a80310e66009c3ce88030dce1c4402987a08097188433e82c102de178c485825f050900ce00a80310e66009c3ce837d034e1e840088033009617742cb85990f461e6c31080550992031c0d4405586fa069c284404b8066012c16a801500621ccc013879d1006)) (q (ReplayFast.packedGroup 5 0x1e8c0128009002e001c00e879d01f2179400e8c0b0dca2fcc1be80130f26019c3cd8031191e1e5a004cca5000b00242ba8025002a1d943d08795003a09ec34b86ff0d3a1a5432e82070012068c30b80071c3a1e8c1c88c8b07fe0d5c2f485ed000a1e5c1dc879a8013001c00480130f3a1e5413a8795034600743a2869d0dd600941be8139181614bc1f483ed007e03ac3d083cd004615144914009803a00243ce837d00490026389801d00221e740078aae800f32a4003879504ea00ec144800c800f001c654879c800f002400e8615000e0aa4012876506fa03d405e879b007600643d0872d0f31001e4858017000e174a002c41f029203c40024019802e0ec400c83f702aa08340f08c3c80330cf464b4005883e001200ac2890e5206bc006c09f0026003401c83750052009c010804504222fe4085400f87d2002421e87950026009404f837d04d20b4c02487608017069c2748d170086085c0a640058b2a102c6758c1e8007000c00782bf0032309a001cbf900160014009800302c100160058003007a0afc009800d000a1d9400386bb01b20e8c18086ad0cda35ec07a8a408017027c00a800b02fa062c029800707ad002e5fc801500aa00b40038013003e0bac005804102d1007e009816080170afc5fc803705da002c009816880172fe402a801f0016025a00ac01900290126099804b197d00ce1c182e68063026c30a8033190a0122017c02f195e1cac018401d803a1e7a013c01700ba0d6a00ec027003a20940144045800e016201ec013016500e6394806307d20042017c013160100ae1fc80508047118c011402980e60092011c467014d00761c9803880370df400e80c0802f00bc00b8045005e03846fc804f02fe008a00bc01b013e00bc201803d002d009e1c584a7004e015c1444027813e00bc0134021864600a2002c02b00420012007c00f047901760078088802f003c00b4055801e376a029c00f00dd011e0078d4e806f003c33c40258e66003e0f6850d00aa011c3d1850d0b5a014c01f800f006e009409240558362019402a4025804a006c1ca82e680ab017401b405380a606c4007879f006e01541bb800d072a15e41fa819f0f2d0156286879c80a7003c3cf860903aa01fc28680530f5e023c3b540538026009402982691b7d014e2868054808f009400d804705110096029800d00c6000c009802503a900fe01f87c502861f0a012c02500e10176007812480b3000c04f404d900a1ba4325804c80ab0fa40078037072a04940358aae80a70e5424081bc807b11f401e84a880a304cc0a3804b82ea05ec65a402f8036145c26c804b0a22061c0ad80030026) (q (ReplayFast.packedGroup 3 0x16c005400380260024201802b093500060128013001e003400b8005003a0df460586e50dfe1d9400082a9057e1e4c2cb823b183e1e8429d8cbd006205740c68796800300340028765000e000c0008011080605ca008c005001e00343b280030f260f943d082b3047500060078005001a1d9400187930b2e0b5400e8c0b0dc61b0c37386d30dd6182400a83e500221e843cc880f0aaa0c0c03b800109d21e3c1b98796802b001400687650006007460586e30d16005402f80631c7600ba00ac7910f2600343b2800f000a00d4457879a800706b4098800302c9004600e8c0d0ede0c0c6f78796801f001c3d1400d800e) (ReplayFast.packedGroup 1 0x243ce800d0eca00140d6801d004a0df400780010836004c304800d0012011c00b80070ec204cc0198cb50f2e2ff404d80030f4216d41f8804d0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20009 : (runProg 6 (evenMask 217) (s20009,get4 s20009 0) p20009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h84 h86 h88 h90 h100 h102 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have u12 := (R (R (R (R (R Z4921 u20 20) u22 22) u76 76) u84 84) u86 86)
  have good : Claims4 f s20009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5395 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1190,Z6684,Z1190,Z1190⟩,(R u106 Z2280 106),(R u127 Z3260 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6008,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7197,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u116 (R u113 Z2571 113) 116),Z3572⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6184,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R Z7502 u88 88) u98 98),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,Z2855,Z3829⟩,⟨⟨(R u79 Z746 79),Z6420,(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2052 u36 36) u38 38),Z3107,(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1287 u81 81),(R Z6799 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2364,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z331 79),(R Z6064 u98 98),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1495,Z7230,Z1495,Z1495⟩,(R u116 Z2684 116),Z3620⟩,⟨⟨Z618,(R Z6219 u110 110),Z618,Z618⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z7524 u88 88) u98 98),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u49 Z2920 49),Z3875⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6488,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,(R u100 Z2075 100),(R u127 Z3154 127),(R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1304 26),(R Z7039 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,Z2475,Z3359⟩,⟨⟨Z377,Z6106,Z377,Z377⟩,⟨Z1530,Z7273,Z1530,Z1530⟩,(R u113 Z2743 113),Z3666⟩,⟨⟨Z689,Z6276,Z689,Z689⟩,⟨(R u102 Z1907 102),Z7567,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z2986 u42 42),(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R Z6552 u98 98),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,Z2128,Z3212,(R (R Z5302 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5960,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1389,Z7096,Z1389,Z1389⟩,(R u113 Z2525 113),Z3460⟩,⟨⟨(R u65 Z437 65),Z6150,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7399 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 Z2793 102),Z3756⟩,⟨⟨(R Z719 u110 110),(R (R Z6363 u88 88) u98 98),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2001,(R Z7696 u98 98),Z2001,Z2001⟩,(R u127 Z3051 127),Z4896⟩,⟨⟨Z1069,Z6611,Z1069,Z1069⟩,Z2236,(R u63 Z3241 63),(R (R Z5351 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5406 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6711,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,Z2300,(R u63 Z3266 63)⟩,⟨⟨Z275,Z6024,Z275,Z275⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z7205 u88 88) u98 98),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u49 Z2610 49),Z3579⟩,⟨⟨(R u79 Z555 79),Z6192,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7506 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z2880 u52 52),Z3847⟩,⟨⟨(R u79 Z750 79),Z6430,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u102 Z2060 102),Z3113,Z5166⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5660,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1292 26),(R Z6819 u98 98),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R (R Z2373 u38 38) u42 42),(R u127 Z3298 127)⟩,⟨⟨(R u79 Z341 79),Z6075,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,Z7237,Z1500,Z1500⟩,(R u116 (R Z2695 u84 84) 116),Z3637⟩,⟨⟨(R u15 Z622 15),Z6228,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 (R Z1866 u98 98) 100),(R (R Z7529 u88 88) u98 98),(R u100 (R Z1866 u98 98) 100),(R u100 (R Z1866 u98 98) 100)⟩,(R u113 Z2943 113),Z3881⟩,⟨⟨(R u15 Z768 15),Z6500,(R u15 Z768 15),(R u15 Z768 15)⟩,(R (R Z2105 u33 33) u42 42),(R u127 Z3165 127),(R (R Z5257 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1308 26),(R Z7043 u98 98),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2501 u110 110),Z3380⟩,⟨⟨Z390,(R Z6115 u88 88),Z390,Z390⟩,⟨(R (R Z1548 u86 86) u90 90),Z7286,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,Z2753,Z3690⟩,⟨⟨Z694,Z6304,Z694,Z694⟩,⟨(R u102 Z1953 102),Z7587,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3002,(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6564 u98 98),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u106 Z2172 106),Z3221,(R (R Z5308 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5972,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,Z7111,Z1394,Z1394⟩,(R u113 Z2531 113),Z3491⟩,⟨⟨(R u65 Z447 65),Z6163,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1631,(R Z7410 u88 88),Z1631,Z1631⟩,(R u63 Z2814 63),Z3761⟩,⟨⟨(R Z723 u110 110),(R Z6382 u88 88),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2016,(R Z7734 u98 98),Z2016,Z2016⟩,(R u127 Z3062 127),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6631,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2242,(R u127 Z3248 127),(R (R Z5360 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5413 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1242 26),Z6731,(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R Z2342 u110 110),(R u63 Z3270 63)⟩,⟨⟨(R u102 Z286 102),Z6034,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1469,(R Z7213 u88 88),Z1469,Z1469⟩,(R u116 (R u113 Z2624 113) 116),Z3595⟩,⟨⟨(R u12 Z580 12),Z6200,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u100 Z1796 100),(R Z7511 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 Z2886 116),Z3860⟩,⟨⟨(R u79 Z754 79),Z6452,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u102 (R u100 Z2067 100) 102),Z3120,(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1296 26),(R Z6907 u98 98),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3318⟩,⟨⟨Z349,Z6083,Z349,Z349⟩,⟨(R u26 Z1506 26),Z7246,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2707 49),Z3644⟩,⟨⟨(R u79 Z647 79),(R Z6240 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7538 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u113 Z2953 113),Z4764⟩,⟨⟨(R u79 Z792 79),Z6532,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u106 Z2110 106),Z3195,(R (R Z5286 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,(R Z7083 u88 88),Z1364,Z1364⟩,Z2505,Z3433⟩,⟨⟨(R Z403 u88 88),(R Z6130 u98 98),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7309 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R (R Z2777 u22 22) u38 38),Z3716⟩,⟨⟨Z702,Z6330,Z702,Z702⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z7636,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,(R Z3013 u90 90),Z4807⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6579,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R (R u106 Z2185 106) u110 110),(R Z3227 u110 110),(R (R Z5315 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5984,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1401,(R Z7130 u98 98),Z1401,Z1401⟩,(R u49 Z2546 49),Z3500⟩,⟨⟨Z459,Z6170,Z459,Z459⟩,⟨(R Z1654 u88 88),(R Z7489 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2837 127),Z3765⟩,⟨⟨(R u15 Z732 15),(R Z6398 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2028,(R Z7753 u98 98),Z2028,Z2028⟩,(R Z3093 u52 52),(R (R Z5075 u22 22) u86 86)⟩,⟨⟨Z1168,Z6651,Z1168,Z1168⟩,(R u12 Z2261 12),(R u127 Z3252 127),(R (R Z5367 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5458,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6750 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2347,(R u63 Z3274 63)⟩,⟨⟨Z300,(R Z6048 u88 88),Z300,Z300⟩,⟨Z1479,Z7220,Z1479,Z1479⟩,(R u113 Z2636 113),Z3616⟩,⟨⟨(R u12 Z588 12),Z6212,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1817 u97 97),(R Z7517 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u116 Z2897 116),Z3864⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6468,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R u102 Z2071 102),(R u63 Z3140 63),(R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5748,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1300 26),(R (R Z6949 u88 88) u98 98),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3326⟩,⟨⟨Z365,Z6099,Z365,Z365⟩,⟨(R u26 Z1513 26),Z7258,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2732 113),Z3651⟩,⟨⟨(R u79 Z659 79),Z6248,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1900 102),(R Z7551 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2961,(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R Z6543 u98 98),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,(R u106 Z2116 106),Z3200,(R (R Z5290 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z5864,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1371,(R Z7090 u88 88),Z1371,Z1371⟩,(R u49 Z2514 49),Z3452⟩,⟨⟨(R u1 Z414 1),Z6136,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7332,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2782 102),Z3739⟩,⟨⟨Z709,(R Z6356 u88 88),Z709,Z709⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z7647 u98 98),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,(R u63 Z3037 63),Z4889⟩,⟨⟨Z1023,Z6599,Z1023,Z1023⟩,Z2189,(R u63 Z3235 63),(R (R Z5326 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5996,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z7176,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,(R u49 Z2550 49),Z3519⟩,⟨⟨(R u106 Z503 106),(R Z6178 u88 88),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R Z7494 u88 88),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u127 Z2847 127),Z3813⟩,⟨⟨(R u79 Z742 79),(R Z6410 u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2039,(R Z3097 u52 52),(R (R Z5082 u22 22) u86 86)⟩,⟨⟨(R Z1177 u88 88),Z6672,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u106 Z2271 106),(R u127 Z3256 127),(R (R Z5372 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5403 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1191,Z6686,Z1191,Z1191⟩,(R u106 (R u100 Z2282 100) 106),(R u127 Z3261 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z6012,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7202 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u113 Z2572 113),Z3574⟩,⟨⟨(R u15 Z531 15),Z6186,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R Z7503 u88 88),Z1765,Z1765⟩,Z2859,Z3830⟩,⟨⟨(R u79 Z747 79),Z6423,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u102 (R u100 Z2057 100) 102),(R u116 Z3108 116),Z5135⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5504,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1289 26),(R Z6805 u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R (R Z2369 u38 38) u42 42),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z334 79),Z6067,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1496,Z7231,Z1496,Z1496⟩,(R u116 (R u100 Z2685 100) 116),Z3632⟩,⟨⟨(R u15 Z619 15),(R Z6220 u110 110),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z7525 u88 88) u98 98),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u49 Z2921 49),Z3878⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z6492,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,Z2076,(R u127 Z3162 127),(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1305 26),Z7040,(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z2477,Z3372⟩,⟨⟨Z378,Z6108,Z378,Z378⟩,⟨Z1536,(R Z7274 u110 110),Z1536,Z1536⟩,(R u113 Z2744 113),Z3680⟩,⟨⟨Z690,Z6290,Z690,Z690⟩,⟨Z1911,Z7571,Z1911,Z1911⟩,Z2992,(R (R Z4784 u22 22) u86 86)⟩,⟨⟨Z917,(R (R Z6555 u98 98) u110 110),Z917,Z917⟩,(R Z2135 u97 97),Z3214,(R (R Z5303 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5963,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1390,Z7100,Z1390,Z1390⟩,(R u113 Z2526 113),Z3463⟩,⟨⟨(R u65 Z440 65),Z6151,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,(R Z7400 u88 88),Z1606,Z1606⟩,(R u102 Z2796 102),Z3758⟩,⟨⟨(R Z720 u110 110),(R (R Z6364 u88 88) u98 98),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2002,Z7713,Z2002,Z2002⟩,(R u127 Z3056 127),Z4899⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6612,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2238,(R u63 Z3242 63),(R (R Z5352 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5407 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1235,Z6714,Z1235,Z1235⟩,Z2318,(R u63 Z3267 63)⟩,⟨⟨(R u102 Z277 102),Z6027,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1447,(R Z7207 u88 88),Z1447,Z1447⟩,(R u116 (R u113 Z2621 113) 116),Z3589⟩,⟨⟨(R u79 Z556 79),(R Z6194 u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7507 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z2881 u52 52),Z3848⟩,⟨⟨(R u79 Z751 79),Z6432,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u100 Z2062 100),(R u116 Z3114 116),Z5167⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5683,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1293 26),Z6822,(R u26 Z1293 26),(R u26 Z1293 26)⟩,Z2401,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z343 79),Z6079,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1501 26),Z7241,(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2700,Z3639⟩,⟨⟨(R u15 Z634 15),Z6230,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R (R Z7530 u88 88) u98 98),Z1871,Z1871⟩,(R u113 Z2946 113),Z3885⟩,⟨⟨(R u79 Z786 79),Z6507,(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2107 u33 33) u42 42),(R u127 Z3166 127),(R (R Z5260 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1311 26),Z7046,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R Z2502 u110 110),Z3395⟩,⟨⟨Z394,Z6120,Z394,Z394⟩,⟨(R Z1549 u90 90),(R Z7289 u110 110),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R Z2774 u38 38),Z3691⟩,⟨⟨Z695,(R Z6310 u98 98),Z695,Z695⟩,⟨(R u102 Z1954 102),(R Z7596 u98 98),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u106 Z3003 106),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨Z960,(R Z6567 u98 98),Z960,Z960⟩,(R u106 Z2178 106),(R Z3224 u110 110),(R (R Z5309 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5974 u88 88),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z7116,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,(R u113 Z2534 113),Z3495⟩,⟨⟨(R u65 Z449 65),Z6164,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1644,Z7439,Z1644,Z1644⟩,(R u63 Z2815 63),Z3762⟩,⟨⟨(R u15 Z727 15),(R (R Z6387 u88 88) u110 110),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2024,(R Z7736 u98 98),Z2024,Z2024⟩,(R u127 Z3063 127),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R Z1075 u81 81),Z6635,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2248,(R u127 Z3249 127),(R (R Z5361 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5415 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1273,(R Z6734 u88 88),Z1273,Z1273⟩,(R Z2343 u110 110),(R u63 Z3271 63)⟩,⟨⟨(R u102 Z288 102),Z6035,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1470,(R Z7214 u88 88),Z1470,Z1470⟩,(R u113 Z2632 113),Z3596⟩,⟨⟨(R u12 Z581 12),Z6204,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u100 Z1797 100),(R Z7513 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2888,Z3861⟩,⟨⟨(R u79 Z755 79),(R Z6456 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u102 (R u100 Z2068 100) 102),Z3124,(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1297 26),Z6910,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u63 (R u15 Z2421 15) 63),Z3319⟩,⟨⟨Z353,Z6084,Z353,Z353⟩,⟨(R u26 Z1507 26),Z7247,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2719 49),Z3645⟩,⟨⟨(R u79 Z648 79),Z6242,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7541 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u113 Z2955 113),(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z793 79),(R Z6535 u98 98),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u106 Z2112 106),Z3196,(R (R Z5287 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5856,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1366,(R Z7084 u88 88),Z1366,Z1366⟩,(R u49 Z2509 49),Z3434⟩,⟨⟨(R Z404 u88 88),(R Z6131 u98 98),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7311 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2778 u22 22) u38 38),Z3719⟩,⟨⟨Z703,(R Z6350 u88 88),Z703,Z703⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z7641,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,Z3018,Z4853⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6583,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u106 (R Z2186 u98 98) 106),(R Z3228 u110 110),(R (R Z5316 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5991 u98 98),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u12 Z1404 12),(R Z7136 u98 98),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u49 Z2547 49),Z3505⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z6172,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1655,(R Z7490 u88 88),Z1655,Z1655⟩,(R u127 Z2840 127),Z3773⟩,⟨⟨(R u15 Z734 15),(R Z6400 u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,Z2029,Z3094,(R (R Z5076 u22 22) u86 86)⟩,⟨⟨Z1171,Z6656,Z1171,Z1171⟩,(R (R Z2263 u36 36) u42 42),(R u127 Z3253 127),(R (R Z5369 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5495,Z35,Z35⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6754 u98 98),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2351,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z309 15),Z6051,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,Z7226,Z1480,Z1480⟩,(R u116 Z2678 116),Z3617⟩,⟨⟨(R u12 Z589 12),Z6213,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u100 Z1849 100),(R Z7521 u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u116 Z2902 116),Z3866⟩,⟨⟨(R u15 Z760 15),Z6472,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u102 Z2072 102),(R u127 Z3151 127),(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨Z88,Z5823,Z88,Z88⟩,⟨(R u26 Z1301 26),(R Z6958 u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3328⟩,⟨⟨Z366,Z6102,Z366,Z366⟩,⟨Z1516,Z7260,Z1516,Z1516⟩,(R u113 Z2733 113),Z3661⟩,⟨⟨(R u79 Z660 79),(R Z6256 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1901 102),(R Z7555 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2965,(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),(R Z6544 u98 98),(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90)⟩,(R u106 Z2119 106),Z3201,(R (R Z5291 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5869,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1375,(R Z7093 u88 88),Z1375,Z1375⟩,(R u49 Z2515 49),Z3454⟩,⟨⟨(R u1 Z415 1),Z6140,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7348,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2787 102),Z3742⟩,⟨⟨Z711,(R Z6358 u88 88),Z711,Z711⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),Z7653,(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,(R u127 Z3045 127),Z4890⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6600,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2191,(R u63 Z3237 63),(R (R Z5340 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5999,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u12 Z1413 12),Z7181,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u49 Z2551 49),Z3546⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6179 u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R Z7499 u88 88),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R u127 Z2849 127),Z3816⟩,⟨⟨(R u79 Z743 79),(R Z6411 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2040,(R u116 Z3099 116),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R Z1179 u88 88),(R Z6674 u110 110),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u100 Z2273 100),(R u127 Z3257 127),(R (R Z5392 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5404 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1192,Z6687,Z1192,Z1192⟩,(R u100 Z2285 100),(R u127 Z3263 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z6015 u110 110),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7203 u88 88),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u113 Z2574 113),Z3575⟩,⟨⟨(R u79 Z550 79),Z6188,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1782,(R Z7504 u88 88),Z1782,Z1782⟩,Z2863,Z3831⟩,⟨⟨(R u79 Z748 79),Z6424,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u102 Z2058 102),(R u116 Z3111 116),Z5144⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5605,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1290 26),Z6806,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R (R Z2370 u38 38) u42 42),(R u127 Z3296 127)⟩,⟨⟨(R u79 Z335 79),Z6068,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1497,Z7233,Z1497,Z1497⟩,(R u116 (R u100 Z2687 100) 116),Z3633⟩,⟨⟨(R u15 Z620 15),Z6226,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z7526 u88 88) u98 98),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u49 Z2932 49),Z3879⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6494 u98 98),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,Z2083,(R u127 Z3163 127),(R (R Z5239 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1306 26),Z7041,(R u26 Z1306 26),(R u26 Z1306 26)⟩,Z2478,Z3375⟩,⟨⟨Z380,Z6112,Z380,Z380⟩,⟨Z1542,Z7277,Z1542,Z1542⟩,(R u113 Z2745 113),Z3684⟩,⟨⟨Z691,(R Z6294 u88 88),Z691,Z691⟩,⟨Z1912,Z7577,Z1912,Z1912⟩,(R u106 Z2994 106),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨Z936,(R (R Z6556 u98 98) u110 110),Z936,Z936⟩,(R u106 Z2165 106),Z3216,(R (R Z5306 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z5964,Z194,Z194⟩,⟨Z1392,Z7106,Z1392,Z1392⟩,(R u113 Z2527 113),Z3488⟩,⟨⟨(R u65 Z441 65),Z6152,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R (R Z7401 u88 88) u98 98),Z1629,Z1629⟩,(R Z2801 u86 86),Z3759⟩,⟨⟨(R Z721 u110 110),(R Z6370 u88 88),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2004,Z7717,Z2004,Z2004⟩,(R u127 Z3057 127),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6615 u110 110),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2240,(R u63 Z3244 63),(R (R Z5355 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5409 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1236 26),Z6719,(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2338,(R u63 Z3268 63)⟩,⟨⟨(R u102 Z282 102),Z6028,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1452,(R Z7208 u88 88),Z1452,Z1452⟩,(R u116 (R u113 Z2622 113) 116),Z3591⟩,⟨⟨(R u79 Z557 79),(R Z6196 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7508 u88 88) u110 110),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2883,Z3854⟩,⟨⟨(R u79 Z752 79),Z6444,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u100 Z2063 100),(R u116 Z3115 116),Z5178⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1294 26),Z6900,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3300 127)⟩,⟨⟨(R u79 Z344 79),Z6080,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1503,Z7243,Z1503,Z1503⟩,(R u49 Z2705 49),Z3641⟩,⟨⟨(R u79 Z645 79),Z6231,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7534 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u113 Z2947 113),Z3886⟩,⟨⟨(R u79 Z787 79),Z6514,(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R Z2108 u33 33) u42 42),Z3177,(R (R Z5262 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5853,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z7052,Z1341,Z1341⟩,(R Z2503 u110 110),Z3397⟩,⟨⟨(R Z400 u88 88),Z6124,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1550 u86 86),Z7292,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2775 u22 22),Z3697⟩,⟨⟨Z696,(R Z6312 u98 98),Z696,Z696⟩,⟨(R u102 Z1960 102),Z7617,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u106 Z3005 106),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨Z961,(R Z6568 u98 98),Z961,Z961⟩,(R (R u106 (R Z2183 u98 98) 106) u110 110),Z3225,(R (R Z5310 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5976 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1398 26),Z7117,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3496⟩,⟨⟨(R u65 Z450 65),Z6167,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1645,(R Z7446 u98 98),Z1645,Z1645⟩,(R u63 Z2826 63),Z3763⟩,⟨⟨(R u15 Z730 15),(R Z6394 u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2025,(R Z7743 u98 98),Z2025,Z2025⟩,Z3071,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1129,(R Z6639 u110 110),Z1129,Z1129⟩,(R u12 Z2249 12),(R u127 Z3250 127),(R (R Z5362 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5416 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1274,(R Z6738 u98 98),Z1274,Z1274⟩,(R Z2344 u110 110),(R u63 Z3272 63)⟩,⟨⟨(R u102 Z291 102),Z6036,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1471,Z7215,Z1471,Z1471⟩,(R u113 Z2633 113),Z3613⟩,⟨⟨(R u12 Z585 12),Z6207,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u100 Z1798 100),(R Z7514 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u116 Z2891 116),Z3862⟩,⟨⟨(R u79 Z757 79),Z6460,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u102 (R u100 Z2069 100) 102),(R u63 Z3127 63),(R (R (R (R Z5197 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5740,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1298 26),(R Z6946 u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u127 (R u79 Z2437 79) 127),Z3320⟩,⟨⟨Z356,(R Z6087 u110 110),Z356,Z356⟩,⟨Z1510,(R Z7250 u98 98),Z1510,Z1510⟩,(R u113 Z2727 113),Z3647⟩,⟨⟨(R u79 Z657 79),Z6244,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1897 u33 33),(R Z7545 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u113 Z2956 113),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u79 Z794 79),(R Z6536 u98 98),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u106 Z2113 106),Z3197,(R (R Z5288 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z5857,Z139,Z139⟩,⟨Z1369,(R (R Z7085 u88 88) u98 98),Z1369,Z1369⟩,(R u49 Z2510 49),Z3437⟩,⟨⟨(R Z405 u88 88),(R Z6132 u98 98),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7315 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2779 u22 22) u38 38),Z3722⟩,⟨⟨Z705,(R Z6352 u88 88),Z705,Z705⟩,⟨(R u102 (R Z1973 u98 98) 102),Z7642,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,(R u63 Z3024 63),Z4877⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6587 u110 110),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z3229 u110 110),(R (R Z5324 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5992 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 (R u12 Z1406 12) 26),Z7157,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,(R u49 Z2548 49),Z3506⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6174,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R Z1656 u88 88),(R (R Z7491 u88 88) u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2841 127),Z3810⟩,⟨⟨(R u15 Z735 15),Z6404,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2030,(R Z3095 u52 52),(R (R Z5077 u22 22) u86 86)⟩,⟨⟨Z1174,Z6667,Z1174,Z1174⟩,(R u106 Z2269 106),(R u127 Z3254 127),(R (R Z5370 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6793 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2352,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z320 15),Z6056,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1482,Z7227,Z1482,Z1482⟩,(R u116 (R u100 Z2679 100) 116),Z3618⟩,⟨⟨(R u12 Z590 12),Z6214,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z7522 u88 88) u98 98),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R Z2909 u88 88),Z3868⟩,⟨⟨(R u15 Z761 15),Z6474,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u100 Z2073 100),(R u127 Z3152 127),(R (R (R (R Z5204 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1302 26),Z6975,(R u26 Z1302 26),(R u26 Z1302 26)⟩,Z2454,Z3352⟩,⟨⟨Z369,Z6103,Z369,Z369⟩,⟨(R u26 Z1519 26),Z7267,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2738 113),Z3663⟩,⟨⟨Z671,Z6264,Z671,Z671⟩,⟨(R u102 Z1905 102),(R Z7559 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u26 Z2969 26),(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R Z6547 u98 98),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,Z2121,Z3208,(R (R Z5299 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5955,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1376,(R Z7094 u88 88),Z1376,Z1376⟩,(R u49 Z2518 49),Z3456⟩,⟨⟨(R u1 Z426 1),Z6143,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7355 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2790,Z3745⟩,⟨⟨Z714,(R Z6360 u88 88),Z714,Z714⟩,⟨Z1977,Z7667,Z1977,Z1977⟩,(R u127 Z3049 127),Z4891⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6603,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2212,(R u63 Z3238 63),(R (R Z5346 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,Z6000,Z244,Z244⟩,⟨Z1427,Z7183,Z1427,Z1427⟩,(R u116 (R u113 Z2568 113) 116),Z3550⟩,⟨⟨Z512,(R Z6180 u88 88),Z512,Z512⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z7500 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u127 Z2850 127),Z3817⟩,⟨⟨(R u79 Z744 79),(R Z6412 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2050,(R u116 Z3105 116),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R Z1180 u88 88),Z6682,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u100 Z2276 100),(R u127 Z3258 127),(R (R Z5393 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5405 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1202,(R Z6695 u110 110),Z1202,Z1202⟩,Z2295,(R u63 Z3265 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z6023,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7204 u88 88),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u113 Z2576 113),Z3578⟩,⟨⟨(R u79 Z551 79),Z6190,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,(R Z7505 u88 88),Z1783,Z1783⟩,Z2875,Z3832⟩,⟨⟨(R u79 Z749 79),Z6428,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u102 Z2059 102),(R u116 Z3112 116),Z5145⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5606,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1291 26),Z6818,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R Z2371 u42 42),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z340 79),Z6071,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1499,Z7236,Z1499,Z1499⟩,(R u116 (R u100 Z2690 100) 116),Z3635⟩,⟨⟨(R u15 Z621 15),Z6227,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z7527 u88 88) u98 98) u110 110),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u113 Z2940 113),Z3880⟩,⟨⟨(R u15 Z767 15),(R Z6496 u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z2104 u33 33) u42 42),(R u127 Z3164 127),(R (R Z5243 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1307 26),Z7042,(R u26 Z1307 26),(R u26 Z1307 26)⟩,Z2479,Z3378⟩,⟨⟨Z383,(R Z6114 u88 88),Z383,Z383⟩,⟨(R (R Z1547 u86 86) u90 90),Z7285,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2750,Z3686⟩,⟨⟨Z692,Z6300,Z692,Z692⟩,⟨(R Z1923 u97 97),Z7581,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u106 Z2997 106),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6563 u98 98),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u106 Z2166 106),Z3218,(R (R Z5307 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5968,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,Z7107,Z1393,Z1393⟩,(R u113 Z2530 113),Z3489⟩,⟨⟨(R u65 Z446 65),(R Z6155 u110 110),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1630,(R Z7406 u88 88),Z1630,Z1630⟩,Z2806,Z3760⟩,⟨⟨(R Z722 u110 110),(R Z6376 u88 88),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2015,Z7725,Z2015,Z2015⟩,(R u127 Z3061 127),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6623,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2241,(R u63 Z3247 63),(R (R Z5359 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5412 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1241 26),(R Z6721 u98 98),(R u26 Z1241 26),(R u26 Z1241 26)⟩,Z2339,(R u63 Z3269 63)⟩,⟨⟨Z284,Z6031,Z284,Z284⟩,⟨Z1468,(R Z7210 u88 88),Z1468,Z1468⟩,(R u116 (R u113 Z2623 113) 116),Z3593⟩,⟨⟨(R u12 Z579 12),Z6199,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7510 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R Z2884 u52 52),Z3858⟩,⟨⟨(R u79 Z753 79),Z6448,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2066,(R u116 Z3117 116),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5727,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1295 26),(R Z6903 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3317⟩,⟨⟨(R u79 Z346 79),Z6082,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1504,(R Z7244 u110 110),Z1504,Z1504⟩,(R u49 Z2706 49),Z3642⟩,⟨⟨(R u79 Z646 79),Z6232,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7537 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u113 Z2952 113),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),Z6527,(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2109 u33 33),Z3194,(R (R Z5264 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z7082 u88 88),Z1343,Z1343⟩,(R Z2504 u110 110),Z3432⟩,⟨⟨(R Z402 u88 88),Z6128,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7308 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R (R Z2776 u22 22) u38 38),Z3703⟩,⟨⟨Z697,Z6323,Z697,Z697⟩,⟨(R u102 Z1966 102),(R Z7633 u98 98),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u106 Z3008 106),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨Z963,Z6575,Z963,Z963⟩,(R (R u106 (R Z2184 u98 98) 106) u110 110),(R Z3226 u110 110),(R (R Z5314 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5980,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u12 Z1400 12),Z7127,(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2541,Z3498⟩,⟨⟨(R u65 Z452 65),Z6168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1653 u88 88),(R Z7448 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u127 Z2834 127),Z3764⟩,⟨⟨(R u15 Z731 15),(R Z6395 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2027,(R Z7749 u98 98),Z2027,Z2027⟩,(R Z3092 u52 52),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨Z1130,Z6647,Z1130,Z1130⟩,(R u12 Z2252 12),(R u127 Z3251 127),(R (R Z5365 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5417 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1277,Z6747,Z1277,Z1277⟩,(R Z2345 u110 110),(R u63 Z3273 63)⟩,⟨⟨(R Z294 u86 86),(R Z6046 u88 88),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1478,Z7216,Z1478,Z1478⟩,(R u113 Z2635 113),Z3615⟩,⟨⟨(R u12 Z586 12),Z6208,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u100 Z1799 100),(R Z7515 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 Z2896 116),Z3863⟩,⟨⟨Z758,Z6464,Z758,Z758⟩,(R u102 Z2070 102),(R u63 Z3128 63),(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1299 26),(R Z6947 u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3324⟩,⟨⟨Z359,Z6095,Z359,Z359⟩,⟨(R u26 Z1512 26),(R Z7252 u98 98),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2731 113),Z3649⟩,⟨⟨(R u79 Z658 79),Z6246,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1899 102),(R Z7547 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2958 113),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6539 u98 98),Z864,Z864⟩,(R u106 Z2115 106),Z3199,(R (R Z5289 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5860,Z141,Z141⟩,⟨Z1370,(R Z7088 u88 88),Z1370,Z1370⟩,(R u49 Z2511 49),Z3451⟩,⟨⟨Z406,Z6135,Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7319 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2781,Z3729⟩,⟨⟨Z708,(R Z6354 u88 88),Z708,Z708⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7645 u98 98),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u63 Z3025 63),Z4878⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6595,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R u106 (R Z2188 u98 98) 106) u110 110),(R u63 Z3233 63),(R (R Z5325 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5995,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1407 26),Z7172,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u49 Z2549 49),Z3517⟩,⟨⟨(R u106 Z492 106),Z6176,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1657 u88 88),(R Z7493 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z2846 127),Z3811⟩,⟨⟨(R u15 Z741 15),Z6408,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2038,(R Z3096 u52 52),(R (R Z5080 u22 22) u86 86)⟩,⟨⟨(R Z1176 u88 88),Z6668,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u106 (R u100 Z2270 100) 106),(R u127 Z3255 127),(R (R Z5371 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5497,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6794 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2358,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z328 79),(R Z6063 u98 98),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1494,Z7229,Z1494,Z1494⟩,(R u116 (R u100 Z2681 100) 116),Z3619⟩,⟨⟨(R u12 Z591 12),Z6216,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z7523 u88 88) u98 98),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2912,Z3874⟩,⟨⟨(R u15 Z762 15),Z6476,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u100 Z2074 100),(R u127 Z3153 127),(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1303 26),(R Z6994 u98 98),(R u26 Z1303 26),(R u26 Z1303 26)⟩,Z2465,Z3357⟩,⟨⟨Z372,Z6104,Z372,Z372⟩,⟨Z1529,Z7272,Z1529,Z1529⟩,(R u113 Z2739 113),Z3665⟩,⟨⟨Z688,Z6272,Z688,Z688⟩,⟨(R u102 Z1906 102),(R Z7560 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u26 Z2978 26),(R (R Z4782 u20 20) u84 84)⟩,⟨⟨(R (R (R Z914 u81 81) u84 84) u90 90),(R Z6548 u98 98),(R (R (R Z914 u81 81) u84 84) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90)⟩,Z2122,Z3210,(R (R Z5300 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5956,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1382,Z7095,Z1382,Z1382⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3458⟩,⟨⟨(R u65 Z434 65),Z6148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7357 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2791 102),Z3746⟩,⟨⟨Z718,(R (R Z6362 u88 88) u98 98),Z718,Z718⟩,⟨Z1978,Z7672,Z1978,Z1978⟩,(R u127 Z3050 127),Z4892⟩,⟨⟨Z1063,Z6608,Z1063,Z1063⟩,Z2214,(R u63 Z3239 63),(R (R Z5349 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,Z6003,Z247,Z247⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7190,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u116 (R u113 Z2569 113) 116),Z3566⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6182,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z7501 u88 88),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u127 Z2852 127),Z3823⟩,⟨⟨(R u79 Z745 79),Z6416,(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2051 u36 36) u38 38),(R u116 Z3106 116),(R (R Z5086 u22 22) u86 86)⟩,⟨⟨Z1181,Z6683,Z1181,Z1181⟩,(R u106 (R u100 Z2279 100) 106),(R u127 Z3259 127),(R (R Z5394 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20009 ok20009)
