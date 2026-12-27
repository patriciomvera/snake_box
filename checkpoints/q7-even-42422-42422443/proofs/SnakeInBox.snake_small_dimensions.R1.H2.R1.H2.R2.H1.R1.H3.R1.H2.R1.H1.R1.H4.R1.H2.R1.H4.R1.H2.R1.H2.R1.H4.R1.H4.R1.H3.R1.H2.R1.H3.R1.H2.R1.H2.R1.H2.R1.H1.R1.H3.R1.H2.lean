import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 8560054936911655288840) (lf 57349)) (node (lf 6912663591) (lf 13087752250) (lf 1098993765584617532) (lf 6912663591)) (node (lf 56630687899719) (lf 1116987273641525292) (lf 56630687899719) (lf 56630687899719)) (node (lf 68727060930605) (lf 1098953083654234120) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3539273) (lf 6789167508031340363788) (lf 5033517067)) (node (lf 11745452199) (lf 1135030262339436640) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 8043645206227906461748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 134155384815636) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715085) (lf 3375481) (lf 129749620326420) (lf 10805715085)) (node (lf 134152768102578) (lf 1134986279256752144) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555816989) (lf 105558754000960) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 909832140437930040) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569877) (lf 837764093187670060) (lf 1044928579018129450) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 119857237147676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 136354475212896) (lf 7315726437) (lf 7315726437)) (node (lf 974943) (lf 1098989372571549770) (lf 974943) (lf 974943)))) (node (node (node (lf 1204363) (lf 3244331) (lf 9002839845076273135624) (lf 1204363)) (node (lf 7046750217) (lf 1008911876090257472) (lf 9003002007648207601732) (lf 7046750217)) (node (lf 57729259987013) (lf 9298140892434703007788) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399415980) (lf 1004410478438940684) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9887652997286160605194) (lf 3391829) (lf 7305793435686459179020) (lf 9887652997286160605194)) (node (lf 16174653585) (lf 9297861653864642740240) (lf 16174653585) (lf 16174653585)) (node (lf 51132995510293) (lf 136351522422836) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329415221) (lf 1004423674323501094) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 1044956066809085972) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 1080969471202066496) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018041) (lf 115461539381308) (lf 17249018041) (lf 17249018041))) (node (node (lf 221207) (lf 1080958479508570156) (lf 1098976173398392882) (lf 221207)) (node (lf 35738221912093) (lf 9150666010240467468316) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008067021611204) (lf 1135030259721961556) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9445859000902036996286) (lf 1098999263142862940) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 7453376393276635529224) (lf 9463472261)) (node (lf 102815948431499) (lf 1335380) (lf 9003056058540317540434) (lf 102815948431499)) (node (lf 981897982089117834) (lf 9150422825756193669166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 105014500835348) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3318163) (lf 91263491948564) (lf 1171471)) (node (lf 11289668611578937106450) (lf 8264952072126085890064) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16577650839) (lf 9298023804341949300790) (lf 16577650839) (lf 16577650839)) (node (lf 139104664461493) (lf 945860936517435434) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 1008913528579162128) (lf 9002812839971183280166) (lf 12282159239)) (node (lf 8120639543) (lf 810733700471226396) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 16912449608) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 909834883244310596) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 107214463893556) (lf 990893079265771576) (lf 1826967)) (node (lf 1564859) (lf 810742496564248620) (lf 1564859) (lf 1564859)) (node (lf 7584161895) (lf 74773166194696) (lf 7584161895) (lf 7584161895)) (node (lf 17249018097) (lf 7305541231908302716936) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 9003056017858387312648) (lf 13355835527)) (node (lf 7315365933) (lf 981897981551394894) (lf 7315365933) (lf 7315365933)) (node (lf 15101190289) (lf 6863008549512073887796) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 108858027065364) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 3244397) (lf 1098976173398310932) (lf 9346855575561)) (node (lf 3825639475) (lf 9298023783451228373008) (lf 3825639475) (lf 3825639475)) (node (lf 121510733439131) (lf 9150449853951027707962) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 1004410480989077554) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 13087506460) (lf 7748542329347709157414) (lf 10537361555)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 123159127523406) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 909835982755938374) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843361) (lf 12215148598) (lf 8560280143281303289912) (lf 1843361)) (node (lf 680003) (lf 837764094328520748) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 891817738707189768) (lf 7315742795) (lf 7315742795)) (node (lf 3260685) (lf 1044909887320129544) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3293473) (lf 7305712368694143107080) (lf 155655)) (node (lf 127005338427527) (lf 1008908582051905594) (lf 1062977062656868412) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 117659287601196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590572) (lf 105012755857420) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3260747) (lf 8117333081340843999244) (lf 13624254603)) (node (lf 16040452263) (lf 1135039058432458864) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 12080185396) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 860288695038050342) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3473785) (lf 990899676335603732) (lf 1204243)) (node (lf 1499191) (lf 9150566924451595370512) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 1135012667535720512) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554745) (lf 1044940129259290680) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 94562832375852) (lf 8707746001783609655338) (lf 121506572230797)) (node (lf 35738222026797) (lf 138548935098396) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 138555109113976) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 1044950575089516626) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3375405) (lf 945830694041911304) (lf 1597587)) (node (lf 7046897673) (lf 1335368) (lf 8117513257211776352326) (lf 7046897673)) (node (lf 1477237857281687560) (lf 6862999539014284247086) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584211023) (lf 945860934504169484) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 3424599) (lf 8560181039900245147660) (lf 95117487743115)) (node (lf 131953073684624) (lf 94567664025616) (lf 131953073684624) (lf 131953073684624)) (node (lf 12544200348022960848916) (lf 1080962874132299828) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329169461) (lf 1062940778773078054) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 6567806593440074252326) (lf 83418980840616371454885892)) (node (lf 135801968418967) (lf 9150359765465805717532) (lf 135801968418967) (lf 135801968418967)) (node (lf 1135030266232520860) (lf 8855446067257749012544) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 122610311200828) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 878300895061114926) (lf 9002893911361545863218) (lf 86441664369572614215221262)) (node (lf 68723570810925) (lf 6862972516317008347180) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 9298276023513268551766) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 1062977070374420584) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9002902895471056437256) (lf 1105927)) (node (lf 8633913991695816810658) (lf 14631067738) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695823) (lf 9298023799943902789678) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 122606955347988) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3473761) (lf 990883183660941332) (lf 5301985295)) (node (lf 100617462112403) (lf 8264961079325340647440) (lf 100617462112403) (lf 100617462112403)) (node (lf 2040023) (lf 12214501430) (lf 2040023) (lf 2040023)) (node (lf 1117027414004498612) (lf 1044928579018416170) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237129) (lf 774708756574732316) (lf 8560118003799113007142) (lf 1237129)) (node (lf 8120705081) (lf 7084369465202851627036) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 131948912214088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084845) (lf 1004418178778546244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346525) (lf 981883685752750132) (lf 7305793459875714990136) (lf 4362346525)) (node (lf 70922862567457) (lf 9297969755648862617644) (lf 70922862567457) (lf 70922862567457)) (node (lf 7584161865) (lf 1004393985495842824) (lf 7584161865) (lf 7584161865)) (node (lf 17248821441) (lf 8707493781512778776584) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 828739301008375820) (lf 7305658333200028598407)) (node (lf 11611234445) (lf 123158389325908) (lf 11611234445) (lf 11611234445)) (node (lf 15034073232) (lf 819754093865517108) (lf 15034073232) (lf 15034073232)) (node (lf 16175177961) (lf 115455096930324) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 909828284765110292) (lf 1224988445433233416)) (node (lf 7852171315) (lf 1008885487811231760) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 1135009369000837178) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 1044957721042681906) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 981874339434151964) (lf 8560280133385698639910) (lf 12550627475)) (node (lf 67624059232299) (lf 8043645193033766928412) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 14630469716) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131228) (lf 1004423676470984774) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 981891933365026870) (lf 891820483057057852) (lf 1368227)) (node (lf 1728707) (lf 864785691287486508) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 909801897895477256) (lf 16040960235) (lf 16040960235)) (node (lf 3440913) (lf 6789149491433807593480) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 828737102253850632) (lf 1138821)) (node (lf 1035923583015338118) (lf 1135009371618508858) (lf 8117459212916736180292) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 136350985551916) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127639725) (lf 860280996711710732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624369291) (lf 3440975) (lf 7231952416195958210572) (lf 13624369291)) (node (lf 12953444525) (lf 702640711539064848) (lf 12953444525) (lf 12953444525)) (node (lf 8929206034056095482002) (lf 1080962874132201524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 882796792805621798) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 3219847) (lf 945864778902454292) (lf 5570453523)) (node (lf 65424633258007) (lf 9298239956233342550032) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492374438441861204) (lf 119859653066816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283625) (lf 1098979471933562936) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120957017759898) (lf 13087637548) (lf 8707854088174666743850) (lf 120957017759898)) (node (lf 33539064504349) (lf 1008892084881096732) (lf 33539064504349) (lf 33539064504349)) (node (lf 958565) (lf 1135020364117213262) (lf 958565) (lf 958565)) (node (lf 2056439) (lf 1062964968028889170) (lf 2056439) (lf 2056439)))) (node (node (node (lf 73733) (lf 3457327) (lf 1098953083654209544) (lf 73733)) (node (lf 32438747488267) (lf 117660831105096) (lf 9003056051943247773766) (lf 32438747488267)) (node (lf 12175328519692063694914) (lf 7600869301964008489006) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 1004423672578670604) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 3440987) (lf 8117513225325939146764) (lf 95118293082253)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 7084387493895012302902) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434676543674628493180980) (lf 860285396771553322) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691175943) (lf 774708755769425936) (lf 8117333095634495160358) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 7600842270470639566876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 9298276011418640646208) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 127558314950716) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 927848737299611694) (lf 8117513246216660074546) (lf 1564833)) (node (lf 95509714816837451367415836) (lf 783720898799976492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257831) (lf 9150666047623862812768) (lf 15638257831) (lf 15638257831)) (node (lf 8658034753) (lf 1099008064269221996) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 9002920909869565952008) (lf 4764852231)) (node (lf 1417261) (lf 16107462768) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 117659421818926) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 101161445556244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3162467) (lf 828755793682972692) (lf 13892722831)) (node (lf 133603213631667) (lf 8264979093723850162192) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 1116992771199762486) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 1062972119015325738) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515681) (lf 878300893853155356) (lf 891803990382575654) (lf 1515681)) (node (lf 12953526455) (lf 9150404801462079504412) (lf 12953526455) (lf 12953526455)) (node (lf 2105569) (lf 1008926169741606984) (lf 2105569) (lf 2105569)) (node (lf 68727329366077) (lf 1044942878508122180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092321) (lf 1135006073083625524) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 11806492703664705601568) (lf 100067101294636) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 828737104602660872) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 801715503818244104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9731907719) (lf 3293509) (lf 1044912086343385100) (lf 9731907719)) (node (lf 129753983303820) (lf 1135024766928781398) (lf 129753983303820) (lf 129753983303820)) (node (lf 16107962512) (lf 102266661453876) (lf 16107962512) (lf 16107962512)) (node (lf 17248952553) (lf 122610311200788) (lf 17248952553) (lf 17248952553))) (node (node (lf 79724190736521) (lf 3482023) (lf 1062950674377408532) (lf 79724190736521)) (node (lf 7852204085) (lf 117657408552976) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029675210) (lf 136351925076026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 105015708975160) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 1080971123422527516) (lf 7453286339975785627690) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 10469572636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 16912449620) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703836) (lf 1062958370959122502) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 368645) (lf 1080971125167358006) (lf 1098986069003108412) (lf 368645)) (node (lf 11953940565910645915652) (lf 8265006130714777223212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 990896930509520904) (lf 16040943819) (lf 16040943819)) (node (lf 3178773) (lf 8560036922513145774088) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 7748461248061741924360) (lf 1138823)) (node (lf 319497) (lf 13087801408) (lf 8117513256112264724548) (lf 319497)) (node (lf 963883583311200390) (lf 1008900880974118956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127590573) (lf 105012756185100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740152582155) (lf 3195219) (lf 945832893065166860) (lf 24740152582155)) (node (lf 16174817455) (lf 8043483056850111528976) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158341) (lf 117659824472116) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 945860936248999974) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 3441021) (lf 1044946171204288532) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 6715389547731715719196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441811996) (lf 138551351017536) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905641238713) (lf 108864469516348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270363) (lf 963864889196724268) (lf 828760191998033970) (lf 270363)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1008926169741606996) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 1044957723861254236) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 8117450172732132589576) (lf 4630618117)) (node (lf 10994736874783114616842) (lf 131952334995528) (lf 8707908148962381332554) (lf 10994736874783114616842)) (node (lf 99740291233317385788735498) (lf 100067235512366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1062954524816015372) (lf 16175194319) (lf 16175194319))) (node (node (lf 774698310208405636) (lf 3178845) (lf 8707908114877520871436) (lf 774698310208405636)) (node (lf 32439284424723) (lf 7084360451406527102992) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 105565330604086) (lf 16577650899) (lf 16577650899)) (node (lf 139104664576181) (lf 882810541734133802) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1499287) (lf 864780748316999696) (lf 7453286337776762372134) (lf 1499287)) (node (lf 3825655861) (lf 6862999529118679597084) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 14630469704) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 134155384815676) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 878301994975412276) (lf 882806686598266936) (lf 1564827)) (node (lf 516155) (lf 7084360466799689891884) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 107764958093380) (lf 16577781927) (lf 16577781927)) (node (lf 17249050873) (lf 6272523563778688778248) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 9002956938666584981512) (lf 10134560903)) (node (lf 33538124898317) (lf 16912769148) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165199) (lf 136351119769646) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200706664) (lf 14965768212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3309923) (lf 97860561813524) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 7896071233846752313360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 864793387868880954) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798647) (lf 105015306321970) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 864780749122306076) (lf 1098969576328626214) (lf 3959660571)) (node (lf 136902151184565) (lf 837755298235498524) (lf 136902151184565) (lf 136902151184565)) (node (lf 942181) (lf 1135043453861691464) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 1062957271447494724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12953329821) (lf 878304194132918326) (lf 8707755016679445807160) (lf 12953329821)) (node (lf 1153027620231119008) (lf 9297978762848117375020) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136355080093924) (lf 122604673794056) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 891787497707831304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 3227975) (lf 6789149493632830849036) (lf 2885787659)) (node (lf 61026049810447) (lf 1080987066810892384) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026216531) (lf 864790089333997620) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 129755190755348) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 3277173) (lf 111055640952852) (lf 88520417976457)) (node (lf 64325524299797) (lf 138548129792016) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515496) (lf 882806688410271800) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143888187405) (lf 878300894926897196) (lf 7231952432688632627242) (lf 18143888187405)) (node (lf 138001260109979) (lf 1134992876326420508) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 123159932829786) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 1044946177043005514) (lf 1056863) (lf 1056863))) (node (node (lf 1315106070263595012) (lf 864793393975787578) (lf 1044946171204288572) (lf 1315106070263595012)) (node (lf 125357547602052) (lf 11543314476) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 1044909887320743944) (lf 15772246187) (lf 15772246187)) (node (lf 3326229) (lf 765686707470549000) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 8707628889501600137224) (lf 90117)) (node (lf 30239724199943) (lf 102265520816186) (lf 1044956066809086012) (lf 30239724199943)) (node (lf 47833655336967) (lf 1135001672419442732) (lf 47833655336967) (lf 47833655336967)) (node (lf 110016824881924623630630956) (lf 1098983321566609416) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3162443) (lf 765688906493804556) (lf 9597722763)) (node (lf 11745452175) (lf 1135030264486920288) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 8265006135112823734324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 860280998456541222) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187981) (lf 3408249) (lf 134148203708436) (lf 1187981)) (node (lf 134152768102578) (lf 9150548910053085855760) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605909) (lf 1008911876090298432) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710125199416) (lf 1004418177973239864) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569869) (lf 878304193461829676) (lf 1062942977796046890) (lf 51131384569869)) (node (lf 1126004372998013082) (lf 123155772080156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 138553498501216) (lf 7852597349) (lf 7852597349)) (node (lf 909407) (lf 1098989367538212938) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3260715) (lf 882780298319200264) (lf 1335435)) (node (lf 466953) (lf 1080969474624847936) (lf 8707908145663846449220) (lf 466953)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598572) (lf 891789698409218060) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 8117450174931155845132) (lf 9887652997285959254020)) (node (lf 16174817425) (lf 6641602564839673528336) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045589) (lf 138550545711156) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1044940128051331110) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 1098999263142838292) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 774704903452196892) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295962) (lf 1116998268757901376) (lf 138553499295962) (lf 138553499295962)) (node (lf 16712016057) (lf 115455096930364) (lf 16712016057) (lf 16712016057))) (node (node (lf 221199) (lf 1116987276527599660) (lf 7305793456577180106802) (lf 221199)) (node (lf 68723839311917) (lf 9298239962830412316700) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 1135039055815114836) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 1099000919389798492) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3473719) (lf 7748524298456525225992) (lf 13221568645)) (node (lf 102816082649227) (lf 1597524) (lf 8707908158857985982556) (lf 102816082649227)) (node (lf 1053955576127045770) (lf 105564793733166) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 91265840758804) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3375457) (lf 882796790993436692) (lf 3154255887)) (node (lf 11289920813158069854226) (lf 8855247882485865283600) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798001593970114710) (lf 12214403126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863588) (lf 990896932791222314) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 1080953530431176720) (lf 828753594928267302) (lf 14429642887)) (node (lf 4362543157) (lf 8043591149838238384156) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922204) (lf 117653516222536) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 16846119099) (lf 1004413780731969604) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 12080930868) (lf 1044936275599523896) (lf 1564815)) (node (lf 1564855) (lf 7896017206044386557996) (lf 1564855) (lf 1564855)) (node (lf 8121032807) (lf 122604673466376) (lf 8121032807) (lf 8121032807)) (node (lf 17249018049) (lf 7453115184498247565320) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 9003074032256896827400) (lf 11208417415)) (node (lf 7315234829) (lf 1008919579315667022) (lf 7315234829) (lf 7315234829)) (node (lf 16174932113) (lf 7084369478396991160372) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 122608834625556) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 3260781) (lf 101159096746004) (lf 18143082815497)) (node (lf 4094074931) (lf 9664266256) (lf 4094074931) (lf 4094074931)) (node (lf 138003542139083) (lf 9298023806540972556346) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 945860937054306354) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 927831143905607708) (lf 8707773021182350671910) (lf 10537361547)) (node (lf 33539064487979) (lf 864776895194464284) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 136353267253326) (lf 1925349) (lf 1925349)) (node (lf 141304224719069) (lf 945864778902454335) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12953329809) (lf 13087719478) (lf 9003002001051137835064) (lf 12953329809)) (node (lf 1614019) (lf 8264979109117012951084) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 891787499385962504) (lf 7315742763) (lf 7315742763)) (node (lf 3293453) (lf 1062924286098046984) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8117369107938839773192) (lf 155659)) (node (lf 127005875298439) (lf 1008913531397734458) (lf 1099005860212703292) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 119858310889516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314358828) (lf 76972189450252) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3293515) (lf 8560054939110678544396) (lf 11476787339)) (node (lf 16040452239) (lf 6641530507245635469328) (lf 16040452239) (lf 16040452239)) (node (lf 981902380672499858) (lf 98961684234292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 1004403883113906214) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 3506553) (lf 1044942872669356052) (lf 1543675923)) (node (lf 31339772796967) (lf 9150593946049359642640) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 113262583201856) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130793) (lf 1044936275599810616) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506840682637) (lf 107213927022636) (lf 8560181056392919564330) (lf 121506840682637)) (node (lf 35738222026781) (lf 7896134290838605381660) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 963883575726997582) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 1044950569250971730) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 990866690986704904) (lf 7158066364012550996100)) (node (lf 1333122668064718856) (lf 1597512) (lf 8560280150977884684358) (lf 1333122668064718856)) (node (lf 1477237857281671176) (lf 7084360467899201519662) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7584210991) (lf 945832893937762316) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 3490135) (lf 8707754992490189996044) (lf 95118293049483)) (node (lf 1080969475363537040) (lf 8264916043329066860560) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 12544308438262509879316) (lf 1135006070466052148) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389332) (lf 1098983323579875366) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645553156100) (lf 1335363) (lf 765703200144965670) (lf 10182981059645553156100)) (node (lf 7010591510958326464662) (lf 9297933718055750565916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 9150593972437638709312) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615675) (lf 127550328660028) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 878301994572759086) (lf 8560181060790966075442) (lf 1319067)) (node (lf 68723570810909) (lf 7084333445201925619756) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 8855446081551400173658) (lf 16040927463) (lf 16040927463)) (node (lf 8658067521) (lf 1099005865245966440) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 8117477194329896861704) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 14631329882) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 11677532206) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 105015306240020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3490145) (lf 1044926379994693652) (lf 9731956875)) (node (lf 133602945179827) (lf 9150404794865009737744) (lf 133602945179827) (lf 133602945179827)) (node (lf 2040033) (lf 123157516910646) (lf 2040033) (lf 2040033)) (node (lf 1135041812513980596) (lf 1044957720505810986) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515671) (lf 878296495806578716) (lf 8707691956389057855526) (lf 1515671)) (node (lf 106115288719541) (lf 819740898920677404) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585337444088922144) (lf 136347495596104) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926889558077) (lf 990899682979577924) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6509830173) (lf 1008905283517022260) (lf 7453367412465659838520) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 6863008545114027376684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121032777) (lf 860280996443275272) (lf 8121032777) (lf 8121032777)) (node (lf 9482761497348356702400) (lf 9002641686692668473352) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1122313) (lf 3195205) (lf 76969840640012) (lf 1122313)) (node (lf 15906218155) (lf 981902377450422358) (lf 15906218155) (lf 15906218155)) (node (lf 16107815056) (lf 8264961099116549947444) (lf 16107815056) (lf 16107815056)) (node (lf 17248952557) (lf 122609640030228) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784716) (lf 3408241) (lf 945857082320945172) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 1116971880478736400) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 12482936890) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 1062954527366152242) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1008895937198424092) (lf 8707908129171172032550) (lf 14698111123)) (node (lf 32439015923739) (lf 8265006121918684200988) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 15033172052) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975724) (lf 1044943978019749958) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1400995) (lf 1008906383028650038) (lf 945863679390810172) (lf 1400995)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 945860934235734024) (lf 16846266603) (lf 16846266603)) (node (lf 3457297) (lf 747672308961034248) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 7231952413996934955016) (lf 1204357)) (node (lf 1035927981061849222) (lf 1135014320964337722) (lf 8707755023276515573828) (lf 1035927981061849222)) (node (lf 118211393151111) (lf 138550008840236) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 860285394758287372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3457359) (lf 8117396131735627300876) (lf 13624500363)) (node (lf 11745468561) (lf 85771570872336) (lf 11745468561) (lf 11745468561)) (node (lf 51132995625029) (lf 1135006070465953844) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 1004410480183771174) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 3375485) (lf 1044943972181000212) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 9298275985030361579536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12839366271999406669852) (lf 123158187999296) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018101) (lf 107764957872188) (lf 17249018101) (lf 17249018101))) (node (node (lf 990879889489084556) (lf 927836092177694764) (lf 9003001993354556440618) (lf 990879889489084556)) (node (lf 68723570860085) (lf 1080949679992766492) (lf 68723570860085) (lf 68723570860085)) (node (lf 827461) (lf 8265105228598277226574) (lf 827461) (lf 827461)) (node (lf 2056431) (lf 1099000918718709842) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 7305793433487435923464) (lf 4630585349)) (node (lf 58827831894059) (lf 119859854393416) (lf 8560235117180634153034) (lf 58827831894059)) (node (lf 12175256455500754599946) (lf 810743596075876398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 1044940126306500620) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 3473755) (lf 8560235083095773691916) (lf 95118293049477)) (node (lf 32439284441139) (lf 7084333429808762830864) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 102266795671606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187076642734132) (lf 860288695306485802) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838921751) (lf 810737552788455440) (lf 8560054953404329705510) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 783712102706954268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 13825065032) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 129755190755388) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 1008913530592428078) (lf 9002956961756329164850) (lf 1826977)) (node (lf 95509714830349899516968988) (lf 8264925065921484406828) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911047) (lf 9298276029010826690656) (lf 16040911047) (lf 16040911047)) (node (lf 8657969249) (lf 1099008059235991647) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764917767) (lf 3244349) (lf 8117513223126915891208) (lf 4764917767)) (node (lf 4094009387) (lf 16107724912) (lf 4094009387) (lf 4094009387)) (node (lf 16040714443) (lf 119858445107246) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 122607894986772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3195235) (lf 93462515236884) (lf 11745222795)) (node (lf 133602945163411) (lf 105562780467216) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 8265105215404137693238) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 1098983323848310826) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515657) (lf 819744752848519196) (lf 990883183661121574) (lf 1515657)) (node (lf 136902151184567) (lf 7084387479601361141788) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843361) (lf 1080987063388209224) (lf 1843361) (lf 1843361)) (node (lf 68727329235005) (lf 1044942872669577284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10625756967207516209168) (lf 1135006070465912884) (lf 8707746009480191049784) (lf 10625756967207516209168)) (node (lf 11806492703664705568800) (lf 819749695819005996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465828) (lf 74771019038728) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227907) (lf 828737101985120264) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9731907717) (lf 3342661) (lf 1062926485121302540) (lf 9731907717)) (node (lf 1433647) (lf 1008926174237950042) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 837768492375031860) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 127556167467028) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 3506545) (lf 1098979471933243412) (lf 9731956877)) (node (lf 64325255864341) (lf 123154966773776) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191345281055680184474) (lf 138550948364346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440393833) (lf 101161445589048) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8043618171440365453450) (lf 1116982328255512604) (lf 7748434245155675324458) (lf 8043618171440365453450)) (node (lf 94905178124557991190806554) (lf 85767544700956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 119861129461846) (lf 1990891) (lf 1990891)) (node (lf 1153060609204256988) (lf 1098987168514957382) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 827437) (lf 1116992774085738550) (lf 1044943972181000252) (lf 827437)) (node (lf 15302435010) (lf 8855301941074556616748) (lf 15302435010) (lf 15302435010)) (node (lf 16040943787) (lf 990866691188293640) (lf 16040943787) (lf 16040943787)) (node (lf 3227925) (lf 8707610875103090622472) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 8117396129536604045320) (lf 1204359)) (node (lf 860199) (lf 105564055699520) (lf 8560235113882099269700) (lf 860199)) (node (lf 1035941177349128326) (lf 1135001672419541036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135039063399416036) (lf 76972189777932) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957921293) (lf 3277139) (lf 990868890009960460) (lf 24740957921293)) (node (lf 16174669969) (lf 8264843985735028801552) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 119858847760436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 945847187588923430) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 3539325) (lf 990907372917112852) (lf 14161436819)) (node (lf 101717107957927) (lf 6862963500321660567580) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 8265069192104676802624) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114361) (lf 108858027065404) (lf 16712114361) (lf 16712114361))) (node (node (lf 270359) (lf 981879287706239020) (lf 9002839868166017318962) (lf 270359)) (node (lf 35738221977645) (lf 9150566931048665137180) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443613413) (lf 1135026961187029076) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 1062970465587028060) (lf 2023615) (lf 2023615)))) (node (node (node (lf 172037) (lf 3277107) (lf 8560172030501967134728) (lf 172037)) (node (lf 10994736881380184383498) (lf 138549404860488) (lf 8560280157574954451026) (lf 10994736881380184383498)) (node (lf 129207314800843) (lf 9150404811357684154414) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1062926485121916940) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907479523466) (lf 3244381) (lf 9003056020057410568204) (lf 774704907479523466)) (node (lf 63225878470707) (lf 810727102596153360) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134423) (lf 864791189650931766) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028069) (lf 882798991828877354) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 864770297789153296) (lf 8117369124431514189862) (lf 1761431)) (node (lf 66524279136309) (lf 7084360458003596869660) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 15033172040) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 891820491177246788) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 837768497676632116) (lf 891813885987225656) (lf 1826971)) (node (lf 516151) (lf 810742495758942252) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 630578720997998600) (lf 15503777959) (lf 15503777959)) (node (lf 17249050865) (lf 6789032397843495747592) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8560280116893024223240) (lf 11208302727)) (node (lf 59927477723179) (lf 16913031292) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714383) (lf 138550143057966) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107241) (lf 107764957872148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3342691) (lf 882803388063301652) (lf 13892968591)) (node (lf 8929061900174174208146) (lf 8043645186436697161744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825607806998102042) (lf 105565599039546) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986667575) (lf 122607492366386) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 89620667236380) (lf 7748515307749944885286) (lf 6107144219)) (node (lf 16711622837) (lf 8264979100320919928860) (lf 16711622837) (lf 16711622837)) (node (lf 942183) (lf 13825114190) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 1098986074036666436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15100813469) (lf 864791194952532022) (lf 8117513249515194957880) (lf 15100813469)) (node (lf 565315) (lf 7084387488397454164012) (lf 565315) (lf 565315)) (node (lf 136355549880550) (lf 882810539452432392) (lf 136355549880550) (lf 136355549880550)) (node (lf 3211529) (lf 909801896485748744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3342663) (lf 747674507984289804) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 1080987068958376032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 105565196386356) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 129749620613140) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940489) (lf 3309941) (lf 115454224334868) (lf 9731940489)) (node (lf 7852171285) (lf 9298086833846011674640) (lf 7852171285) (lf 7852171285)) (node (lf 1810525) (lf 9298239979323086733370) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 1004410481391730744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477269) (lf 819749701120606252) (lf 8560118005998136262698) (lf 33537319477269)) (node (lf 138001260044443) (lf 113260167282716) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 136354072559706) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 1044946171204460618) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 102265520717882) (lf 1098989367538040892) (lf 1368103)) (node (lf 125357547602052) (lf 927836086473392172) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 1062954524547579912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391773) (lf 7231889363602151653384) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 801715504489578504) (lf 155653)) (node (lf 56628540203047) (lf 963877535123947578) (lf 1062970465587003452) (lf 56628540203047)) (node (lf 47834057990151) (lf 113261241024556) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144620) (lf 1098953083654496264) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3195211) (lf 7231889365801174908940) (lf 10403029131)) (node (lf 16040452267) (lf 1117024659922944112) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 8855301945472603127860) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332435) (lf 860285396503117862) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187977) (lf 3424633) (lf 891820483057057812) (lf 1187977)) (node (lf 16376045746) (lf 9298122862643030704144) (lf 16376045746) (lf 16376045746)) (node (lf 51133398294557) (lf 1080969471201968192) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554793) (lf 990893079467360312) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 864785697394393132) (lf 7305793452179133595690) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 131951865233436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 136355548954736) (lf 7047258181) (lf 7047258181)) (node (lf 115457138689183988937637950) (lf 990907373118521426) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3309867) (lf 891787497708158984) (lf 1597579)) (node (lf 860217) (lf 1116998271643877440) (lf 9003056050843736145988) (lf 860217)) (node (lf 57729259986953) (lf 9298167914032467279916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399366828) (lf 909832137485139980) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887652997286160605188) (lf 3359063) (lf 8560172032700990390284) (lf 9887652997286160605188)) (node (lf 105564794618000) (lf 6715389541134645952528) (lf 105564794618000) (lf 105564794618000)) (node (lf 64327135043605) (lf 981883680853753908) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 1044926379995160614) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645553156114) (lf 3473791) (lf 1062977062656868372) (lf 10182981059645553156114)) (node (lf 100617327796375) (lf 8043555121041219354652) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160135155868) (lf 1135012667535818816) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445854497302812360888) (lf 120959097602108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 188431) (lf 1135001675037114412) (lf 7748515314347014651954) (lf 188431)) (node (lf 68723839311901) (lf 9298275991627431346204) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 1135043453861691476) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 1062977068226936936) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 8117459179931387346952) (lf 13221601413)) (node (lf 129204361715851) (lf 14362632278) (lf 9003056064037875679324) (lf 129204361715851)) (node (lf 1053962173196812426) (lf 864786791604420654) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 122606686879764) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3408225) (lf 909818389160312852) (lf 5301739535)) (node (lf 11289920815357093109778) (lf 9297969740255699828752) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16711950551) (lf 1008906378532159542) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040563618513076) (lf 990885382885965866) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 1116982327450206224) (lf 7231952430489609371686) (lf 14429905047)) (node (lf 66524816023605) (lf 8264952078723155656732) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348640) (lf 119852807913544) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9298289549712696230074) (lf 945863686705791044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627507527822) (lf 13087703092) (lf 1062950674377441336) (lf 8191210140627507527822)) (node (lf 1564847) (lf 8264952087519248678956) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 860278797419986952) (lf 66528037642313) (lf 66528037642313)) (node (lf 17248952545) (lf 8117197971152999383048) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 747674506507747340) (lf 13355901063)) (node (lf 59927477723149) (lf 1080977173353726030) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079569) (lf 819754093060210740) (lf 16175079569) (lf 16175079569)) (node (lf 1974511) (lf 111057050353684) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 882806686598234132) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 79170474934288) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 12482838586) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 990896933328093234) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 89620667334684) (lf 8560235097389424853030) (lf 12550643867)) (node (lf 33539064487963) (lf 105563585773596) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 138552290541646) (lf 1990885) (lf 1990885)) (node (lf 141304224653533) (lf 945864779774967878) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100813457) (lf 927848737836482614) (lf 8707908139066776682552) (lf 15100813457)) (node (lf 1630403) (lf 9150422824656682041388) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 1004411577682149384) (lf 7449960523) (lf 7449960523)) (node (lf 3326221) (lf 1098953083653881864) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227941) (lf 8560090965708674318344) (lf 9518817189505810874372)) (node (lf 819750800901554310) (lf 1080966176089964602) (lf 7453376426261984362564) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 123156845821996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 122604941901836) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3342667) (lf 8707628891700623392780) (lf 13624270987)) (node (lf 96218744414351) (lf 6862891436130552741904) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 981883680853655604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 105014501015590) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3539321) (lf 1062957271447273492) (lf 3422724115)) (node (lf 31339772796951) (lf 9298167898639304491024) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 12885590080) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 1062954527768805432) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87971467575436) (lf 11544059948) (lf 8707755008982864412714) (lf 87971467575436)) (node (lf 68723839311931) (lf 963856087936303132) (lf 68723839311931) (lf 68723839311931)) (node (lf 893029) (lf 981897974504915022) (lf 893029) (lf 893029)) (node (lf 2105567) (lf 1044957723190165586) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3359023) (lf 1044909887320457224) (lf 1089541)) (node (lf 1400875) (lf 10939433032) (lf 9003002008747719229510) (lf 1400875)) (node (lf 1663051) (lf 810743595270570030) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 990896930777956364) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 3359067) (lf 7748542315054057996300) (lf 86321394720901)) (node (lf 131954281660560) (lf 9150359758868735950864) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 8265123228703135580212) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582258228) (lf 1098969576328912934) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237015) (lf 734172510832263184) (lf 7231889380094826070054) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7084333436405832597532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295900) (lf 9298167925027583557696) (lf 138553499295900) (lf 138553499295900)) (node (lf 8255332411) (lf 127556167467068) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319063) (lf 11678277678) (lf 9002902918560800620594) (lf 1319063)) (node (lf 68723570745373) (lf 783720897994670124) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 9150666044325327929434) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 1099005860212703327) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 8560199052099731406856) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 15033720928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339945998) (lf 1008901980485648430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186217) (lf 97862910623764) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3514795) (lf 1062940778772611092) (lf 9731956871)) (node (lf 102816485367955) (lf 7084387473004291375120) (lf 102816485367955) (lf 102816485367955)) (node (lf 16644833494) (lf 136351656640566) (lf 16644833494) (lf 16644833494)) (node (lf 1135043461982748852) (lf 1062954526829281322) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416458889) (lf 878297595318222876) (lf 9002839861568947552294) (lf 12416458889)) (node (lf 12416639157) (lf 100066027552796) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 138546787287112) (lf 1843421) (lf 1843421)) (node (lf 70926889492573) (lf 990899676537126980) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346513) (lf 1008913530995081268) (lf 7748515317645549535288) (lf 4362346513)) (node (lf 11806492703664705601592) (lf 7084369473998944649260) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751488355205487820872) (lf 860285394489851912) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162371) (lf 747672307484491784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899086345) (lf 3227973) (lf 882782497342128140) (lf 4899086345)) (node (lf 130303739125901) (lf 981902379597906006) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429406352) (lf 7084387492795500675124) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952557) (lf 120959097602068) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 990893079265738772) (lf 1224996691971784712)) (node (lf 4094107701) (lf 113259361976336) (lf 4094107701) (lf 4094107701)) (node (lf 138003407855771) (lf 123157785346106) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577650871) (lf 1098983324385181746) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 9003056034351061729318) (lf 12550627467)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 16107044948) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975708) (lf 1044943972181205062) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 990899676335603772) (lf 1466531)) (node (lf 11953940559313576148996) (lf 7600923344060025405484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 945830694914506760) (lf 15906726091) (lf 15906726091)) (node (lf 3490065) (lf 7231871349203642138632) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 7305739390291907379208) (lf 1335429)) (node (lf 8486322024707295297670) (lf 105564055601216) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 127007486173319) (lf 927836086876094508) (lf 127007486173319) (lf 127007486173319)) (node (lf 132507057823917) (lf 801717705861644300) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 8560117989505461846028) (lf 7453250302387237781643)) (node (lf 16174669997) (lf 702640712344371216) (lf 16174669997) (lf 16174669997)) (node (lf 64327672045651) (lf 113261777895476) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 891817740720455718) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 3391869) (lf 1098987168514752532) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 6420241642551826022428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 105181121531399715726983196) (lf 131954281152576) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141303956283577) (lf 107758515421244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 120956816408716) (lf 94568939421740) (lf 8707908131370195288106) (lf 120956816408716)) (node (lf 33539064438813) (lf 1116978477548601372) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 9298239990318203011150) (lf 15906709733) (lf 15906709733)) (node (lf 2056415) (lf 1044956072647655516) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 7453367386077380771848) (lf 1409392645)) (node (lf 10994520702001000833034) (lf 123156241842248) (lf 8560280153176907939914) (lf 10994520702001000833034)) (node (lf 12175328513094792527882) (lf 8264952088618760306734) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 1044912086343999500) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 8560280119092047478796) (lf 6346382602072256233604)) (node (lf 63225610018867) (lf 9297942718657935556624) (lf 63225610018867) (lf 63225610018867)) (node (lf 12618104422856248573974) (lf 8264979114614571089974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028083) (lf 105014769451050) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 819744752043212816) (lf 8707628905994274553894) (lf 1237139)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 688200) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 134153237332028) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 1080971124630487086) (lf 9003001997752602951730) (lf 1269911)) (node (lf 1564735) (lf 6715425585324827770924) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 9298276037806919712880) (lf 16040911015) (lf 16040911015)) (node (lf 8657969217) (lf 630578715964833800) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 8560235080896750436360) (lf 4765048839)) (node (lf 3020251149) (lf 16644333688) (lf 3020251149) (lf 3020251149)) (node (lf 13893197967) (lf 123156980039726) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723052) (lf 12818284564) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3228003) (lf 1044928579017981972) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 7600923328666862616592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398212635) (lf 9150593966940080570422) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896983) (lf 1098971775352168490) (lf 7986896983) (lf 7986896983))) (node (node (lf 101165808402568) (lf 878301993364799516) (lf 1044926379994873894) (lf 101165808402568)) (node (lf 16711622839) (lf 837755297430192156) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1117015860944044104) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 1044957722250641476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319069) (lf 1135014320561684532) (lf 9002893914660080746552) (lf 1319069)) (node (lf 12953526433) (lf 8264961094718503436332) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 105012487749640) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3285391) (lf 74770817384456) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79174032212100) (lf 3162439) (lf 6272640659568023879692) (lf 79174032212100)) (node (lf 25841409253391) (lf 1008926176385433690) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 8264979113515059462196) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974505) (lf 127550328922132) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 3539313) (lf 107756703416340) (lf 9731956877)) (node (lf 4094074901) (lf 131951059927056) (lf 4094074901) (lf 4094074901)) (node (lf 9224371956933029675162) (lf 1008908577555513402) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 122607895019576) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 8117369126630537445418) (lf 1286173)) (node (lf 102816351084699) (lf 981870486714122268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 123159664394326) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 945866978798223434) (lf 1056887) (lf 1056887))) (node (node (lf 434181) (lf 1135007172595253302) (lf 1098987168514752572) (lf 434181)) (node (lf 13222035588) (lf 9150449846254446313516) (lf 13222035588) (lf 13222035588)) (node (lf 16846250187) (lf 1004423672310235144) (lf 16846250187) (lf 16846250187)) (node (lf 3277077) (lf 9002758780282980319240) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 8560117987306438590472) (lf 1335431)) (node (lf 3825524745) (lf 963875884313002048) (lf 9002956971651933814852) (lf 3825524745)) (node (lf 1035945575395639430) (lf 8265105209906579554348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007368016167084) (lf 882810539720867852) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 80999653353768227677749252) (lf 3293523) (lf 1044912086343712780) (lf 80999653353768227677749252)) (node (lf 12953428113) (lf 8855139796094808195088) (lf 12953428113) (lf 12953428113)) (node (lf 64327135158293) (lf 123157382692916) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 990896932522786854) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 945853788618670227) (lf 3359103) (lf 1044950569250865172) (lf 945853788618670227)) (node (lf 101717107957911) (lf 7084324429206577840156) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 963875879145603136) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018089) (lf 111063492804668) (lf 17249018089) (lf 17249018089))) (node (node (lf 270351) (lf 1008900885470511148) (lf 990889780730888242) (lf 270351)) (node (lf 35738221977629) (lf 9150593952646429409308) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676933) (lf 1080987063388209236) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 1062972122370768988) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 8707745983091911983112) (lf 4630683653)) (node (lf 102816082665643) (lf 138551552344136) (lf 9003002015344788996178) (lf 102816082665643)) (node (lf 120410416439435) (lf 102266258800686) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 1098983321835044876) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907278172292) (lf 3277149) (lf 801731996492808212) (lf 774704907278172292)) (node (lf 63225610002451) (lf 98965710602256) (lf 63225610002451) (lf 63225610002451)) (node (lf 16577650887) (lf 8265006136212335362102) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028021) (lf 1004410480452206634) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 10939924496) (lf 8560090982201348735014) (lf 12282159251)) (node (lf 4362543159) (lf 810733699665920028) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 16107044936) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 891820484734795844) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 878304193998700596) (lf 909828284765143096) (lf 1237135)) (node (lf 516143) (lf 98967589650476) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1004379691844468744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050849) (lf 630578718649188360) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 9003001974662858768392) (lf 13355786375)) (node (lf 59926403964941) (lf 113262784577614) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 8265069182209072152622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 107758515421204) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 891810587452260372) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 8265006115321614434320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 864793388674187322) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 882810542271004722) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644171) (lf 107212853280796) (lf 8560172046994641551398) (lf 3959644171)) (node (lf 16711688377) (lf 8855274910680699322396) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 117661569302606) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 1098986069003329604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 100066497462326) (lf 8560235107285029503032) (lf 1319057)) (node (lf 581699) (lf 837764093523214380) (lf 581699) (lf 581699)) (node (lf 136355549880548) (lf 882780300131205128) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178765) (lf 945830694041583624) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2885804043) (lf 3424585) (lf 7453232280287582666764) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 1117015863829921888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 864790090139303988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 129757338238996) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 3342709) (lf 120952453562388) (lf 9731940489)) (node (lf 134702591025331) (lf 963849490866536464) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555817045) (lf 9298276008120105762874) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259515448) (lf 891813887665029176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537050976269) (lf 878301994438541356) (lf 8707691958588081111082) (lf 33537050976269)) (node (lf 855786745484361882) (lf 10469670940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 138553095848026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 1044957722653294666) (lf 1007727) (lf 1007727))) (node (node (lf 3691372583) (lf 107214866546746) (lf 990907372917112892) (lf 3691372583)) (node (lf 1630279) (lf 94563637723180) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1062924286098661384) (lf 1941613) (lf 1941613)) (node (lf 3473693) (lf 7305676339897124077576) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 7231925392399170682888) (lf 90119)) (node (lf 127005875364007) (lf 981886984287633466) (lf 1098999263142838332) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 11543412780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314407980) (lf 1099000913752653832) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 3244363) (lf 7305676342096147333132) (lf 11476770955)) (node (lf 11745419407) (lf 1117024662070427760) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 9298023803242437673012) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 801731999512805414) (lf 8255332403) (lf 8255332403))) (node (node (lf 1319057) (lf 3449251) (lf 945863679390810132) (lf 1319057)) (node (lf 16376070325) (lf 8265123208911926280208) (lf 16376070325) (lf 16376070325)) (node (lf 68725718605853) (lf 1116998268757803072) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130805) (lf 1004423675531460664) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736280076) (lf 94568939323436) (lf 8560172049193664806954) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 136349911810076) (lf 35738222026805) (lf 35738222026805)) (node (lf 860261) (lf 138554572243056) (lf 860261) (lf 860261)) (node (lf 2105595) (lf 1004423677276291154) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3326251) (lf 909801896486076424) (lf 1335443)) (node (lf 860169) (lf 1135012670153392192) (lf 7748542346939895201862) (lf 860169)) (node (lf 57729259970569) (lf 9298276000423524368428) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 909804096918732812) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3408215) (lf 8707745985290935238668) (lf 86321394720907)) (node (lf 131954281660588) (lf 7084324422609508073488) (lf 131954281660588) (lf 131954281660588)) (node (lf 12544308438262509879364) (lf 1008905279020630068) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 1062954526560845862) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 1099005860212703252) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 8264916049926136627228) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 8265123235300205346880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 120952655151164) (lf 2056315) (lf 2056315))) (node (node (lf 778255) (lf 1135014320024813612) (lf 8560172053591711318066) (lf 778255)) (node (lf 33538661785629) (lf 6641611587432091074604) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 9150666042126304673878) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 1062977062656868447) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 107761535877253) (lf 3522871) (lf 8707754990291166740488) (lf 107761535877253)) (node (lf 6862972516324592599178) (lf 14362894422) (lf 9003074085033454960744) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 8265006131814288850990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 105014769303572) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3440993) (lf 945847186716147732) (lf 3154239495)) (node (lf 102816619602099) (lf 7084369458605781860368) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843415) (lf 1116992771199664182) (lf 1843415) (lf 1843415)) (node (lf 1135043461982863540) (lf 1044940128319766570) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12416376969) (lf 1134996725959720976) (lf 8117396146029278461990) (lf 12416376969)) (node (lf 8120639541) (lf 9297969746852769595420) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450695200) (lf 123151745450056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 945863680263340100) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 963877534721294388) (lf 1098979471933276216) (lf 2214830097)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 747672311309844488) (lf 8121098345) (lf 8121098345)) (node (lf 17248952513) (lf 8559919828922833928200) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 765688905285664780) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 119857706909780) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16107962574) (lf 100067638165556) (lf 16107962574) (lf 16107962574)) (node (lf 16175177961) (lf 122609103093780) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 891813885987192852) (lf 10035172900632860393480)) (node (lf 3557187605) (lf 963849490866438160) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139035) (lf 1008908577555415098) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880247) (lf 1044940128856637490) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 107212853379100) (lf 9002956955159259398182) (lf 14698127515)) (node (lf 33539064422427) (lf 864776895999770652) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 14362001492) (lf 1876163) (lf 1876163)) (node (lf 139104664527069) (lf 990900776048754758) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075617) (lf 981884785264377910) (lf 9003056044246666379320) (lf 15101075617)) (node (lf 1663171) (lf 9297996777246626889772) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 909832137216704520) (lf 7181262891) (lf 7181262891)) (node (lf 3375377) (lf 6272640657369000624136) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 9002812823478508863496) (lf 1106053)) (node (lf 1035927981531652258) (lf 1116994973108994106) (lf 7748524331441874059332) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 131952938975276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873069) (lf 860278797688422412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3359055) (lf 828739301277106188) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 7084252365015470014480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1008905279020531764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 882810541465698342) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3187075) (lf 1098986069003108372) (lf 5570207763)) (node (lf 30239992635415) (lf 9150666003643397701648) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 117660629778496) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712130745) (lf 1062950674377728056) (lf 16712130745) (lf 16712130745))) (node (node (lf 990879889489084556) (lf 11543273516) (lf 8560235099588448108586) (lf 990879889489084556)) (node (lf 33539064504365) (lf 981870486714220572) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 1008919572671791182) (lf 7852564549) (lf 7852564549)) (node (lf 2105535) (lf 1062964973599031378) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3440943) (lf 1062924286098374664) (lf 872488965)) (node (lf 32438747504683) (lf 13086916680) (lf 8707908146763358076998) (lf 32438747504683)) (node (lf 58829979639883) (lf 98967723868206) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 990868890211549196) (lf 7449960495) (lf 7449960495))) (node (node (lf 95117487743109) (lf 3391835) (lf 8560199054298754662412) (lf 95117487743109)) (node (lf 131954281644176) (lf 9297933711458680799248) (lf 131954281644176) (lf 131954281644176)) (node (lf 65426781003847) (lf 9298167918430513791028) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434528969722038816768052) (lf 1099000915765919782) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691175955) (lf 878287698908119056) (lf 7453250308979743342630) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 95667980976156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 9150666030031676768320) (lf 1826911) (lf 1826911)) (node (lf 8255266875) (lf 127550328922172) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319055) (lf 13087653934) (lf 7748542335944778924082) (lf 1319055)) (node (lf 95509714830349899919687724) (lf 95669054717996) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638257863) (lf 9298276025712291807322) (lf 15638257863) (lf 15638257863)) (node (lf 8658034785) (lf 1099005867393450088) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 8707773004689676255240) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 15033983072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 11677630510) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 122607492284436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3539297) (lf 1098969576328445972) (lf 11745239183)) (node (lf 133603213615283) (lf 102264245534736) (lf 133603213615283) (lf 133603213615283)) (node (lf 1794139) (lf 1008906378532257846) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 1062942977796333610) (lf 2023543) (lf 2023543))) (node (node (lf 1319049) (lf 810737553593761820) (lf 882796790993616934) (lf 1319049)) (node (lf 136901614297269) (lf 819740899725983772) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821469) (lf 1008923970718318664) (lf 17248821469) (lf 17248821469)) (node (lf 68727329366109) (lf 1004423676336767044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830161) (lf 1080962877555081268) (lf 8117450199120411656248) (lf 6509830161)) (node (lf 96718788228421268288241696) (lf 819749695013699628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 860288693024784392) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 765686706262409224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 3260741) (lf 945832893064839180) (lf 9740205138888510980100)) (node (lf 15906218125) (lf 1008923977362178134) (lf 15906218125) (lf 15906218125)) (node (lf 131956429406352) (lf 837768491569725492) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974509) (lf 120952655151124) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 1044936275599491092) (lf 1224996691971768328)) (node (lf 3825639445) (lf 9664364560) (lf 3825639445) (lf 3825639445)) (node (lf 138003407790235) (lf 131953878499386) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 1099000916571226162) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 1080953531236483100) (lf 7231925411090868355114) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 9298023790048298139676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 16643981396) (lf 1892547) (lf 1892547)) (node (lf 1153060609606910172) (lf 1044957722384859206) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 434221) (lf 1080963977066709046) (lf 1044942872669356092) (lf 434221)) (node (lf 97926681115941660810297348) (lf 864785692092792876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 1004418174752014344) (lf 15906726059) (lf 15906726059)) (node (lf 3522833) (lf 8117315064743311228936) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 7453313342881852227592) (lf 1597573)) (node (lf 466983) (lf 12886237248) (lf 8560199085085080240196) (lf 466983)) (node (lf 1035945575865442498) (lf 8265069181109560524844) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091565) (lf 860288693293219852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3162451) (lf 8707691942095406694412) (lf 1155085)) (node (lf 12953444497) (lf 7895909104260166680592) (lf 12953444497) (lf 12953444497)) (node (lf 51132995624981) (lf 12080283700) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 909832139229970470) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 3416479) (lf 945866977925742612) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 6641602571436743295004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 136352327729216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114409) (lf 122608700391484) (lf 16712114409) (lf 16712114409))) (node (node (lf 120957017759884) (lf 107213927120940) (lf 9003056036550084984874) (lf 120957017759884)) (node (lf 68723570860077) (lf 1134992876326518812) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 1008923970718318676) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 1044956066809110620) (lf 2056383) (lf 2056383)))) (node (node (node (lf 106501) (lf 3162419) (lf 7748515291257270468616) (lf 106501)) (node (lf 10994736881380318609451) (lf 123158389325896) (lf 9003002010946742485066) (lf 10994736881380318609451)) (node (lf 12175328519691862294538) (lf 9297969756748374245422) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1044957718492545036) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 3539291) (lf 8707854071681992327180) (lf 702640716170477700)) (node (lf 63225878454323) (lf 6715425569931664982032) (lf 63225878454323) (lf 63225878454323)) (node (lf 14430134471) (lf 864791188845625398) (lf 14430134471) (lf 14430134471)) (node (lf 136905641320629) (lf 93464864194602) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237127) (lf 837759150552727568) (lf 801731997163995174) (lf 1237127)) (node (lf 35737953558581) (lf 6715425576528734748700) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 14362001480) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 134148203995196) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 819754099167117364) (lf 9003056040948131495986) (lf 1269903)) (node (lf 532543) (lf 6862999537914772619308) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 14965792788) (lf 16577781959) (lf 16577781959)) (node (lf 8657838145) (lf 6124949611188743929864) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3309885) (lf 8707809033486695284744) (lf 9597689991)) (node (lf 7315234859) (lf 16644595832) (lf 7315234859) (lf 7315234859)) (node (lf 16040714439) (lf 131953073193006) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723048) (lf 6375833620) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3260771) (lf 1062942977795899412) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 864770298930003984) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 9298276005921082507318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986896951) (lf 860288695843356722) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 837759151358033948) (lf 1062940778772791334) (lf 1269787)) (node (lf 12953526453) (lf 102265050841116) (lf 12953526453) (lf 12953526453)) (node (lf 876645) (lf 1135030259721961544) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 1062957277017636932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 837769597188259894) (lf 8560181064089500958776) (lf 10805813393)) (node (lf 17248559289) (lf 9150404810258172526636) (lf 17248559289) (lf 17248559289)) (node (lf 131957033582820) (lf 74773166522376) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293443) (lf 882780298318872584) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3211591) (lf 6567788564747913576460) (lf 1138699)) (node (lf 61026049810471) (lf 1135026965952036954) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757764691) (lf 9297996781644673400884) (lf 63227757764691) (lf 63227757764691)) (node (lf 2105585) (lf 127558314950676) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 3178869) (lf 108856349261844) (lf 1187983)) (node (lf 7852236853) (lf 136349106503696) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029609626) (lf 1135009369000935482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 882810542673657912) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 810742501865848876) (lf 828755793951522858) (lf 15944730714125)) (node (lf 138001260109995) (lf 1008892084880998428) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 136353804124246) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 827445) (lf 1135014320695902262) (lf 945866977925742652) (lf 827445)) (node (lf 125357547602052) (lf 9298023798844391161900) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 1044940126038065160) (lf 16846250155) (lf 16846250155)) (node (lf 3293461) (lf 6789167505832317108232) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 8707691939896383438856) (lf 1597575)) (node (lf 7046897703) (lf 1008911880586788928) (lf 8560280149878373056580) (lf 7046897703)) (node (lf 8486466157489704943750) (lf 8265123224305089069100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080994218402152620) (lf 882782499154460684) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652990688889487364) (lf 3342675) (lf 1062926485121630220) (lf 9887652990688889487364)) (node (lf 16174817453) (lf 9150287701274697891856) (lf 16174817453) (lf 16174817453)) (node (lf 64327672045637) (lf 131953475846196) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 990883183862710310) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 3383707) (lf 1098993765584617492) (lf 46732801187861)) (node (lf 135802102669491) (lf 774704902646890524) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 1008911876090396736) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956185273) (lf 111057050353724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778273) (lf 1008913530458210348) (lf 1044932977064640562) (lf 778273)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 1117015860944044116) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 1098999263142838335) (lf 1958079) (lf 1958079)))) (node (node (node (lf 565253) (lf 3359031) (lf 9002893888271801679880) (lf 565253)) (node (lf 129204361732267) (lf 13826023502) (lf 8707908153360427843666) (lf 129204361732267)) (node (lf 1053962173398212802) (lf 837765193840148526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 1098955282677751820) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523460) (lf 3342685) (lf 828753594659684372) (lf 774704907479523460)) (node (lf 63225878437907) (lf 810727103401459728) (lf 63225878437907) (lf 63225878437907)) (node (lf 14430036119) (lf 9150449851752004452406) (lf 14430036119) (lf 14430036119)) (node (lf 136905641205941) (lf 909832139498405930) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 13087408144) (lf 8707664934791293583398) (lf 14429642899)) (node (lf 66524816023607) (lf 98966515908636) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 16643981384) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 909834889686761540) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 864790095440904244) (lf 945857082320977976) (lf 1564823)) (node (lf 1581247) (lf 7600869300864496861228) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 105012487421960) (lf 1908841) (lf 1908841)) (node (lf 17249050817) (lf 7231754255613330292744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 8707908112678497615880) (lf 11208351879)) (node (lf 4094009357) (lf 963883583041880142) (lf 4094009357) (lf 4094009357)) (node (lf 16175079631) (lf 1135002771931168814) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 122608700391444) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 3178861) (lf 1044932977064558612) (lf 1187857)) (node (lf 1482805) (lf 9150449830861283524624) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 8265006138411358617658) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 882803389875388466) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 10940022812) (lf 9002893904764476096550) (lf 6107389979)) (node (lf 1116998273120780468) (lf 9150422815860589019164) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13060808272824844976194) (lf 119860592590926) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139105067180253) (lf 1099000917779185732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1581217) (lf 107214598111286) (lf 9002956965054864048184) (lf 1581217)) (node (lf 614467) (lf 102266124582956) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 990866690986377224) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885902347) (lf 3490121) (lf 8560036924712169029644) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 1117015865977405536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 7896071253637961613364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 134153237331988) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 3252619) (lf 127550328635412) (lf 10805715085)) (node (lf 12349513906) (lf 1116971880478834704) (lf 12349513906) (lf 12349513906)) (node (lf 68725987057755) (lf 12885491776) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 1004411580903374904) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 990885382684377130) (lf 51129237020685)) (node (lf 1126004372998078634) (lf 117658213859356) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 131956428636256) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 1062960569982378058) (lf 974959) (lf 974959))) (node (node (lf 3691307015) (lf 12483584058) (lf 1044950569250865212) (lf 3691307015)) (node (lf 47834058006599) (lf 1008900880974020652) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792478765) (lf 1062972116733624328) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490077) (lf 8117333079141820743688) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p35384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ae46688aa9083241c420539582ca0632867c87111f5430e86190cea7270a0c045824aa7231fdc47d538f8b7216c4392538d8c1a184c2be538b82de4a329c4c0670b76107a9c3c1ed0e721ccc16e538581ae034c01543ef87b60fba9c1c56f003e4baa9c0c3c30dc604e4197515b8a621edc2a350c787164df2246c3e90919430e86190c7094a456a861c49d0932430a9bfc3a126fb142c9ba537b82b2061290cc49d24314de6252849d24354dde0b780cb038922b63d7853526e611d445688af123e245c46188a70a8e066c259480190ce20029bac1d119c14dce0af873108ea135a9b8c1dd02a94dbe39c837e8a9714c42a543f980860fe29b6c53d0a7213329b5c5b10bb14da631b86350af94d9e1e1813906554d960e5850b0a621ebc2a386f926c7231c482c90712094d8629881cb0a16151a9afc0b103294d768168fc702fa3f829acd35926ba06040c18fb4a6bb3f7c0be8fc4a6b716c42ea53599faa3ef40bf902aa6af0a2433182a6a6ab448c910849b24794d4e3c487910ed14c661ed803d024e4c641f7448d8d3612325f2cbe516da2d7c1c48b28a2cf058c055818ca2bf1eec30b876aa19f433c8b3849b22bd4d467408f9309363d7a900d1032402126c8f8448d82361232670c5310f6e151c96c83d097cb33845fa838b17c90e061e08380a69f06ac0da8154a69b178c03c855f0472236c413c859104d4d2e7f58fcd02fa3eda0e0c1b3038205529a4d33d268f07540da8190a68b4cfc9a1424385ba00ac121816d07054d0e02d8212a68314ec29e8488a67f16e42da87a0a67b07540aa4ce1872a0e8467051fd893647f299dc739070133c668b8b87071633c2967c7bb259d0f663df83d8a6730fa4246533782720cc299ac1e90b62083a93dc3bf03be0f62416d27b10594cce061827e87070f041c1533187821ce41c1532f82ca064a996c5f901260932995c52108e14ca6321863f0af94c9e03c823aa64b2b8c5b8809b17f11f7640f87dca4df0f7c2f3926f26414c8e01c931ea643020411d531f8b160fc2438c8c110e14c76087803b05f6127494a9291a522049a3fbc8c10fed4c6e33986630f414c6643987f990b21fe282ed05320ba126481c5317a62e128c24b9058a62f414c24e905c8e8b15ac2b68744a62b158c2b28744a4bb16ec92e5313823e0612988c5950b6202fa104c7970f26082414741e7877e1f240f383d8a61f18ac1de80c304f923ae48a891711d54c3631586010ca94c2e3d583cea61314c43d98548a60f162401892c6a60b16243a88608a60716342f18079256e08e440f880aa60302fc3dc87a08e3f0f9429f853d083d1c36386871f0f414bfe147808d01b6110a97ec081047120de4878836a5f7088c10c914490d715f435a861a8fb7046c248431787760c5a037c03307da01bc3ed886aa5ab0edc96a52f980660fb2108c1e900ce0a2410852f78112110297ac16702c6110209fc53d027e00ac0b081c4a5e7216c978c91f10594bbe46292ed922e1fea05fc7350e6615f205dc0bb002202fa975c1e904214ba60448442a4bb07a492e52e7877e0f62972c5970e321752971c1a301d54b8639b851f0edd4b7e3158656a5bb18ac0fe827ea5b7022422252d990c6232e46688caa5af0eec19e92d583a20f4a969c73102be0dba968c3c10e824b3e31a87a0a59b14ec1e087430f414b2e34d811b05b1065e345857d0dbe1b220cac1950356065a488c2eb094a043409447db92221f6a964c0fd00e94b1e17b826103f14b1602080fd016d4b0e39c87a0a583238440652bf8e9e182295ec7cf10d14aee2b3856108354ae63a784a30d614ade01b826303f14ad62f08604a563010495852b385ee094c0fc52b181fa02e2957c3ed0c124ab643688e191fe2382955c64905514aa617b92a78ea21ac2952c6ed028a0cba951c10500e94a862e486049107220c487886887eb009400883f4a53f00640088074a53b220c487880aa537163c01e84a507e10fee2bc856507f54a6634c874305b54a5e24e810f02514a562c882fb03f14a4e0949291901e1fd647387f4a51f1c1438887a0a51b1cdc27a52898ba61c2c38e87a08c170f9c94446078c16155c303528b8bc21822944c5f90126110a943c57d0c8e1a343d05285810e0a0412547738a7e191422e47718ee21e1c3b952838b62175a940c139069a055293fc281055149f63c28657123a49ee48f88e890eb243c44147cf8f9e21d293cc3e307e9207e487881ea4ef16741fd5275800649ce2f18238913704ec0e247d58faa226a938c5a5081521de2a6852490771f5441d47d18fa221da937c4350fb31f64412526d8c1249ae441890f11bd49a63d38656a4cf16641fbc3e307ed222e33a85d68fb31f6444548399072208647f88208fd72324312c8f10fd504fe09f81430055188631285630c4149960a0813d0055498e09b81350055498639b816709e9497e06180eca4bb019c109525b9092247c48943d1876e0f42366c09b01c91b1e36685650d8d32fe1a18347067232fa92cc1ad036a064a92bc16302ce111292ac2f723c5494e24f849323bd493e0f4856d05a208528cdd19b05c3493c17882e12341466e176919aa4a311d452351fb87d20f9c8fd9201240e1344525524fa49e466e17b82e32335493e8cc82e9238d493602f80630389492e018803b006e3ed2924c1d1079d) (ReplayFast.packedGroup 6 0x500639b851b0edd4ffe2a6876ea7fb030c315930aa79b0e949e6487d90fa10a2318c3990c614fee06180eaa7f31e6414753f7919223bc31288c325e2030c31592df124a08840764ce1874a33829fac1590e560dc29f9c5ef04914fc62cf83f6913714f444d53ef8f560f443ac88f910b94fb645484b4a7674ecc32a53eb808a49e29f4c81310e54f9e3f5854aa7cb4bc43f353e3837a05529f0c23f0bf54f7e9328330a59f03242274ce18392143467040af8e8613e2054c0af015200aa318c72b02b20ee428687a9039614c446188c510924bb447c837106de06140c387590eae4b3c03c85e30cfe043430288df103e20dc403823905861b6431888d2a7bb04e419753db81864f661e893c101d52006400891a8ffb061c3fe80eaa7af16c49eac05b25d54f4e2d892eaa7a316741f953cfa7820f429e6c7ab07a14f2e0b384f6a79301b407653c78b76107226cc72909b14f162c68263256e4b0430441a383464ebe12a8370a5531cac954862b045e23a49788849275e09f232cc1710e8613da329c6590eee194a9e1c1c90f6a0f423bec77d06e14f063f68862a77f07449dec7b707a24eee43188cb0a954ee63db83d0a76f04e41af53b58b2e1762977c18725de151a47ac86511e94ece9d5854aa7630ffc21453af83460dc2999d33300e94eb60fd833289af056c394847509ad4eae46588f2a75318cc13f53a78b624d0a9d2c0ed2606195a3fec6250ff94e8e3ea886ea7431ca426b537791f223129b9c7eb01d94d160099338a66f209c402533380ae01640e2531f801a200a988c5950ba94b8e9718186a61b06a446b530b81d61954981c7ef11e94bfe2ca935aa5fb031407652f98f5214342a352d782361a6c16d52cf8eae16243ac424383da090a435c59b10d54abe1ed92ae915b1b4445652bf87864cda95cc1e9268901be1ed806ea5670f9c97f52a98f4e4c3294ac58925714a162c892a8a4e3162495f46cd838e1b32937c53b26ed4926299937292531cd49674927810249ba492c3bd2665248e0f4931092430edc985491f87b64c7a48ec2632605245e1ed92f8922b179c97e491187ba49c2487c03b2529241e2c892b291ff1edc96b48f1807a2442466c041259123060f5928487a70edc1e9427d877a09f221cc3df087122d60e6925e880f0f74203440d87ba103218cc3bb063109fe1de827e84f70ef413d443587be10d218ac3bb06290c4e1dd831290cf0edc92443cf876e0f3a1e6c3b707990f2e1db83ca87db0f6c1f643f187b60fc2240c3e1090110261ee840888170f74205440f87ba103a23ec3e108f912161f0848488ff0f8423f44d98a661362226c537089921964338864908f219c423483590ce20d240ec86710391fbe43387ee835323340d447ff919a1ffa44ac8cd112921fe46688b48fdb23343f64859919a21fa409c85910251f9642c87e483a723040e9400d918200323f1c8c10fc52276460889c91df23c4477489391e2224a418c8f1106120ae478882a903323c440c48a3920e228a454c907115121f6483887c91f3245c48a48af922e22ba450c9171141212e48b884a91a7247c46947d7923e1f5a452c91f1149223e48f888e9093247c424483f923e20fa473c8e711f122f647388bc90ab239c42a48bb91fe22ea443c8ff110d214e47f88528fbf23fc3ef4807921e201a3e6c90f0f99225e48788968f0b24943c248db92521e1246cc9210f09235e493878491ab248c3c248d3923a1e122afc8d70abd234646a855e9013234c2af480791a2157a402c8db0abd200e46c855e83a720240e941a9900e06a23fdc80503511f5e40181a8801b1f5c00647d38fa600323e6c7cd001915260e585310a92231448b87fb02b2061448a872b0eae230c48f884905d60dba963c589258d0dce1dc837286df0ee41b7437187720dc226dc53309b5135e29984d6896314d425844b38a6a12ca25ac5350969113e29b844e88670f7c219443787be10da218c3df0861120e1f084828a8f14c42a345438a62150a2a2c5310a894e4e0f59392a4ef0f8c93b538b8a764e2a8adc1d122b54dbe1e0936e87f30f8c1fc528d8a764a321ecc3bf07b14d0e0f49342a6770f0499d539f86ae49ea984c1cf26114c863db92d48413179c99040d781ae082297ac3e725e94bde1f392f68fb71a6c3ed52db87ce4b6a94dc3db25354ade2c692b6a73b017495d529983da4a62969c3b925a54ba61f392e8a73701141fb52618a3e4982147c3c5051d117629f845c848f07ac123424b83d6092a124c1eb049113c629d84f087e70f8c1f9444787ce111a220c3e7088110fe1f3843e865b0f0c196433187860cc2199c3c3066512261f48488870b0f041c2437f87820dfa1bec3c106f9084e0f48212841f07a4107421583d20852126c1eb04990b560f682d485b307b416c449187d21242245c3e9091508360f4820c883b0f9420e44c38a7a130a195c3c306550cbe1e1832e85bb07b416e42d783da0b5a16dc1ed05b5093e0f5824e883f0f9420f441b87ca106a20bc3e5082d10661f2841888870f9c221444587ce1112247c3e9091d13e629d84f889eb14ec27a44f38a7613ca27bc53b09ed495e1f39256a7130f949c4538186aa4e029a0c3e926814cb60f5932ca59707b496552a587864a92933c04524cd08462dd8210a73300f41f753978ada1b1240bc907102d)) (q (ReplayFast.packedGroup 6 0x534e2f38434a98f004c1fb54a78ad6110aa4ac4d117013a9e7538dc49d57112406f864908d5227644e88109d4f0f0c1e283f7001e0832751c3c3078a16ec03382149d3b0f0c1e293349d3315ac00c82149d2f17b496d4e418b1a07e4960928a9b8b37147204e95803202da747c25105493a361e283bf0cde09bc08182aa9d13165c4454e8390221f8c0514e0f8b4a101a6e2d4d31c1e3aac252849d1d1e3a64a63880b0f9e535c7518e830aca49e4a1a80131b8a3a5499c4e8589ba4b6a741d4d31c1e3aac25283f31d1d383ea6994db0076525416f8e831d3a1284747859f07f23a9c40887f7024205fc9cd8e0e9d07536c01d8e83292a0b7ca5394c71016204441b87f70242538c74482fd0e363a34742838b074a0b142ac86791d2e1b0aa71d4db292a0b7c01d94c710221fdc09081750d825292a6ec4b72947017420e4e899d12534ca4a94a329b9538604085e7086d528e1fc94a2a9bf01ec05154dd9d1e126c74c94cf05fd534ea6d94c7292a0b7c01d9290a9a30e2c1d28cf6a98f529c01d949505be07e4487857f0b263aac74783f91d4f371401d94c70b0e16347518ea704463a2438c86690bb553263348620a98f525416f94a703f152f694881f89d073a0c74654a58a9a14b2741d495297a0bfc74194a4a97b3a0c75194c71d56525417e94bca98f3a0c7518587292a0b7ca538e41007607e440788e710221fdc1e083bf0d3e532418294cf1d324a5c24e817d0d624a1470783991d4e09bc5ed54bd844a3a22a53d4bd1d193a0e1e283bf29a20944a538e8304ae531c75354a784a252b49f994a6a9a353442c98e8f0afe0fcaa68ce410076525416f81f91022203c42a94d11d565374a6994df1d2e0ecc7464e97a92a0b7c01d81f9101a238474681811d3a1d9c7538e970c11534e3fb94d2a9bb1d1ca6e94dfa9a23aac2cb949505be390401d81f910221fdca6d94e11d1e04849cd94dea9c3165c24d8e990e2e1a3c36154df9c1e537c72054dda92a0b7c720803b03f220443fb94db29ba04a2a6fc17d1d1953761e083bf19ba0e6474654c98cfe532474254d3a9a6536e087810d1d32533c74254d98076049aa68d49505be390401d81f910221fdca688e85021a534ca6bc4a51d1e53562cc83f2a9a700eca4a82df024d534672094cf263a3a62a67c3c10786533608d869b05b9532e2f6861aa9930f041e186790cfa0b7408d8e98a98f19a41534e978bc63a5c74154c591c2180aa61d4b3013d53060018005047620e416254bd84a2098412994bca97f0f141df949a91b720d446d54ad87820f14a5654bd9d4e3a0c9f9c3c1078a4fcaa5dc69105ad52e61c58c76a96f01e40514e9787820f142ef85e1049e024c74b54b58e8e1b2aa59c7df101952c634787670d9552be59d8b39071a2d1aa56c087048d3a5625684b71d2a52ae21285a5009e1032a54c4b7293316bc20e5495a92a5262a53cea704c6383aa4cd4990786319aa4ec59f07f15266a4e94990e4652960a98ea3044e3712a51c2231b89528619e8c7ca93f16641fc549d9d1208941118ea31b8a0f141df8105293719d41565499a92a0f0c1df8ca106be0d047445495a92a3a141718e8ca92f1c6c1af549587820f0c16b86911c820bec755549387860f14a48c05b0419523e3158654a91b0e7c490548b87721cac4695489907e216a9ecc1cd27b11a5634c8694a90f167c9cd54858da21be2a41c7cd0fe2049aa40c5ef0c354be627f87290f52072c97c83ab26ed51fe0b8874309e9512e3d4944aa8fb032c066802aa8f7058c0b0807300e200aaa3cd3c107a551de0ac94758e560dbaa39c6eb066551c63d484ff0a8d51be3db946d839e152aa35c6db02660c629fac3ad045e4fd246cc8411099212e42588d8a5df164c1f75265a4ca00ac164832e9843072c0ad850125dd2c965928c210a022caa592c4ff0a1a2c92a34c1450985519e36886fca8cb05840c64115823204540e2546388ba119aa30c35702a9517e1e081650389493e0b28382864b493c1925445826651129dcc1d1045e0e24398815f27720dc4a2ec84b10b9516e2f7824a90574bcc13e482983a24ee2133c22f0712099c414882b25e2218413e877707a151660b2933a95970cdc565541f82b6141498945dd91a6507a2edc5db0ac217729fbc7a7039e14249fb52e3838e1fb43ff92e2a8af1fac07547fb8ff603aaa2ac0410169514e2cd86c4a8a3072c97c47598e521d62a27c79125320cba449c8931191513615992d2a897151c9bbd3770ead211e42388daa8930fa41f384f2a88f05940c854458db60c5aa21c6a9023e448aa20c7a7038e180404d930aa7db4fb444845498a1a1522a1fc09f287b1f94439400d801a2092a1dc7970edd50e60229276a86f0324116940aa86b010c93c54338ac615cc36454318b2e1b22a17c8af118950b61a881e6a8570f440c387ff10c550a69f483eea84f04ec26154258c564b74a11c82d0ca950860b08163005522060b381928fdf1fbc44053038b9201b4329930301dd0c9619282d88ff718943fd541f91d21952a0ec5c900da4e92a0dc165266150662cf86c8a82f1e243c8876ea82b028c30488e58fca2392a09c24f04e14fde9fb9308a8231ef4a07c7390edd503637287a08d2b1a543d0540b8c6609f2997c1d9265d502692b845ca80f00e405154058bee093aa01c7410705) (q (ReplayFast.packedGroup 6 0x1d9c7758f018bc618226e6d5031b993ace15a82e32a2239fc24d84a50942085c7594ed390221fdc0904eb39da6164c01f83c1077e3acc78682610bc207e440688e11e0218245db8f8f871a2ee2769d4f71da63b047618f818b3652c2786cfb11e1a3e3c766868f0e36544ca854f018bc252d2759ceb329c6542c7c08f010ac615cc38d86c89d673b4c7608eb31d863afc3478e850e36544e2b186c8a96b18243a382691da63acc38d86c69cff164c01f8e47295a53dca8582511cf2177c2b1857303f2203447093050c1252d473f551185c60ad41e083c3078a30a2630c865121930a61b18c2903fa3182a83c3c503fa30a2a7dc7b10dfa243443283d2a99f07f415a54bf8f620f4a7c4c5631eb715cc3614b3787820f0c1df8c6118c60e2c59b4f4587820f0c1df8cb3969a32e41c58cb29e770e6466e4e8f9d1e00f43fa81269d1f21bc94d4dcf90e20fc26dfc2b1056a36fc2c985911e7536fe7a295071b7e00fca6783c5077e373ca5f8f8929f60bec7ad8e8ea9f70ad47d58f511e13085c7844e8f9d1e243aa7cc5e30c094a4600c80b89c7b15b42b285d89c2f004c01080b69bd70fc495686049b9f52fc7394dbf856a085c7a29507056a08646e78e0901f636fa6e7c03f299e373c7198e291c2e37ac7a88e3d05f63d6c4874f5187820f0c7a84deb878a0efc12882a70cd238e41308e189b9f0ad410c8dcf05f637aa6e7c0fb1b9d3d4634882fd05ad373e1e183bf1b9e380c6fb871905fa0d7a6f5c2b5043200fca678dcb03f203ec7ad8dea9b970944a5682b504320f141df80fb054e37dc6e5866904ae37ea7a2d50705620ad47a88e1d1cb653e47a2821929f53d6e24e810f25213cee79d8f5b05fa5442a7dc0fb1bb553e616f82fb1e753d16a7c8f571e8a3c4aa7cc3c5077e19a4a7c4f458076533c7a283c1078609840fc8811101e1fdc47392a71eb61a4416e8013004253ec0878120a54f127433e92a6aa23085c77b550f840a08cc403550d8542175aa85c3c1078a53aaa84c67508e1541e10d82b4aa0b09a4a5655038c92540607e8de0a9ff004c01094fd820602daa7dc175016d53e613782aaa9ef0f041e285ef29d553d61e283bf055953ce42087e8a4e3178c93854c1a58218127b5c5e30bc23b1ca718f789d4f0d8ca604e259c22538c7124ea391ca4a2a74ec68f267137163aa8e40856b371474e82b49d3315cc1274df18e2e174a468c56b0c4520261e083c3078a17ee1248e99048d0ad675382b50b0e164c7a842b59d4e371415a82bd0bf6524c7518f6b1ea237dc211804f007e0f0c1e283bf041a083ca7680190ad6168c77388090cde0a9a404c3c1078a093c763825103f23cb44058363103e1f3c104840b1ef2112422145fb9b8a23442fd8808922315ac30d4809844a089ca498dce8bf7371475385fb2926089c38d8e028bf7524c2fd880891a3371448885fb11a1200e21389168bf700fc1ed83c107860f14113820d041e524ca7685fb003215ac6e6824f0cfe372c6f8880b0f9e201c2f388029be30f041e2824f1b96241c6ea48d19d4e23446e249119b8a3a9c75189111b8a3a9c15a82bd07860f14113820f292653b470185610ada376c6e686c31b7e1d9c0868df109424c62a78c59b0d8615cc30d548fa91e20b44924cd1867a3342a77c5ed25d153a62cd87670d85539e47386aea97b137424454bb8ae61b1215ec2df057a0b8c1738e54857b52eca748ee6856b0ad415e82df297652f41748ee6a97b0b7ca5d83c3078a0ba4a5e42bd857a3d44468d4931013089c6ed42bd856a53bc15e8809044e2342404c2bd0cfe0f041e183c5044e08341079493101200642b585e3049e372a15ecea31ed63e94a498df708460af471994e7256d53bea7794ed1dcd53bea7494ed87820f0c1e294ef04190afe43883ec856b0f041e183c5056a0afca7494ed29df006c16e856d041d53b61e183c5041953a61e183c5297b083402d82271b9952ee1e083c3078a4a8616b82d50ada006c10a4f3b87820f0c7ad94bb1db924469508f3b084a2442950cea30842109ca7442bf87820f0c7a88fab1f4a3b9c01f94cf0d220b5c16e8f8905be04247398f2d09360984a5e42b59d460f041e183c5057e3d447b58fa507b6524c6fb8423057a38cc48b886910e6204c95b82b5041a083c00c856b0b46093c40385e31d8d0af67518f6b0846013c01f83c3078a4a847bc820f07820f142b585a3057a3b1ca75c087049d4a867518f6b0846013c01f94e31d8e095c7518f6b07860f1410792a110f6204c0fc82e31e594a862b585a325d211242054de18a9a11c215fc227057e2446a498dda857f0afc468d4931bf50afe15f803f1d46524c4018de10f9e108443483ec90130afc1ed85fb10121f44401cea307860f14106820f2926012400c856b1bc2379c22184210892244215fc03f07b617ec21685e1057e53ac15a880311a221c447092a107d917ee75183c3078a168c2d2821500b6378215fc79707821e7c1e183c504a20afc2b585fb042a006412354eb807e3a8c0fc881110e20fb421094e9a926378215ac3c107860adc15a8cb2857f0f041e2825104ae0924a498dca857b178c1ed83c1078602041f68869100e1f3415f82bd1965539e4088871122d539608182aca9c70f041e294db8bf2024c1274ea79b8a0f0c1e28ea70ac2083aa6bc5e3100d) (ReplayFast.packedGroup 6 0x44948938fe120e2330410c90cb25d609cc140891d21a9100e2b082271fc63f947da840304363f349758273050224747e74e0982a2052c0e24dbf8a46059c2964c418a4614b4357c16709f1170e0ea818c88033aac3024129880204a411385c28bff1d3c28845c39fc63f947da867d08064adc40788e7250a3f52201c2f71fa904a62b1857f0ac200b4008800f0252089c33e810f07c20bec2018fc90b86120424184ad099e10742228fc11f8616942f084d10abe3f1447387f50d624a5c3a381750a55170e17d889f0faa225c40988f7121e1ac435785c30bfe157a201c2fb0cfa100c44b88f71c11100e620867d021e120424184ad099e10742229047209e01ec6df84031a69384e2d28425009e102a708c07b0bc210d2704c6af0b9634d247dc2f9254e05f447d87f7252d376e2f1825d264d373e18d82129b9b1ce43b541298252089c7e541298252089c8314129805a089c6dc810f256e20443fb812902fa40c26dcc2f52061312618d82d8880315fc6248401248e42ec6dc8dcb85ea482a6dcc10f005a4adc40887f7025205f49054401821e158c2b0802d0022003c200905f21720bec6dc867d021e00b4008800f0902120c25684cf083a11149179239009e01ec6df44018cfa043c2b1857f0ac20f8462082fb1b96120424184ad099e107422290a9215e134485a8d350802153426686f10bc2539c2af4dcb85f636e26dfc2fb021e0f84a414db9913e1fe40934c49a24a449c838867d19824adc40788e70d621abc624874f0de212b4890854d0999330617b90fe989319f495b880b101e225c473847d0d62133c3a3874f224215342914c4184c64c72614c6c10ed52f2e37694689753158c2b0845108362cde00c8442965b00fc0fc498180f61784936843490a707e41d888531019208e01b80311f7d08d608882e3058a08d40fc43b580760d8c086823b1046207c41d880b058a15640fc43af858a23c41cc86b0861f1ec41e78c610df90b0601080b884ef0b0c11ac8371015081615a821704323bdc0a98dda83ff07fc100931e84070724a15404d820602ea006cdbf001a3b647898e551c3200fc2c982e7021a372c40887f7024e0134a828eb4809b39542528f3509363c84347804d1e6600fc2c98ed905ce372c40688e1056a095c2f186090e8e081417f871b04061b0a102c4a51e6a126c790868f056a1b2c101c59700ff086c796404d807e164c76c8e5505ce372c40583db29ee3ad4026807f093612842528f211e4a3e0479a417b8b361b2a03fc2b507820f0c1e28c6918e630cc15d950e809b395401f85931db204341738dcb10162044438804d1baa054c17f404da9ee3ad41ed82b5009a1f3403b80811e3a17b4221807f07de108c2288f1880ff126c2508f211d0a3c92006cdbf036206e40068e1d1c2638240c6803f0b260b8c086807f03f2202c408880f101a204c41b87f710e22154470817b05fe0c1410282c50cf2080c71c871b0b3653a43618e2d0e8e06041d84203906e043416286790aba0b0440f83db056a0f041e282771c22389494583ed0c0a1d1c38d86c30ac6165c1278e3300ee17143e682031881081608683db07860f141df83631c22389411a8129093612847148e2d0d1e1c6ca748e3925160e345968205169108d61b18e251c2204341ed83c3078a0efc0c08399071638b49458e390ece3304624820585760ad41e083c5040905ee08683db166e05ec1878363046a3842187c2b50782541a11ac2b507820f141df82bb071630ac102c205040620143e685df00ee093a0bdc10d024101fe128825304c238449f98e38801b36fc11a800d1b7e3b7417182b507820f0c1e2950518523ae2006ce5b00763b74171830500fe00347ab858d04c2372c405881f106e05ec13bc10d056a0d8c2f18ec105810036086803b056a0f041e183c529ee3ae4129836304de3b1c4c08bcb17523cfc1018081001a082203fce5b078206c40dc874700fe3d5ca7b87671d723d2c0c8825306c606041378b1a80ff00ec1718db90b1a09846e5880b101e203440f883710aa238403f817baa0a3ae203fc10d056a0ed41b185e3046e08ec16283af07620b04301827704ea01fc34186870f6a05ec187930c846b00fc2c98e7f05be0bfc1828dcb1022203443888e1046a392c6e78e4707e2126c2508ee31dca1a3c38d8dcd1e1a1b0a6e6c5970b363b9c77585e307da18142138dcc9c8f00fc2c982df1b9620444388ebf07e1373e1288253295a3ac211ac03f0b260b7c6e5880b106e207c6e78ec3046a094412994ad1c8d08d611a95051c8d08d61b18e8d046e08d42ae800b05893a361b18e8d1cf2178ca67823b00160b02763c26f0b3617b43114ec3807e164c16f8dcb101620dc40f82b5021a3afc129836305820b142ae8ec183fa08da75fc4a1093600fc2c982df1b9620344708ed72a0a128424d85931d823b0c347871b1d8e1b0c3a387671d9a18242ef85e11d0a3afa763c2b50b2e086c7634ed784a20984a568ecd1d823b0c2cd868f0ece1c6c3614dcb856a0f141df8dca9b9f0b7c2c9803f056a0f141df8dcf1b9707e410d82511b960a92759c1f91b9f373c4084e7f87823acc76b8e4b05c631cc1b18e7e9daf164c01f83c1077e0bd46398c7d07120e2c0fc88110fee04aa759c3c3077e3acc72584a51dda52c4a4b8ed6a963085c15a4f0d8e8e)))) (q (q (ReplayFast.packedGroup 6 0x201c16285df1cfd399e18d82d91bcb006c6e745a78b4a169c6f281531b93089c6e44de58b4e16941128e629b9314f429f8de527123722731c53d0a7e3bfc9c48e8a9cbf021c1254e4586360b5a706c59b0d9136de29c853f0cde2e3a6afc03f07d9014e029882b1c192e3e081846c97171604a6b46f584b211e60c180a2880b1a9c6d140538dea39f45c780531e3a1bd45c582eb08f236dc29f853d1abe39ac10d8e452712398c2f18079006e161c2024e49863608326dbcf1d08f7025c13844799e96014a202c3e10a7a14ec29f8c0b180a302423d840508f24c7a5c7c0531e3a39225c5c26304aa3b4237acec100a51bce1f8943d01451aae43a8e108bcb05d4789452f8da6234a268c5ef049910be082846887f707443db83d325b2456a0d9d43d07d9014e7c082eb171e39c473383fb1d0239c472f8097036606ec0c780531d0239c472f849f1f89014e6af849f0b0600e41f8886f11ce21a43e783df1b6e14f4297853b09a2134c73583e90fb6393c33f86ab0de61bd440385e5085e235c4558b8b096212cc210805308152e2e29c853d0a7e364c2808b8a9abf14f429f85a70b4a39149c48e628d5719fc35587531cb10fee29e853b0a7e0fec73584d11db2398c6b98d5f07fe34e276cc53d0a7e3b6276ec0c51d97073c73bd3e701d938de3d98e370a8938e629c853b0a0a142c6bc4e37a75619525c7cecd012e06cc0dd853b1ce2399c0c78e6b09a238dc5c784930382397a71bce710306396270cc587006e07e2596c5931659235648288d49b3719f4776929691a3011493b88f0905714e429f810308d11f869b187008f1b220c48f42eb8fc23d543c68f9910563e342498ecb1efa0bac2c585e1007e247c43688e11e621d54130860890571e347cc82eb0fc23d5429e853b07d21f6c7748e77007a1284086891f10e61fe409181811e611e562b1824c8f1b0bac3f08f550bfa20ac3ca878d0a7214ec291852502ea39dc3b5803d1dca3b3448f8d691f1a21cc23d8e388fc30bac2fe87950f1a14e429d81c111a21f82478c7950f1a14e429d88d18ed6148a3f0c3fb1f1a07047d782eb0bfa3b2c7be87950f1a14ec7cc8769092a13443a78d9a87f714f429d848b2682004c1fd41c18b3e0fe40e0871b26d91c7e2b088d085d71f8471b8fa90a7a14ec70c8f8d07d21f6c24593411d9a3ba473b80130212006c2b686790aca3ebc175871f1ede23c47cc84a3105614fc1fb8f550b1e4c641ff8d5a91e30bac29c853b28723b7429185251eaa1d1c0ba858f0d624e444784e198fc238dc7d485390a763bdc7d7867d1c323e64a1c85230a4a3d543a381751e62163c24c8e7705f200f4776812a9c333bdc7d78ecb1c313bde7d48ef71f323b2c7be84d11f8a125c73b4fc58a7635a23f0cfa91d963df429d87e11dee3e647e28f551d9a3e347e5c4d1092635a27e2cef70b363b2c7be8f99012e14f40d981bb0a760fdc0098e77031e122c0bf94951f193bde3b38ef68fc31f847cc8f81812e3b1e29c81b3037614ec7634edd8a7a14ec252849d1eaa3e3493b801309151f867d78ecb1efa01ec7e28edd1cee05fc05187e10fea3e027e2c0351ced386624a8f7d0f2a38627e1c27301be0a927c0c03502fe128c09582f91e613d5e12e92709e9714f429d853f088210fc0108f3f8ae61242765c53b0a7e3b2c97b8e369e430d449734ecb9e3a3b2c03c8ec11f52178c04b85390a761634131803704e23c8479f85250e8e3ea40ba94149e7f3ea41318ef71e433cc47d480970f2a1e340d981bb1f321dbc0c9875503062caa78ec53b0a7e024c2fc84469e331a4416d4f138e8e149a786c01901693bde29c853b0a453bb69c886b09dcf0324a05482b9dda20ac77b8ee71ea93bdea1a81c09ddb14f46b34eeb83961f4c2a34ee79dca39da415cee71dd60cd4337853d0a7e357429c8d751f520a8408182a30536302471b8d0f18a209743db92d5019218cc4154eeb8a7e14e42344ee78a7214fc2334ee5894a126c7d78ecd1f191f4e9d58656813f027c3ef87d290971cc4425944c9dc71ed41e64edd84be3cc276cc419082e3b5e007856107ed3b3634793409d8f06342924ec387d21f6a760c53b0a7e17b421f4ebf80ba106275cc74302e20e0a75ac5e11bd7162c6f54eb180ce4f1a755c7bb25853a3608a93389cff0d841264e5b84c6243a72ac2552005392e17482fb1fa1391e2d7841a8d0b097c3424e398ff2048a70cc47309f63862719c2f704be07e2712c73709e1386627884d11ad138062f7861e9b9719bc30f468585ea05f494981f888ef17b42214403849605e62b592ea82ef17e4222412987e601460228043005a004400784730afe158c2cf859d0b3204a4201849d021e372c7129063262e38147e58e011b72098c95b880b102220343e788750fee1f8c4708e330aba156c34084770d0a15342009051088611442249049081e014c028812102ea05e40bb852d03521d1c70c4e33a56e203447088110fc61fdc405889710ea098c7018e07021e15342009051088a110c2718453099e121425684cd024205d429687b90f421c3c11290209c5b0a049754e298a9a119a712c00f080612741138dca8803178470884011c393866301864d0c96235a6e5d2472176372c70c4e1d80f6027a70cd2b710221fdc087802d241605f40904cc1923a465a201c5610806) (ReplayFast.packedGroup 6 0x15bca8f55418f261e2c714876caa7f17c42215221a4424914210922caa7b171482d953ba456108c90f5539810a020c0e2540b80c2106a25ac6d107fe502c25a55378be6092aa9ac08f038954663689518aa6706d41975531825a0ccaa97c4ff193554b691c86feaa571804651541f859e49824c5c39d283d261e4c589870af9224e0fe946a8a970ffc449854aaa5316ac2eb489391264b3a3bac34d0ee9549e290876eaa4b15b42b98646aa47548c58b838b176d548e1ce838716355486197832d02824baaa8fc5750c8d4c4e0ac8391262554760f481ed06594d8e9b186feaa371e4c3c5876aaa33522c395839912261d5aa8bc54d21d954562d585d2aa2717a430f4e638c82398aa88c7a50d461bf2a87c3ab1639542e0f683e90d3615f24cfc99d133e15f2165c2cb065d4fb619f80a48eeb0b2c9ee4703818a4fb237fc7030eea1bfaa83c6d10e0154163518756aa07072c54754f78a12304aa73d33909f153666ac8d4d0d4e324aa6bcd890d4e328aa67c4f9036a130aa63c0c927db04cc9f648018e52056c3ab8801030953163548ca0a7db0ffc36d93eca96b0e94593442b8b9610aa9e5c51f2795212e299884aa9631ebc2a554a18042006c06e5497858e4a92a49c1450665523e7688ed9084a392aa41c1330965212e1dd884a908f0eec36d884728d551de3d485090a8d4fb69f6844ea2b714341d2915a8c9f1eb43275469836a0ccaa30c2b1062d515e27b84f102d64ce2a21c8f9120550f63d9854aa8731ecc2a1542b8a3613daa0ac8410631502e0d2844ea7f700fc1f847498e92234a9f9c5a9081d4f9e0b88169091d4f6e0a28330a79b1a8c38153c7a1723f2421290aaa73f417c9118423245d4e46a62880ca71320fc18c492183920e94490536d915e21729b5c115091d4abe39192aea6a31c8c2ed4e4b9c963f94173900e98531e4c3c58c28a69b0bec2528dbc8a931ea42a45343958e0cec55c534180c6084a991c05909854c763d787e0a633180468c530d82e20e1296ec06725d54b566308700880b1a9420252c9a0924184210903ea587019425f841ca573442c7709126a5671e9435286fca55f1c6c2d052a980b601641994f0d801e3c32949c1d125254a9e263841691231f9470e487d90fa22421e7c901121a20fc432831903360f3a94bc3ff0969484e21284272425456e8ad92d910cd4a4e3db93bb10cd4a2e2a6846ea4e7008405a5271822a12423f0c7e10a95029636987008143029400180a0a4db0174723526182ca0e0246ac8d50e01193e32787012473241447651ada35a0e7c1c38be6a35b2f6c1c98bf6a32f021c05c511598262f7c1c68beaa1bb075c0c650d588a64ba2857c05d0835418e00c824a846b1a2411a43b59d9a3a32172c2e50769414612e934ca09f162c9574b8f89fa2e3a37ac0790de93f3e17c92a691f7162447d4fc58c56523a192c06306493ebe1cb92a89f5307349ed4f998a1e510a2a4c3930a913e4ea4992b89f1b0f149594eed8b563bb275ec1171d793a2e0e58e8a9c43073c7104dbd8b2636f23edc5850fb53aae1e08eaa9f0f00e41f84f818b164a2a7bec1df28c13dbe0e693fa89af141426b4f5f877a4b726afc5931abd3c5e12e8f16904700fc4114f55873251da7a5c1c927993d261ed9322918309a446048678f6e219a7a1c7bf273d3cc629d9260900716144014f1d8b2612846de482b893a20aa78bc07924e53c4e26e84449e13165c38b936a9e0716ac2d687a09dff1a4417e86c89c5b16c471643178da60c5a77dc23d1d713bde01080130202062c05b44f582ce13d277ac56f0ace174a777c06508313bb62f485950af93ba62d9841a9dcb01840e24ee1893e12948904ed99db20ba417391149db3437417d91ac9da33b448db82fb21bd3b4617482e7224d3b0615a821b1e113af60dd81b91d671a5416d4eaf8a7e03440e24e9383d20f942dd80be9d1714042a34e7f88ea141488d4e7d870e0e2c5a24e638c7a15f2710c0c328ae4c226e4c09109ca11126dec03f1d65366e043824c984307649734b8fa49250bc2a248f18f5e519a415c03b05f6366a3edc421273109b613680b88d0b14e429f8b8e885f0bf416c41c18a7214fc2174053838216fc02941c18fb607044158587044e00ec76688f1293a3d2478b8e21021e1a12478cdef021e37643428dbc8fb708943ed8ecd044e3c0c0a98dee8fb716fc029803d1b9210842c281c107de21cc3fc810f26320bd41128ef5044e07042df87da91a31ebc610483d85ce0bd476d47db82a6014c08794d905ea37622d3c04100b64b222afc2f505de3bd2161d4a118d10afea4388d083830afc0e082c30abe089c6ef455f9d9a126c1138dee85870afc76682c30936054c1128f02858707040a982251df50afe2c381c11b920f742d3853d0a7614fc15f8e931ebe0bec24e8f4907d21f6c24593411dc20424010801b0ada19e42b984471e86089c6ef934306124bac161883b0abe0a042f38ebc857f00ec2c381c11b9214f429d84a508424d4475783e90fb6122c9a08eef0212006c2b6867905ce0afc161830904250afe15f883c838307042b293410b3e39f42ce88f083830fe429e853b1cc6089c6f7849d0382381a73ece7d1f4612747c34e7d8946125c7c94e63a98e122a6e4ce631b9139c618d835e9cd73b4c0fc4e63844a054c7314837906e)) (q (ReplayFast.packedGroup 6 0x550619e8349199954a61a08cb8946b1b0451a4cc7998e0d041a48cb6998f331c19e8d069dd3115c7744a2d8cb628b28a6c21b2299451e8a3821b23c1427ea8a909e97a72f4c0fe8bb0a10b098c12b9084902f08ac40b885e99df3454677838b170954561309514aa3f2facacc8b20a32b465485c551584c6095c841550b828e0712323c5ab0c8d525684e825523010fe62ce83f8a7ff016cadd4c4587e2144628888bb917621b20f2c10503c930fe61f8c4507162cca845c25f04a6572c10d908aa4df490424d9126a457482c10d91588f3b453c10d91ee83cb19940f242cbab823fca0f2c1032ba60b2c14984612a4a555ca8f81e50f3a5514a948fe88f3b16d4ab5879ca41b171c3274e8d839223d20f2c2cb0f261e2c9ff81030596118426381410296574c1a695e103ca0a4caa283f32a52549412882df0a9a55040ca8fef05fa03dc1358e8d24de56049069217a6b2089ca85520d96e2483490b922b206e525481a550ba6d64d74ae3817d0432432a165c7930f160774165876b0d7a5674ae982cb020609c43c9878b0ed60bf43b781dd0526052caac933b28b2256e0b885248597256cae98619052628b42338fe927060b2a4add5d302060774135861906b654542f4829d04a21e64aea846701ee1904229950b05be1e4c3c587990eda065435c82fd284e0fcc4ad83e9241a398c90b93590b9225baaf0c293250d577e1c58cec9fdf3fbc614c227043245a23cec7930f161dac35c8c29052656ec94380630f390b2e322879903d256ec9438e6300c60b2a943c5b5041d1e763cf879d0f161e64a8e83311cc616d49438270a66f179c99b891491eb23d4ac6550b8ece0c14a859426abbb0b1c9b755c1ab823ee2aeccbe907f62ffaae9cf432ba60a9c32295d8abb7097c84655d99c525692aebd09704aa45f27dcc2631f713fce7f9916b0432417a7f9c22704363fcaaeac45708cd568e2d984570c8d33f667e95a2aba73d0c3c9878b2a261b043b682a72ba3191471455cf893e0fc27e0cfc108423f1a918c427084648c2ae6cbef07f6306247ac8f52b11534e04094d297c32fbc591838b17c1572e12f825320e9572624f849320b13fbe7f7821b20b549be3cf879309e249bc23b4e8d8f3e1e7474655c7843241faae2c2230432453202ac055263d570e7db82552b4d3ede7db821b1f8d5706ad88219044e095483f55bfa4c64dc2a14cb2d0b2600fca1450eba1ca43cc24c90eaa7d32cb49f48d5ea2930c1c18d83049fd345247f48225042e3fc27f4cfe920394526111822704324522adec5870b1a164c91155bb8b6a4baa7f4c21b1fd1477eadd84a50936477aaddd1d5093a4732adcd5b91fae3f7424c8fe4ab7356e4252849b20b156e681f849d206d569e800821b1fcd1ac633e86b0a6d74dac816821b1fd54dae10c822722a928d635e85d8945b16ac4fdc5950bad256e3cf8799099a509c44d83e926d605c473189fb145a28d450a90c712b548ae210904120863f2c8225217a0b640ec78e8fe0a41b485c2128427241a468c88291e92b4e461290bd217084648ac78e9112a42f47bc8859217234e461cad3c5e72b4d509ea1384ccab6f34fc1a48cfeab6b1e4c3c5876b18521ae49b455b38b9617246c255b1844e08648994fb984ae3ee28cac2552329395672a8fc8a6871a6c9a155af80763f5aad6d02f044e4822ad1d5a316d556ae19f83faab531b042d0559fab3e2d8c5f4839519b1569e04082e4ab4b1e4c3c5876eab47337c1ca8bf0ab4314046b4559fab3e0e841c58bdcab3f2c7c1c48b54ab3b055409d84ccab37098c84e509fa13e09548c1559987160e845ef557b8f6255ec1e95597872a336aacac79f0f3a564e08a848a817b005401180bcab2350f42e287d2ab1f171432b536b8f3e1e749b5511ba2361264884558d8f6a0f4aac5c6d3062956263da8654ab0f50e49d5d3ab0ca54eee9dd9320a153108c8544cfd99fa2d6c1c48b26ab0b1ed432855838d7a1c9267ec3a107162f8a258c6d1096133e667c838d074a2d6a67cccf907162e7a5afccfd071a0e945af4cfd974a0e2c67e4095836a06f404a9262ab0317c4229843eaab31e7c3ce85f3049e556404581c4aaff0c5c0d0836ea8971a8c284944aaafb0e4c66d557b98c21bfaabccae107562ae2546ca8d151e0e6456655778d720c12abac39107262dbaaafc7b12abd317606280c318b955ce4188842aae3010405b4a8d871a0e94546548d8d4a1e940e68345291a55be6309466aadb17a430d4b6989fe2da28ccd0e305ce4662ab5c5e92ad318642be55678f5e1b443f053438236123a565c51b0ed12ade55b934315bd2ade5658345067e2ada565cacb194154cea0584c2a7e70b1ca998380958b01549f94aa1839e4c72545caa1073e0e945454aa195420e7456252878be64a1aab2c41300d1558e00a8023016d3a560078e94a99f1e4c3cc94ceaac3108476c555f8f4a34b2aaec39119b1556e0c19516aa4f1e4c3c59526aab3023caa455578ae215dc323555596d6337c1cc8d2caaa355445c49553871a2d5aaa8d15b071633caaa7c38d16a9107e2d9841eaa9b1a4416c554b875634c2aa4c5f3049d3516280850b1a8905062d98416819b03340a08068aa8b1584aa24b61870e0e741cf8b60aa8f1654a8a55458ac6191aaa1c39d073e2e927cccd1f1a5a320c7cc8b6aaa3f) (q (ReplayFast.packedGroup 6 0x1b44af753c387164f0ab5ac7c324f55ace2b185730d955ac60be94afa95e2d84aba8b5288f301ec23c56af81be0ab2b56c5952d57199c30d56a9893e3e1aa06c573091d14f629e940cad4f1a5416e56a58aca186a719c28725d523062c88e3282f3124c2c98f8681df0a040bc88c081d303a40ce80eeac371eb442f8861120a23bcb0d8700ad4706d41c042038f56056c283820283c71f0c0f192e6ad4315842b686caa0c7083c106856b20c55a7e3e18c20a7574eac98452b387264acab4ec66f0c4158ce0b3851f032154d6123808b2a6958760fe80c30c5624949f280ec8fa718ac3d987d32c39477e26f8488a1d7477c87554d7ac665314a6b569b9432285c015569988ea4772b4bc5c704555a563d587b11b114ffe3cc93ff06615a4e2f68444ad1f15dc2b48622ad171e44261567b84a64232180d67b060146a68d48c13071a2f7a8d4c3a3071233ca86dd0db23520b9c88754b38b26161c8e8409d806e07e4a59809cac171654a1f861aa98f15c42b485d4a87f15ac2b185d2a71307acb0551898dc60cba853d42103194216842918904aa429a936c1fd1769433e228926c9f4700d40be80a29f3b0e6466d4f6997a22fac19f8c109e5304e41e187a11e524afa7a7c13907861bb49ed87a11e530ccc1a68f0786f23af2750c633298d1f863d785cb068207f405287e11202066c9c44e3196fa35c42868d6a9beb2394a5b488b911607046fa4917a87e245a445cf071f461644718968f04323a842d8888b1e9e3da448b887310262cb417b8f28911716644454f07ad1e08641118ea11e0e16c433a92e49ed314f429f842708460bacb458f688d6312647c390cf0d6138c6794825f04c238c46db8f9cad231654334861cad1f0bac11282271e0e054c6fa4483821e127433e8482aaff0a642354045808a02da959c33b05661b4c395957f12024acaabfc83f109255fa96cd61d25b256320edc16703b614740c848af8a064922453c8af114d5a361e286430f415a2e2d78416ace305bcb3856538082594ab44c08d0885395e7938f150942395ab43c59b0c355a1619a81e6ad070d2c0f3568182e21d0c1c0527b86ba49eab3fcf9109363d62b3ec5af294559ee2b4857b0d85510ea2186f8acf3167c1f956778b3e0fdc00a857caceb165c361566187ce166cb30567386ba0ab2b38c16b00555866b0c857cacdf06dc27c40af82e202bab36c73b0e7e15f2b35c4b71cc14e8e2c793a2acd314dc2998d8caccf0a0496e5665917a144ab31c5eb0bda13c2b30c5ed0af9597e01c843311060fb2b2ec65f0f41596e29b85330102179c21c56598ad6187ab22d64d2c8a17fab2bd3071e2910ce29b8533086517fe29985310bfd4e8e24c83ef2746595629985350cfa11f2b29c0890055594600d9338ac9f14cc29a84990cfa247c9d1847cac9b14dc29985e10861383e29b85351c1d10ce03d8432ac9705fc28956498a6614d4087847eac8f10ccb22c8751171590e0278408ac83178421b46038ea21624301563f87861b8c3d04177812605dab1cc0672c7117462e885cf0af90b0600982c0ac7b005401180b8a49b493410a50db85f60ba486d5185a30a461c2128ffaac77054ca4756398b76106ab1bc56b0ac61762b1ac69505ad5366a6c94c519161a946a554c58d465312349c6970d261e82372c6e50f421a5c26156339ae2325c3528d6eac6334d46ad83ff1acd496e2d8821286e3496c1b8562f8d1a1a2c3d0556f839a1ec4ab783d2a79307349e453778f521424354872b26ee150a9d4c0c927514eee3db93baac5b1ed49dd562b8dbe1b742be55698c2255a2b14c7c306b23082b13c7c1271a1b7435a8724ac3f0734b0f5239a472563ab12c60123c9588e1ad85daac430d5495f561fa8f203b2b0ec7b328d91da63dc8768905b171c3d680c325be20b47af561b8efe195ab0cc0230889585e31580c32839585620b81412c2716dc3d056119e06174ab07c493093e4902b06d26f26f24ae2b05c1e9051d5826996828eaa5b1714a96958ea7f34fe419956078c56563ab02c393073e33721e8c1cd07a1579e2e2862b2bce5212b01c6a90a06481ab00c62b04fe20b4ac7c7ad2b1d57fe28184752479236e29b83bd0c66236c13f55f58c521eb42e2865711da23cc45495f481d751e407555fd82720552afdd1112452128490755f9839a55eaafbd21f092e486aafac89509693d6e2cd8f5b0c3957ce3478488abe315b42e955ef8b8a1c02937d26f244957b6af68c790746324aaf6c39b075234229e7d3cf01dd57ae34882dcabd315842b5861cabcf48e432b4f8f836e06425dbcbb71f1e2f22af2c05d00e94b5696a83d2887f17d421f55e38bd61872af0c357184156463d69590abab077c1ec55d38d7a1dc2ae0c7b1277707449dd412b8ba2173c05f405380a60baa092c12b000a0492accc5af0bad46961358e009dd71ecc7754df1821e04348d245ab8b5637c2aaacdbf21ba14b25d1c38d174533e667c9554aad71294a14555f83ba51ec0c6482b8b2220aa7e7c5891f9d23ee01a88fa864b044c19248ad89fa22b2aabc7af2abd50ae39b942aaa8f196caa352cf8c664b3a3bac6e70ee9507e39e941ea7971cdc9e553db8dda4f6a96ec5bb25b943562f890d4a84b0ef4a124a358f261e2c2d58a2d146a1daa991c05d264555063228639054d54a6aa095291a2d) (ReplayFast.packedGroup 6 0x14bc361836114ae00a4012857507ca0fa45218a4b14ca1a8c52e88ad1432291c1278bcb23260b748da836323f51abe1f383e90a5e148c357878714ae246c5218a4f14ba5a6c01489b5027257841a8944e936b0f9c1f4852f0a461abc3c38a571236290c5278a5d2d36278c95995e1138926c64da973b1361297639581d12ded22be4f288a7115d219e19f8866923714bc52d48c58a5e23143958a5a918b14bc4628a5b0a1e290a462c52f14ae0f941f48a5b14861e941cc86a30eae244c48d92f1109221947a58a192d3626bc9fa8991053a0a7c49f8a532e525cac7af971b0a5e295c52d8a43148e1e9435185352a3114be29783e91e6225842978e2509f62a1c52b8a43149e1ebc0e59361118a4bb498989c51e8629724d4c9a903fa26e2297c3b914ae14bc52585330e6229fc25a9483148614141f283e91456131c523847507fe153491444b588ca294c515972b261222ac44a84b52e09520e53f84490a5e50e652189610a4257ec2354a7f94961cc4299852f0772295c1f283e9147e5c2c22f89af14a628ac31587ad0b8a29fc93e53098f5a0f941f4972b11ae29fe36886d32e36291a297ca4b0a5e293c53f969b0546293c52b852f14fe2864b4d8a43115a009414f8017017226449c1802506c215d412783e507d226bc523822f1796278c0fe95cb225529fe5328a5707ca0fa452188ad148e2f2cad589e294cb13f452149e588ea520a297ca7f0772295c1f283e913ca290c5278a532e56292c49f88ad0a6213f439893090a5e291a52ed0c72d352796bab8a5d13c926d631486331369298619f932094bb14dc53f83b914ae0f941f48a43149e294cb958a4b115a13f43988a47287214be5e588c30a5e278a4f2ca7f0772295c52e8a6314ca298429888ad09fa1cc44f285430da6232c46b862b136256ac50c575787ca0fa4ba28799284d411681c90450842416abaac3492b812a862e5834115415d4e3158eeaae8b0f941f397449d171ebc74557518f5a579aba7c35127064afab9fc39f068a219aa45c3e707d2234ca4587292e7d5cce1f283e90da21b4cb99574d858e0bfa2a5c6330a955d2e1a4915aae3b1f1c6104a6d87ca0fa436886d32e39297e29a853314d927961f283e913ca2f2c52f4a718f5e0f941f486fd11e21b4c53848938672224aba4c7390ed95d1e3db87ab15050b1634482c4ae8b034422e57438b8e49f2ba0c3b7077a28644d9573f94ea02bc505573d8c5218ac531970b13655ca606280c32e515cee3158a64a8bb1eac1e641858392056c0c24f55a8ba3d52b9cc96d279e2502b9bc29b00e95cd60dd87a0ae6726e45e589c6ae6303f4a2a48398cde0aba196c6e306590b160888363058a20e4104572f82ca0df2a5cc2ed1659121629a853309092d86a5c8b60ad470b1c196832b0f225a8ab96d3832c415cae31586292e5326bcb858a3eae4f5ad4b4d5725855e0aa41e38a18ae1b1e443b54a7193ee2f2c538542f8a1a072c3d484d7285e151a543c51b1c49195e2e4865694332a1c14b8a18950f286454382990a9a5c32870c2e921c15c5eb8b818ca74b1eb406286290b8e4e92b91c32304255c860ef835107b128ce1f383e913fa02bc519571f86ae079aae3c2272b8d5c764f68bcb14dd5c6e5e589e28cab17f432a571383564b9aa20c7af0a852a1e49f8a192e26510253fd71b14fe1ecc543571b8f5a1ebc53d57199fe63fbc3aa936aae2f059416e571583b20f62b89c291004a005c05c8194a883510450c4e2587ce0fa47125441ae1628fc4b080c50532294c31482911322510452d8f4303de2712318d4510a9218c2b88d7110a1e1434534571192ce14244b6570fa3fe480c24991ee8a3b1474a24570dae1611b2b4dc029003e009400b969aae1719141f283e701b61172b84d23b09364482902d709240a095c8bf570984a609848c8570794862584afdc45f147e28acafd9705898e291aafdd44914960f8c1f283e908ea0ffcafd544982ce5122b81c42524211dce06d8772ae0307540c85189858e4622358c58f0d615bfe34b8488adfb4fac0c756fb83aa517aa5cc3a5295d2d86a578b61297122060ea8880adf3143c5c156f7871a512ab7ac2f721c113a63d084e92d995bce3b2875f0f415bc687791d109364772b77c45108ed16de2db86ed294521f643e92ceaddb0d449b347e18da61f82b75c35127b55ba62f485eb0f4133ee5c98d211b3a456c6d14ba38d7e16825aecba316ba0e9467d4ba387162e8aa5dc56329755b9e347848eadcb1ad435d857cadc70f14069809103895b861d58ce2adbf1efc6e656dd86c644f2b6dc03d07d9032e06880cb08851f66a6987d912295b663b39686a96304a493c4c638682318a475c1cf296119464758650adaf04e49a054938dda524aa26c4dd268551160ef95fc91b30e4c159944d11b25112b69c11509ba564cb5e84bb0ae65b4ab6ac70709995b4e6e481c4ada317d42718444ad9f1144b1c56cd8d26123ab65c08d08aa1102b64c56d0aca174a21fc4e3087d5b1e33a85daad8b2ea422883f7001e0044a53841aad87167c36556c18f9e384a091c00902455afe34796bd89ba123a8d0c171091d0ba617482f705f64362870d0e105ce0bd48d050e1a2060b8c87056bba40e12948f656218dc65882b5cc50b07f54f3e0e683a101364f3a9e0d3c101d15ade1639380abdf))))) (q (q (q (ReplayFast.packedGroup 6 0xcf44f1401f804a132c461833d13d9005e1f180290ace12bc46181e3066a009400f8017115e5d1c19e89ed2c4204e49c1829b00ea250499e806d2e710f8e01484af1186078c012801f07c6005c1f283e9099222bc5378343067a27344f686bd2c424e0c534970b0536298c03a894107fe01b481990490932410a2b3c0250af2159c2ba856f0996267a014c8c3066a009446788c500520d0c48c89788053230c1d0839b07120cf44678913119e0cd4012891913722544b1080292835246635e8306922700944de89d90d7a4524b1048cf9186074419a8025119e244c1a1833d277a27544fb8389027246245094913918607441d193bc919f230c19a8025132e269c1a1833d0a1225e44be9375027246241c68982895f230c19a80250af2159c2ba856f0bae22bc257899f06860cf4462897912fa1b8c09c918910ce260c1c689a6895f22bc2b38575095e244c30e88cf1505244e45785670ade175c2ba89130c3e233eb9288c50ace15bc2eb88ce9227230c19a802506860cf44e689ed0dc6219a467c10503c60f9412f826102064f1a257c567118615d43a383a30c3a231445788c30f56159c2b781e30bae0edc01283e507d229ec26485c92e7a1804537923f2b0a3e9c91788e9095e522a462d3bf11875c9c01241e383c622be265802483c7078c012801f002e01d451b9727004a28bc19a8343067a27044ef938102720b1c99e89fd218e2572456c7670c45078e0f18335004a277c0ee833d2d361f0c97341e3804a132c0f180250dc60cd42b3856f146e4e04b10834303a24e0c4e082c713fa0a6c2eb8867277a0e3451e41e3866a00940f1969a90cf1ee4ac14757835a4b9a394cfb91ca912d645a93e51249112e3c9876c87cf109c8c543718fd622d210fc6a7068a55ba014c2812705009610f837114ae159c2ba83e507ce0fa439480251402293c4a58a2b12c202bc7458525119e112c4328bcb0276278c26186d30f1212d401482510c3e0a8cb4d83a110cd00a6a078028804b1ca40eb821f00520dc4012857514020f04a0d81650eae094412580cf113613323abc3711402075c4c880b127291ca610f8a5707ca0fa4266942717961b3c5278a2b127e2a844f144b580520dc45008739043e293c5218a5713221db43b7869f0c2e4d942e28a528897133410fc4c714ae0f8c1f4821f0896290c51f8a472e16117c4d78a531dea28ac3d685c52bce486c24f854d2475087e10f844b948649444a5421f9456087c1ff8a46843f11240148a8714be295c1f283e707d2489c7b1854d2452290c4a5850509a612d4a1c402994b600a45218503129500a6014894b0e52087c2bc85670d86290c52b86a3123222b446288af08961e9429b87571226230c46949198a9a3e7a461c4c714ae1b4452348af87ca1534916421f9486295c35187a5043e231429b837107ce0fa4505974114da02bc53a87290eae246448989052916544431989b306922862014c8c30af2159c3618a43123600a400f83e30ade0fa44578a192d3608540f3835705b2430cb7a89a8915f131c1d28a4314ae1a8c457491b9486295c35183e507d22f2c461891b2d065a6c1d288af8a9a290c2bc85670d860dc41f183e507d25c1c91e8ef5244222ba48dc91b285a5a6a48dc39f1389230e527821f9186246c497821f069a255210fca57043e28644b38a430a125104463890506925442497c21f14320f941f4891b1796230c52b8a4312ce1424a2088c7120a24bc3d789c70692519a10fca5712e20d2410f4971843e290c4b3896d8a120fea10fc91b1186295c52189670a12510446389052d36087ca8897330696255210fc3e91236230c52b8a4312ce1424a2088c7120a24bc3d785790ace1b0c1f1833512aa1be49c1821f218525561f283e917960dc452b86cf0da25ccc50282c727b9246e52b8a4312ce1424a2088c7120a246c4f148c394ae290c4b385092882233c43288c325e2231c482892f118a0dc42bc802907ce0fa416f973f143225b416c89711356276405789e925f22554a1b972e92e31b4c19d951092db295c52189670a12510446788652e7e5a6c50c835103be4b9c3c4974e92cf24bc52b8a4307d20f9c1b88a13015e29dc27e9441118e2414538854107ca0d044fb8bcb099924be52b892f14852536314958e918b290c52b88c5125f1a8c52d48c5918a293c52d892f12970dc41f383e9140202bc525492f94ae290c2849441118e24143d788c5099e15e42b386c314ae0f8c1f283e9284e1b3c51585230df216fc910491b8da60d04a8848c59456290c2bc85670d860dc452b83e307ca0f9c1f48a0114b628fc05786a308be292c77a85030a9a4882457ca3108ea28ca456c3e70a9a48da357c73922bd14be369833f0df914763c8876c86e3295c48d85790ace14bc36183e507d20dc4357851d1486292c35188ad1796291c2a695fe915b290c48d83710d5e295c28e8a4b13c61b4c45797048d5f0dc4357852f07c6246c52b88c512ce1a8cb4d838d0af2159c36183e924011abeb8f891b14ae23144b386a30af2159c29786c307c60fa44a8839324010dc635788c514ae246c4b6896714ba28644a6969b0d465c443d2872b125e22b44a5839728961d5c0cc8370925f231452b891b12da259c52e8a19129a5a6c117894b115b0a7c14e897127ee24ba357ca4f0d5e512448d85790ace) (ReplayFast.packedGroup 6 0xaa2518c66f213d28ae4d5802303d207ac00a8a2b146202d451983ad0752572c4a781fd2d06254a519ca2b1462079c4a483ab06ae25da518ca2b0f9207b40f5972f2bc22742515d6b506020a7c4d5857b0ad21b145148a2b1942273ca168a2f905a26da515c1ed2de928a60f681eb12660e4c1d589372e5e24b250cc5690aee07ac30d8a0baac609c24bcc1ed03d625e2452ca81114a282c4e58a13ad6a0c02505c1ed03d60e4c1d58a092e5e25aa452c1e9114a267414f8a79140a5ad453e94c70b8e4552502c9ab03da07a40fe96ed13d5269e2b4857113be40442eac3530ba92296011857703d600541288a0514f21f1c45280b5213e5a444d348a5935607b40f481eb2e5e2824117912b03fa07bc4f588a51395281612889ab04e64aaa500c9df13fb5ad42ea49f7867a4d9c4f549e385fe278a4f8c1e903d627c2180c1ed06ae3d0c18049f1936a570c12c95b093db27b44f8897f074e255a4f8c38f072225224f6c97713760e544a749d193da25dc4dd839713a127b64f68393075225fa4f6c9a5071e28424f4c34d13cb07b40f4936693c70cf44db49df83d24daa4ecc35b14492756b5a94c6939b25ac1c58a08927324e449b838b125927268a5821b23c9271e4e38949071625fa4e3c3890742255a4e2c1eb0e5127060e6958c937b2614513839713f126e6036895c936b07a44d9d5c71f6d26c600e801500e926be199835e935b0e341e849ab935a15a42bb81e90ae207ac4d5829b0526187c4c68103020a175c16549ab935a26ac4d7963d052a11aa4d7ca29127a00740f58015135e5cdc14a898d00da3ee43378e54935f11ac4d5c0db0c8a4e22453c8a7249126a633782aa934f07a44d3907b043642724d3c1e903d60954895821b2301267e30b82710542558a4cbc7370ed926460f6833505fd260e0f681eb2e5d25f63e392e692f340041b1900c92e3456410c9030870b05c41c249678c7e0a3a4b0c35d06ae1b1a4aec7b12c3d22961a58c20911f1e443c497130701113e1ff888f114a113c3bf929686e30dc4a3749558f5e02924a8c01701f6557a4a5c6452a7d250625b8eb0927f0a04153491b8e0e1c4c3d049198cba19acb1746dd9aae2ddc2838d508b6f16dc95f469d8942126c8ed453f8c764ffa27bc2fb121e00ec76941c38dbe16f2068c01709ee03442b6857b0a7e070c3e086392c5e1a4c34a86dd0d3a159405f87412cda117c2914741835e3e3a068c4f708be18e406d80d901a214fc26484590e820d54106835d06b60cd40d781b712320d741ad8355066a1c6c49f891b19fd24fe6478d47198a353c626813303fa1b6c44990c3108a11cc45584b2923706bc0db83fb09f6064248cc8cf29aa49e4b7e9679002613ec16c891b191e0fec63c4741835e06dc3a093eb0319233e02180748e8306bc0db874100ea01040c647418f820d54106835b038606bc0db870f0e361c8c2de866f0e8224640c888cf0a45246600b870f03864abc98048cf802e1c3c3d092af2cd91d060f6948f138513de26484f68d5f1edcb0f44f78e82117c27b86390a7e1abc1ae835b066a1c3c38d8eab0a4a24644678f99073a327248ccb65167e22be1cf8b888d5f1d0422f84f70c72036c06c80d10a7e22bc1ae835b066a01d400989191d561c2435782a4923314a42458919119e32746b58d791aea047c73f491996ca4a4c5c148cf92320fecb5c8e30915f19d406d835501b208349b547418c721f040e1853f119e005c29f81c306aa0d6c3e086392c6a19d422c845f09ee036c06c820d01aa06f40db87910b7a1d04399871b2dfe149408e88af002a4e343b8491b9c96089c76848af802e14940a9802b1fde22bcb1d8a288e8314fc0e1835506b61f0431c867508be13dc06d80d9041a4c543a0962f0d951d0698a852906ba0d6c19a815307e65bfc48d893f0e822cec63e8c81190e50bc63f493f994e5834adc892f8442430a48dc529123633e46bc8d832c0635aa48dc7411233344468c8b651a1a50bc687474196c24a4a2e8c0170e7a1d042e840558b52015247fc94700da28ea457c94f139614044e4473b8732321a27bc45511fe13dc39d835b06ba1d0c1aa833501a206dc0a986572672385c29680db01a224644578d711ad6456c686491992362464a578b3f17122d5c9bb8b8292334d6403689192d722bca48dcd3b19fe2dc48638ce489ef115447f81b709ee117c296491995ba2b8456685491571244e0e581c9038e2b7247fc6390f82070c29f8737119f1c3c3d0438583da07ac3a18384918b0a94461c66f04e122be5c88b33171a2d3c5a08b671126522447f465789f213cc39b852c8c4f189c1cf839d172d189e65583a5168115e62ca861a8aeb15d4811842523dd15d62118421205915be2c783ee8acf041415744af86ba5c52012d6f5213d005e01284cb002d11be1ff8fd8802f293c00b88c287d310948e443e3a1b6558476841e38c4a078a00bc0172775078e43083ca80534054210901c803f108c21391d6802f005c00f80252e5a0f8a00fc01f03c6230c0e8943d119223bc3da8029078e005c15683e92e8a189c32b43e9802e007c0f188c303a250f446488ef0f6a00a44d88656802f00a400b802509960fa200fc029002e0094265801f2c424e0c1f4d70b052611ba1f2c6db13c90f8e01488c3067a27c2014c025002e0a549c196211186)) (q (ReplayFast.packedGroup 6 0x53f41384975935618ac4b581d111ea0cf44f4895292930e140f581e9225626ac13985690ae2179c156821b2a1a46022f3c1eb133e00721c2c20303da07ac00e936f135609cc4c2899d054a0a9c4e387b7070a216c97885e6928f26ac13982ad11ff07ac00e8617141513660f681eb003a4dbc4ff420383da07ac00e936f04a2136450488ff13f2271c10189ab04a209cc4c948ff84a207b40f5801d26de26ac01181e9002a251c05a89371402545447f9083211a2834334908a928f09440f681eb003a4dbc151894712e9136626c8395129209444d5827312f2264e15388a583d607a489588a504363fe48c080fb0cd2427a4bcc4d9072a2524151897583d607a489585690ae225a610d89fd2301258e0fe89aa89b3252412881ed03d600749b7896b09b20e244f68f4312b113664d584d904a209cc0f481eb22560a9c0fe85d512a5136612881ed03d600749b789ab054625644e3882910b64bc477384d8929309440118015016a22dc4af49479e8627b2493c1eb2bb523fe31587b328464c3a45bc1eb072a420c04d893c8407094400a8023016a07b40f5801d26de26ac13983c7138e26a484f401d8406007412881eb2d1e186e84f81032c7913662318962803b13641018251003a07b40f583a3075a26f4b97895889b3080c00e81ed03d6289c26c8389074223fc50844d989b2251c10189ab04a215dc0f5861b03fa27d44e28a11045e229410d8ff9230203ecb48909e8c3713644a3820304a215dc0f481eb2256095412b907b22ae03ecb48936a89b3080c4d5801d04a23f0a180c86111de218c3f689ab03d656241808f6e846b14d42998a6a8407080c00e89ab04e6186c15282ad003a26ac52c89ff142e136449e87ab135a3ea443180970fda08d403588b48c372634150801d135609cc30d82a68eb304149b5461b803a26ac13985690aee07ac156861b0ca3040c138462f8ad215c4a8645e79dce118c4c945478d9e136e09c833289b329641c689fe870b07b40f483cd10520cd44fb423583d207ac138866926d50826011801529f9080e52c81ed03d60df40b289c5003a26ac10184d903fa249c4ac8949041208d413781ed03d60df40b283850ca214ac0f681e903d644ec89887590bc6020417290c8846b005c1cf89ab070a25240fe857b0ad215dc2b8826f2c320e141b0857b03da009c0f481eb22c644bc89c858d0bc6151c24791608413005c00e81ed03d60df40b28203138a136449389ab070a25240fe815706fe1c9c1b0857b0ad215dc2b882712c3207b40f481eb041241dc83a907d0bce02041729064841325641cf89ab12d207b40f481eb12f200dc104912f227201e499385570c5e08d404e84db124a20d445b4209806e07a40f5820900f625d48968e8316591946328896892f325d440f880b0ad215dc0f48b2d1c325aac8ae4975802a49da4b2c039296d249e00e8203074a285a3acc38503da07a40f5913f226a1d648b185e701020b948664759802e15ec2b485770ae258622a3c6891d4e08d226cc9db074a254a101c01d1356080c0fe84d8840707b40f5837d02ca0dfc39389c5070a276c4bd89e712a60724283820306024fba26cc01d06c20e140f681eb06fa05940f4912b02ae26ac2a3895912d21eac19e83cd10c6216c43f92f12752194449384d88ca3140c4b24547870a151c287850714cd151e0f49153070a07b40f5837d02ca14aa00ec1ed03d6007414e87590ca20dfc3c385468ca3007414e8759135619440fe81ed03d225fc50989d112ee0acc89b47598ca215a42bb801d05460a7430e89ab03d207ac0fe89a51356194400e829d0ad215dc151861d03fa07ac0f495cb01f65ad44ba94c71fe6096cad8465193561d6431585690aee0074151829d0c3a07b40f481eb12f20e14b9789c513ce254c4fa897b0a0e0eb43d3860122ae086c32849798eb215a42bb801d05460a7430e898313ea25ec4bc8601134117562b481e90ae207ac895821b042e46042ea9176934307a40f5909f22ae03ec10c902e8eb315a42bb801d05460a7430e89ab03d62a244d0875903fa27bc4e28a0d045e0e5c452909f042e03ec4d349c583da07a40f5837f06fa1e44a34475983da07a40f58759141a5cbc4b783ad134b44ac12b91568eb326ac0f481eb045e0e5c89546518ca21d62180c5fd08f5007600e829f2d6a0c044c194c70ad215ec36289a5130f261c49949a583da07a4b7a82e92455261e4d589cf145e328200ec9ab04e60074154498383da07a4b76497993ea0e5c4eb497583d207ac1298fe691ff5cbc4ba48a583d207ac10c912a8a8f26ac2bd81ed0ad207a44d281df2d6a0c0497389a30d8a25dc1a886a512f607f48a082e322b100762bd85690aee15c447f8547114a00740368986803b58f400a801d00ea15a42b896b50bb227c44ef48a5802a007403a85690ae25ad418085d91452277a2a3c979114a23fc3d48015003a01d401189830a8e02d433789c49403255c04d8936930726ac49880c31d95151e0f681eb2e5e005400e8075130624dc4d581cf24be1fac3d494710a8e13ec50381672e01260e4d581eb072e08bc7fc4979940225e447fc9a5136223fcb1e968f138925e6500829f1432260c4d88a11151215a42b885d7147623fc4ef85c912f1280651b829f145615a42b889b1140128de5158a339362277c4d582730cea) (q (ReplayFast.packedGroup 6 0x741de81ed03d21484a0b95310ff504c604f801d018e1eec14f84d9135607a40f596b502b207f409889ab03fa15ec0f6856903d257844bb82b305ee1b248a041598baa0e3caf08983136d04c6b1e95ca818f0c4406389ab03da07ac00e936f126e28344c189d7105a5ad450740c7803a027c18887bf2bc20c44063813102b2260c4f74159935607b40f482b303fa0bd485e41318622007404f9715018e26ac0f681e90ae204c44c18935056607f417b914125ca0c0489e4131813e007418881d92c66031c098898313c104c600b89ab018615ec2b885690aee586400e809f2e2a0cd41598159056626ac1de81ed03d207ac0fe8f5f1d0e44a489c882f106608cc118836703ee07d41ef884103520c54098812f0db21b5c98f41599356030c00e809f2e2a0cd40cd81fd1ebe55cc18940c7935624cc4e78311130626dc41680bdad6a328205ac9ab0996131c5128a15143628743539750813f257c04f81ed03d600749b789ab03d2031c05e8937016a250c0ac81851362277c1c889332d065ad449a894503fa171cb6e9132830b26ac05e8279016b02f447f80b482b326ac05e827313aa0ab205ec103016a0a8414e809f003a07b40f5936f03d20054138862f017a13ec28d92770ece285c52889ff149229049e1838b10c61e7491587ff094a061205ec1e90eb207a408289b503063fba05ac98d003a02d405e81ed03d64dbca8a89ff135615a42bb81eb045e0e548c188a50c3d02d606381ed03d600749b789ab004600544988937016a080a063c0df018e05645194267936219d44ef415982b2031c06f85690ae20a7c4d885d713bd056606380df03da07ac00e936f0046005418688ff016a0564518897e82b3037c18688ff0a8e0564063809f04ce056c29989ab038e030c0f681eb003a4dbc1de85e70fae06a41c2885b1066213c4bd83d107964b4c3bb830b1249179e0f681e9025a179c4bd832b066a0f2c431834d0ffe26544c589768bcf04cc263899884cf037c011801504a202d41334547861a056406f809f0046005447f80b5003a179c13385471335099e0e389ab018607ac04d951504cd179e00e81ed03d64dbc50385478cde0db21c2c9ab01860ef40f681e90fae06a442d883307a20f2c3bb87b1066a09f41968a0f045e268a1b6c7bd2801056606f815903da07ac00e936f13f226ac0118015016a2614101c22f116d031e06f80c704060e2c1ca894713090c464d5827984e60ab2101c1ed03d600749b780c713f2271c0acc0df128d031e4d5801d013e1ef40f681eb26de284c4f6829f018e0e444e7898312ea49ec4168ca0818f00740f681eb26de284c063898313ad031e00e81ed03d64dbc4dd89ab03d207f4501811f05c642f204fc1ed03d600749b7809f02b2031c504898712d5031e063815904f2027c0f681eb003a4dbc506896f07220c42063c203018d0c062e396b51289080e3d989ab0c560e1432a8159078e027c2fe8e370412257c0c193fc82b3285c13c809f070a07b40f5801d26de273432a87b702b209c4180820312dd0c061c589fe82b3027c0ac838b09b10566081809f03da07ac00e936f12ae0e1c4a789ab04f225bc3158385139a025c0ac893904de0c047108a6109f6574c4b9436b90c61fb47b742798bce0e120acc09f070a07b40f5801d26de056413c829f13b625644fc8391137e0d344f289da84f30e140ac809f03da07ac00e936f04f20c344788938861b26ac13996ae84f3027c0f681eb003a4dbc4c189d71e8625d2101c9ab0c5617f49d9415983d6007404f81ed26de05644ab8953070e27a44a7415983d6007404f81ed26de0e2c1ce89d713d226ea04fc15913c213641c28a4d0caa14c4101801d13560ef40f681e903d6258c89b836b0566027c315827906da20a443181a9061a450c4cf81e9139e0d6ca638a8522aa172c51c436d803a179c51183119e86273a04fc1ed03d2258c89b82b304060db41b589ab070a293432a8531077a027c495827f10660c440d487af0a8e0c3414f914313b226fa188c833106206a4188878492570e144d580c3041123c614e8a168413285c14e893c818f0e140f5820904e1027e0f681e912c644dc15c8203135608c45268385004607ac00a88f10186031c4bc81e904a209bc83d80371256027a478c82925e609fa32ac1d1039e072c4ac829d1259151e3db87af0f66288cb5a8a8484eb0fdc8a74159949a09d40f681eb003a4dbc4ff815912bd09d64c18a170caa20a442d87b70a6207a410189ab04ea07b489b827903d600749b783bd13fe0db42a388d28cab14c44c181ed03d2524c00e89ab077a285c0e8882910be218c48281a9025a0cac19983350f121e44371937509f61db434f8a4511e229521c2c385131917564c1897a870b080c4d5822f09b1080e1c282030baa0a7c4c645d5870a080c0f681eb003a4dbc2ea8655141225ac4a4898787223d0c4e5494983d207ac502912a8bab07b40f5801d26de26ac0f48a1313da44ac2ea81fd12f519561c281ed03d600749b789ab053a261c50689370c561ecc98792f111d219544a44987803a26ac0f681e903d65ad47a18983298e261c4c981fd056644a24c9c1eb13e625d44f785c7230125d64a98391136d25261c2829d03d6282a1c2ca17070a07ac00e899f09b225241c58387129e0e1401181eb002a25bc4ba85fd12f3) (ReplayFast.packedGroup 6 0x14c99f497580a63e4a386c0530e190d9e029836692e7014c947488b80a64b4241ec05325111e8602987a0838b014c0e246858f4a541229dc0530d2649c229cc5af29b90bae33a9622813b05f412f809c83834adc01b94c280a7070402942bf8ada15942eb41bb8b52201a029c83d05d606ec44582bf1bbe370c34280530a7214ec29281751bb225cc4088b2d04c236dc6ff497380a61fdc0924685894a126c7038ecd1bdd0bae342822705d525be14082708d0b19d4342496b8cfa2e2a41ec1bb1d8e222a2afc56d0d91014e2af815300a6376417a8dc280a720f4175896f0442014a41ec96f0b2e157c38c883d05be25ac77f82f51c9d25be4b78f3905ea3a024b7c2f705f6396241ec2e3056220f472c496b8d921a4476d45078a0e143427f8b428abf157c72982ed1cb125a6007821288f33a8c23c49639e7e111a4acc28104d20aa24abc6692621223e4478b7892a7161401e83f0929f0d2466849498da21eb4ba14933852a31520ddc4fb03765c04499494781f62516020929100e9250e68884ff1a3114062808b8909fe2e02280c5010a1a35f2490c921194524ce29d8933127b24f428595a0927b2e0427e8b7c927315cc2b2861e926f003c948493584d2465a499c539170614e471c8d6a9263123c34787330ed924b61988333069a0b6a495d27907e6003c95d407f80fe0ad2493d5cb2256095483d488faa9e2d8a3abc34b111e4fcc19787870ead19b6336965c9247023c0a6950a8d6f1afc35b83128903043c24d848087033ae416e40af82e21d0c75c838111824b2c0574921aa5e3272283cb450a0e32b2093c507024d05660e381589207165c36548ff80ca3b92478c1710e8651fc2468380918b179c0c748c1812617e412548b782ca5c02453ce97088a17d43b748a583aa4d3c0c648a188be1184157486b81b200aa42bc1670a3e5c02136c1d5036a063405380ad0659049e0ad93a126da2482004c08704d900060008009024d213e996829529b5211e0dd8f4e906b1cdc3b54829906a24321e7c7b1003a0cfc36983ce90031e643c587248ff70c4c49485d28faf16ccb09479d8dfe12ac45089028f0b229c1f24017802e5b923acc0172ad11b6600b96768daf005cb294655802e59b2317c0172ce1186e00b90a68bcf005ca10412b802e04aa2eec0172c4d175600b962a8b57005c9ef457d802e56fa2bdc0172b69025600b80948aef005c7314547802e3bb226cc01728f50f4600b947c8793005c93243bd802e4ca2054c01701510ed600b938c870b005c9b44243802e090a1b4c01712450d9e00b930086cb005c435413f802e04fa0cbc017032d02fe00b80be865b005c931402b802e00aa189c0170af90c460f681e9069e0cb2186c3ff10f90c2e10d90ee80df162c0374301ab62569a172d07904364252159c1b92e6909f60e683d284f30e8ca2e42758da62a82133c3c716c108d63d695ee8467074496c4231818a4f22117c5970b5508261a7918884071a5c8ef41f7806e23020fac58f2d51074e1a89444830b005c13989ab270905662838800818f14d442340b58f4a4f3204fc68f0769009e12982e480470e1caba401d8f624fb200ac1eb003a008c12880150cde186a00ec98d002a0a840118266802b00544f08023003a07a401394c70eb1009e0f49620802b009c4d58273054e13644d580c7046202d400e80df0046027c0ba81ed0ad207a400a80b103fa44dc83d82b3013a164c13a40c7804626ac0f481eb018d02d601389ab04e60944153402789b2008c4d581e903d6009c05a822f018f07f489540b5804e007414e84d9004626ac0f681e903fa44dc1598a1312ed009e4c1801d053a136401189ab0ad207a42b881eb12f608bc4b4912a803b007404f83112e2a0d7401181e9298e054c9b54023804e263405a8649004e008c4d585690aee1364117861f020607aca8a8926816b008c081802700462944082867513e22632013c027013e008c058801d03d609c42fe82a101be07b49b789ab13fe082452883870c5623d44c889c2804f26ac011829d0542031c511862b004e067404f80b103d609c42fe81ed03d202d43d9942513b604e4b108333144a1b3c90640b580460a741508a23013e094406f8175003a1d1c50f81d310ae02d41d940c7935607440ac862b018d056604f802301620a8400e8a79026314840ca40c78792067404f8023016200740f582710bfa07b49b789ab284a031c0ce89ab2b1223a4978827d079207440cf83bd03da07a450489eb06d204e419986cf0bb9031e290935e804704c40118a16804f07b40f4833526ce276c19c82ff137d008e26c81ed03d20e1c011833526ce0cd40f689e2804724f44d58131018e09cc0f580232642218c3f68f6f012e2312011c4d9070e0e2449e89ab02620074063827303d6008c01381fd054a185c13880971ede04b60e687e70c4a4bc443089250eee0f4a013c9ab0186027c00e897b13d626dc30b85212ba627744dc89f28047031c26c8389070e24f4098809f003a15ec0f680270ad2008c2bb81e903d60054a4981590a42117c22183f727961244096836706ca45d48b9916f1f9645c20acc01d0f76027c4ce861725c204b40af8a72825b07b40f49493046a26ac13982a5039a26ac061801d077a07ac30b8271012e05644e587fb03da07a4096834d065505664d580c3013e)))) (q (q (ReplayFast.packedGroup 6 0x98c847416d820617ec14d867502da0b2c2328463020a03dc1518665020e1f044c282511bfe389484f95ed0e721cdc4f2838f07363362712c7c1130a37fc39486e3078654548ca842513e658e46f781b51e0e0cca6ffc729069e088c70345fb82da0b2c3e08251053619944c285f704920ddc9c042cb820605b423284630bf6041415187291c4a1ca433a84c9059624ac93c83f3296227cc0098565084a4ce46ff4e2584463312404d515232917ee0b687c104a20a6c08286750cca041c2fd870f1c4a20243d04e2584a217dc71b824b003208326ffd0b304aa463a165cdff2c720b2a6f7c0531bdd1b9629288350a5905b608386770cca03dc231816d078627743729639108e38944ce46e588ca03dc3328677020e05b44ee84cd09db04e41e186ed17961b943d0811909d938963c8898c82db041c33b8675020a0a6c081846508c605b47124e39841e3b5c1064e25859607ecb1c820f041a16e415a856d12ee006c4e684cd09db06d426184ed091d318e650834918c5381eaeb826304ae42020b6c1070cee199433a80f7020a0a6c712825102da20264048e3682db09447038e390ad6092c0b689a69c73083c71bd36b04c23fca703c2490ad617dc70387a09c4b0a6c08286750cee041c12885fa9bdf226c20c45fb9fd23b046f785fb06f629f2710cd3b1a822dc42868e099a764dd467f4e07849226942b9813b0ddd37be7f48ec11bdd37fe515826314d137be4bb820e9bbf092c2b183f29bb309448d48cdb072e34626dbcdb71a120e5c66c4dc38f761daa6dbc3a3071233a26bec9910d2a0c125b7c39b074e0ea45b74d4f9ad633461fd8d0c998b33fc9dd8d3a995b290c9ee4c8d894640e262aca43066531262528e8e837f06c40df8154971b023c126461d8b2a18725bac5950c3d2da64c192e496c324144584b438f5a1c02570c9910d91297e044845c94833b6486d84231c95222e24f90e489b30f043d0888b14bd03e68e9901f08464762078c0f101f2010426c80a714812a862868b688c3b26d430e4a898e864c32543c59b29761872542c99128a52a0e34993389503014c20e4a7f93221b242b086ee94fb27341064a7b83ae063a4c5c977131529e60d7928094ef290c3d04a75869e1adc3924a73898e1062534ca691f82109c8544a718dc60d3c4334a6f869a4f72536c977042529ae3d089771486084a534d0a1214a10947df4a6786461e82532c4a11389298e4e284a526a92986243852294bf1cf41894a5d8a7a1ba4189433b867634aa52dc573049929662138425241e485424a92108c4715943114a57972a367c8ad8da494ab005c4004a538ad628ea528d125221a109c7f14a4fa0e23ed4213906c949b1a4c525c1152671292652484a109464752524d1cf094a478a523c49f21d9106e3eb841a948b29148858fe10846444a522ca45084e10847ec4a459fae10948824a438dd61b9c1894a41865a071251fc24d0ae60b724cfc7b904e626ac384899f002d28f62fa87a0947715cc3774a398e121c543d04a378e1e1c843d04a338c7e0ef4a0f824c9463114497a4a2f840a37542138f2c94574e7c909903d0842411a1f3d18514560f9c7fe4a2b8842108c8004a298c461ccc189422984524712513c5d50e4928462ba8a1123d1289650e879110cd288e2dc9722845308a49044a1f8cae149250ec6bd14371ee43b54a198f221e1c3924a17831606240e24a1592f64b342914a1394260e8c1d08b96942734941d68b66915b166c4564a11a3e6109c8124a0f83aa226a506d1c705f6438a505c5d506cd05363b08990828f05340a38992941305240a781c4940f264c05c421592ee0852502c089017103fe2f381c481e703fc07981c486770cec65e4a03954e2a9419f8aac9403195427849ff9a060cfc66249fd806e38724fcc37504e127de34a82d893eb0bdc17191b2888f13bc22349f393e642ac12a918c93e7095c1319086888f17d422349f189da0aca4f1c9e3154527be1bd824c902f205c1e949e193c208c24f6c37b049d27ae39b81728ba30f042e887a0838301ec0e049e997922c5c5dc974b1789279e28684ff16e927965dd8c79191a30b463793b9191d278e5e28bb504ea2eea4f0c33d03fa04b24efc1af27c527761e181390389276e75c9342819f077406781c4887710ec39f966f08b927661a6933c8eaf0b1c3ab49d78cce27562ca95988d0b143c34249d18b264fea4e7c185051d230614088c0939b018c02f81c48cfb046c34d8c48890319f42404229845240ba4e5d3db0919271e2c79398938b27144e3911f093e441a4e3c493092a443a4e2d11b2245140628083fa9387023c0e249bf83b24e524dec2fb2ad50da62ca83692bc526ee36188ff0d161a344bf48ffabe21b0a029c05311fd1f5e02987d69247014c49147fb80a61fea336c0530cd9246602989189237014c48d49b980a658d24dbc0532dc526d602996e889d3014c27449b180a65b324d6c0532df526a602996f2934f014c70449a580a654d24d1c0532d4d268602996d2933f014cb46499d80a63ca24cdc0532b251b9602986e49333014c759499580a658424c9c0532a711a4e02986929323014cb17498d80a658524c5c0532499261e0299332930b014cb1f498380a63c0a4bfc053263525ee0298eaa8d2b014c34a497980a6517a08ac053022924a6029892892ef) (ReplayFast.packedGroup 6 0x2e82845cd3f0b8e34f2843d1bb238610848dc5083a44a128c90f507d970a34546bf915b1b0d41ee5c285c7170d187e2cd8761136a187a83ccd6f0b8e35b283bc5612cb136266c48d17074a2e1a83acb851b0e0e9468a50498ae65a92823ccf10b8e33ba821cc0f2073171c6085033a0660bd417190dea067467c17390fe8a93304c6068bbd164215245ef500385ee4fa27fec1ad031917463e085d0813b0bd404e492d827224b230dc0150c353b4ea958bbc96df3b4ca914b1b96de2c6a769c39b1da514be3d8852e8c7b1a441c042cf8e7a0b3a21dc63d087510be348842e819f0f1406749d9827227627f5c7bf2e913f9e01f92ee9daf1a6476b4fe389ba158c22280210aca123a7ecc6130c1a0054189497783f625da7ebc5b90f4136e617d8db8922f00cc48b4fc387be4cda1e4d51d079115ee00a857a9f8330349dd8bea9f73310c0fe8cb89f6f345c68c86a31a193c0e17a82f721e5253e4a78cbb0682348a491c08b124532be1a692be968b32bc781839f074a2d127dac6610ce20aca698cd190a1a2d923d4d5570f5234c27b1cf6304da0d1c68b4f6384da31ea7a7d54b16d9299624b8a6524393cc62b58f2580324baa781cc8307562daa657cb9f1a5a0e746574e7d9a4a0eac5b3469b8d364f9c96b45abaa3a16aa736c11703892f3e5e78cf8859f0b3c1bf4cfd9c3a239495a4c758f821c925a4cb6d06822d225e7d551179d2d6e5ad8c7519060e4466f4c759cfa0e7463a4b5b96d639f45ad4ce9859a0df260bc771106a149239dc73b18d92fee01196e097cf00347928e6d07825ac25f2c38b19d12f8e0958dc297b332e468b8c430fc233fa5e9c08f049d2f3e66d8b6507323462531d35514c648644e24bb18a822ec25dbcb3d18f20e946494bb3822a26c25d8ce31175b14242858b888a7b30045f4833f179d0ed630987bb076a02fc29e4a5d94ba1e82595cbc916562ee2592d1ad176d256e3dd87391b861dbc17e895b26752c6e7da950f17ed27a63dd876e92db3ee45f84951948a0bd4508482997fe4eec5f4454b86922faa232c0910881118e347830487c72f041f18bfc8547137c29142a1866a4eea038c46500e105b60e483d280e301c4150816d05462faa14dc7af0d4e4d8c9b040f3932250c2038c0711ec605b415080f304da2fec03880f304da07747b182a102da2f649dd8139178a0e1c7818be281e703cc0388f6305460a840b681e50536118c5ff8cfd164e308c4bd81c906921ec42e586cf25a9118e14d80711ec60a8c150816d099a4eec19a8f690692525c5f2429b80e207740b682a1002a0a8c14d846312a24a047b48bad27762ecc6118bd5182e172c0fe801d10524ea2079c0711ec60a8c150816d01e63ee47da89e902da0a847db8f630a960d240e883d310b64bc443188cb07f60a6c5928463069a2ec2079c0711ec60a840b680f312da09b61a18349194103ce03881dd1ec605b4150801505460a6c4a8826d25023da49dd8bb3184a2f4c1c68be302ca03cc9ca454b96520e9461340718cea3d8c0b682a1002a0a6c58d807117ce3cc43db81d109923d3c1a18bbb174e2f0c231854b177d3d3e0b682a11ec601c400a8b1b17ce2fee9dd8f3097cf0d6c512407183ba00540388fc317b20d54afe4bd9854205b460693bb06860cf45da4bad97fe2eb45e78bfb264207f47a74b1b9ec605b4150801505463f5c7dc8fb509923f0419e8b1b17922cae1d28b1696372c6c5958bd907164e041638be696370e941c68b1b2d6e2c627e0c1d11f813f5e0ee80711f8625b419a8343067a57f45da4fc386b609b499e496d92da306e6128c1b29ee0fea4b6c39f178a25b45e0407183ba03ec0384c158e72370a5f0d3bb18452c967b182a305360a840b68b2508c62ec4a4b8be0976330545d84f31978a0e745934a259e6228927e0c7b726420fec43188cb16493ee6a5a8c249f6f1ec43d58c269f6b0e7c1ce8b2a964b13ec59288f117c32f8460ad36128ee2caa5e9c3c3056a07f45ea4bb1976230545e993a89f534fa48114f9f8446085c7f54f939f263e66112822320593e4e8e1822720213bb67768225042e45527c7cfd5043243027b7c7b1079927a64f48ca09ec70a8c150816d08ca3d7e60693bf17d53d3e97993a89e7f4bec8094f39a72207e2798c5dd0dbe219a794c6350c6e1adc4004f0783f6083c4bbc2b512ed3bd67778ef49e0703dc4bc4ef5a5ba51cc20b4eeda286086c8e144f38c5e13ca773d02b044e480a772c25f04a6422276dcb6f16760e8c5a34395872a2cea76cc38907422d5a12cd36b2b8656c412c95c69daf0de408b82dc9da70e241d08b389d9b423c12a91769d9745fc12a909a9d8f166c3614477804211da46dc48f179501ce06488da80e3005403880730c353aceb8b83049d5714345b94ea7a036089c8f04ea3858e29ba747c93d1af235ac2828b829d17264436146238ae6188a0b6c66f02d9295e52b8d228dd31ba42de4e87a28a086c8e84e83842e45b265fc3c10389318e65f8c629a8b005400b876a93cf098412b91808dbb1b744f38d4516f1395672a90029d0345dc12b91c49cff095c1308ff89cc7427c12f967a80df013c0374e598ac215b43614e5584a640ba729d17d04a64712727c5f70491392e64e8e2587f631ea02ac3dd00a937fe2fb87a093cb4c8463089548bf7097c84b42cb84c2)) (q (ReplayFast.packedGroup 6 0x276c98489c516664d643e983ab1f1e0bec10c915896033ae496b47d39b422c0462f8da51b46171c3e95309841e29f476b89768e7b0dfc1be873d27ce2712980cb9308d54be66518b3f073231c2979cc65192230b44168abaa5df194c4768905168545468f9821b22a14bb60058fa2a26f42f4819913725d942f681982f5217944de173821b226d4bb610d90c0a17b0b8c10d90bca5d31e443cc879b14b932fe65f82d8a5cb04142384b938eae49743b949db93b653325a7c76d1fd61a6416b4b33972a2e4c5a78b33105a2a524a5c5ed1f1a26dc4a54463a686118c2474e21a2de388296cc09306ee093a969c2c71d461e441bf52c99a26577c5c1526f82724cf2918c5f525d1485617790fc86d70dac30249eb841e25dc39c81fb056a083c1068a7d12ee006400d89ea9db349bc9bc911d0932442a696d2c924624854212922496a3178491644f98caa13e25a4ced92b2e2d924b6cb4906920cf45a843ad875a25b25cfcaf301362e0a1d6cb9f1a5a0eb45b54b9f87460e845cf52d197625be46c1446980e211a295dc2a50cca0a3a635c6751fd10cde19b8ca119060cfc635528fa51e229295cc1e12bf9335605f876a86772c749dd8b26866f0cec19b834519a94ace1968068a55b290c95f52ab8b5e3a2210fcbbd18222aa46048beb043e301a94bccff1a6a2b8c69f8d37043e3222948c4fb1c954a3e05980ab25130cb499e49c38116270a939cbbd18220d145f54bd7802649ca1a0cbd719420d045da4a81a7b613320b9c41d150200640b94db7882e106459bc56b166d0fa66db8be917ba0e34601402987d2007c014527b897213a231ac63512f5306e22a81c494ab4ce48754635802a18d431b8a5497ef306c5fb52719a324eec6c14e559cfe3952932c7c1002a17444cc4bb78be24b6a0a1c143176d37566ea8e030ea237ea88ac5e32459297e0418a5e976f0364ab24a8b951655e454742a7854e2eda523ca4921ca291c8794dffa95a37fc6cd43e9a3a20fa4809436ba55a0fb213ec36b04f937666ec9114a4c71e442de4e81802a13643c8924e9ca7394c1308e80a4a30064b68524da3a2089c809523d852a4b722d5c0b3015616aa91bc993016d48be5be8d0d071633aa916c58d298207e2915d02105f63f4a349c69309112a365468af8a453003c20e5227803617ea910cc1106822f4290ec11305b14866869906b04ba4402909ca43040e4afa7eccfd9055d48464be81df07b30f64310497d83be25f21b3c1eb0be61adc1b3520fad6a0aba906c5af150148061f382571455425684a8fba848b09141475095844e42525ebc34706722f5a8fdc6450ee6036cb0451eb81864dca8f4c9f10389478606c93d2a3bf4dd45f551d993060c4a8ebce012a260a3a3abc6450ead3cc603880ba8eaf036c14742498502418c152875704923cc412347058e0a381a8e4c63d05fd418e1409062a2eb1e843eb86ee8bf700640b989cc8be717cc2fb897285970b2c2fd9174a38f4c6468a51c582260b728ddc37502e51ace15786b3054946d675c924f0a491ace07b828e8d5b1acc2ac86aca3670a6496e51a9ae2a0aba8cac59b12721b228c9c087231f0a14a9b470584461ca21b3c7110e0a0d9c4c88902a31b0efc1e282a4a317180432951898f86460a8c2d01104c2407a8c1c7c1055d45fe08982daa2fb19d415751779d724b6a8bad08f04c6471273ec9a305ba1594ab64cf59722347c1c58cf499e755f468c439f870e0e7c6794b798c4e39f463e42a796f234241d58b62854b0a9403882a6a1471b8c851517384be42e28b8d59b2411428e1de90a2a2df350467f83a516e1341668385c71a09455e6798d1907162e2279dcd3b07f633fa5acd15716b23cec6924b79873e0e745bc514fa29e10728b0d1611a8d458e6be8eb2a2c30fec680515bad264514a654cdd892e47aa011c02304ce33728abd4d116b1454e6898ced071a360a89eca570b8e33ea884d6970b8e20644848b429cc754547314b318c5618a459850a3a27a0d9a457c8af18f62cfc1d28ca28487044c12148af915e34641d58b64915f0e744574b2397de0e94591506da212428c0c0906ca213060c0be9108a29f1d143eb514b8ec21d6c53b4ffd836a3ff28a2c5650701450e2f68dc8a28318bc27c4e6d85ea2cb2532c561272d298e16d95251331044e0898e6c938b298c4e284a314c944fe3cd878f0e4944f610381c2a277323c9dd8c78a2733c4c2b996bca26b138429249f193e22eca899c5c92b0d44c6aa68691197f045c0898cbf05ad44be65085cb0b8e3242845d5b3211544b62f88444a2571ee4392508385e236f2770d2b91dc2420a894c0170a4d28f6a9289908be317c451e5123994e0fec63e511f8be217d451b511b994e32a4b168c7ca2272614536510d802a0d9a883c3ad0742321a543c767150d24462b0891093df17dc4f75105a13e15e244ec5cb0b9234ba240d0ff241647fc8f7890f113a1202770d2b91dc2128492250df8f72289a86dd09f16e9433622894a7215d43263dc876c94ef0f0c53b50c7aa7e110c220873f147142ae0f2956ca153184452190a783ca26a274cc3751d320b72375c6eb27a94286952944d1795427e2b585630bad426e285850916f1425e0b28bd299b3119c22e8b9782ee5a04a6d4a5394a61e825b3c3a519b12d665ac8b97071a2d9a846c5c90b96) (q (ReplayFast.packedGroup 6 0x2a8601181530dd215342a8935129e209bc00a875b0d721d644bb8195242e2dc2374d351099a0d5c1a6815129e2166c00a826f0ece1ae43b08aa12156119c0ca8759052627ac244c4110dd111de244933908ee515a629d21713660ecc42a880f1c322cb481d821922b92a8600a826b0eb61ae43b08aa118a325dc3ac4c3f9d1e3fba49ec93d26d5306e9798ca083af20b463241459b92306a011c14503ae008c148829306be0af626584708047008c2a682bc986714b42c8cdbf0b850af661982bd004609bcaaa82ac857b4d440a281d70046054c135826f0c220af42c88c330eca1d7c9a884fb066a0d7c38795a313520acc1e082b5145e170c5ad83fb1f710af6011876502a24d440a281d709f6054c1358335057a30ce14e8470857b458489d90e1124230cc15e9308828b008c2a68145052611c20a2d35103ae008c0a9826b04de0cd42a68471053a041c0a2835509990516714854d08e20f0c0a286ed1d5e36fc30889a92b462f2c490859121c244ea61cc2f505ee443a0ebc35703ad193e7f6821b207516b62d689a887cb1eb42e387010c9e242c31588ab18a230e41f28c5283af30fc011854d03ae11c261fd351187e008c0a9833509f6005413585fd0a9a5294292847122c21d9462f8eb90526041c4f5936b19ea0fec8998d2083af09bc0eb9465002a555486e876503ca317c0dc916298bf0f0c30c90a8987f0d6c61f4aa195420ab22c8ca691a5a0f9c5088a450a9a11c42c8807901be0272108d25d042229da61fcc3f02a609ac1378305069a07544ed94651d6656e4b648c5e98d3317cadc4c3f80465294011815304d61864308875f0eca30fc15683c5069a0c144ed95b918be260c9884c5f844e3b6261fc0150526079453b8151060a27ac4ed8c33ab72086486146278c4e448a5f2c699249d2e4668984fd1a210de60e2837922fd2df639b96fe95af4d6456b906d084e4484599c17d2169295e1378194804709bc0ca8022927b0b8c17b900f044e46da236c2270fa50b3682e82271279008e9a88a5708da008c0a9826f059a0efc1ea829d07ae0a44265835116664c2490b4a7385aa26e416b811308b65492166ca5708da008c0a982cd14e62de42658e7126d529ce00a826b0c321ef43b687910f261e5c39980bf0e72266472285bd00362d3c5394b73898a10625a7c461168b1d5c15642cd968a054c52b846d00462d3c1e082cd069a15442a9826b04de2dcc5be82ac969f0d342a8815316b22d3c15683c516b20d349b589111bca39f25bec91108d62e4c3ab915b0032373a5b9c2932612485c5be4b4f85262444107936a968b295c011826b0c221ef43b687370f2e154c1a693870042044c22280f726020ab2580cc3f16023fbc5be8a4f8302060c5274b019a9234045b9862b1d192b5e81591ed084e480a52bc46d060a438464b42c5a0a6402c8158fff058a412a4dbd60f136d11b61358a5708da24844e24a5780460c1487093511dc2132c89749b7a4361254912494b97ca342249ed245243e126491d47d3ab9240dc24a903e8d2f2e4c15644f5a53213d2313ccab09fe32921bfd6051a4a0e1c67b437d993613f464e42d3851e0ab20c9cd711a1a0e34675416b9d724d0c1be402384d609bc0118195138a11b449090e102d632742858b3e82d709ac01189c508da2484870826f032a064c0a9833505a638940b5437d86fe0df434b93e682d705ac5a2446d869a1f4c18242d3ad7643f20b5c14b0c3218440b58721219213243c987970e6e1a4a0b5c16b13b605be182835e82d700541a68a4312424dbc1998b5b25fe3b9a011c19302a609ac13785fd066a008c0b782d3069a052c0ca8047060a276c0b582930c4e083c106856d00360e046b5846d127a4eecac385c71a45189e00a83cf1ad624f466843cf8e6e4a349c584f10c5e06dcb77806882d709ac011833503260b4c1a6830513b609bc0ca814b02a205bc15683c5154207ec92e8287134e3b5c3b68789098605ac4db96931df60f3c9dd8ad71a42348c68e81cf0b8e559a1e7cd1f1b3e33d46ce8ccf0b8e0f3a236d3bb1a410b4e0b7802305be064c0a9826f04a20cd41a6819519f6295cb058e3105a63fbc92e953c87a353b498442d3a27a38c4a14921e82df0d6c011416b855a2e4c23640cd9c623fba011c19302a609ac137833516020d7c02380230c4e4384738935112420cd4313819502a204e400a936b1fde2d3c0b7893d1d724a340b584f105b6252c06682ac82df347c1ce8b90819b0f0c16982d107a22d6c4d3893d02de13c431796ef01992d3e39c8737127a2d6a011c195066a295c0118c7d194e32acba58b40804706548708e7126a2008a580c19302a609ac13783350e421c8c0a88355032a446c8708b010eda1e4c3cb873913712c068708023057a4c241448287022627da550c75708d9189e63e93bb194d008e9b58fef00462d143138eb9154234920c9c35703251f4e4ed89c48e7b4b741078a7d250e16e40da81b713e2130a0c9c5fd053a0a443e9835118665ad41eb83d502a60054135826f032a2714965873d032618643b689eb0f221e4c05f87372dfe12dc2ed85bc8327582c0c947d3ad6a0a441eb829d07aa054c135826f06a20efc3e98b4f21c124865809342832724441078fef26d64be40c98167124130ce6348ca7186632a455f81fd0f663f123e9c19521c2) (ReplayFast.packedGroup 6 0x2ef46178c6703fa249a425cb15163e2c9c59487e116311ece5d78c0f164230445e88bdf181618ac3d986d30722212a294d6df015e14a258ecbdb07222c72120c2410126368a0a0ceb1051e1d5c0a0406f942201ba698d07d24e23d7c1d693bb1a62561c8e38bea9ebf48243008f5e91f7099447d46b1a17248fc91186b1248d387687f91ef2416467c8ff8111189123ee47d8f49007221cc3f28e1d014205f488c48fba216486c47d922480df48248f7902d00de47ca5e1c11313f23c624b1c11912c5299610789eb14c90e3e1c78394977f2eec5df8bc3176a3a845d34963812213ac4b14d53878627740898d52a16b42f48a350a9935a06440dc816122fe0d3416e4d53811e46ea39fcd53216913c6a3f932d049a1cfc2784d53a486070491a4d2f974e2ed45e287e11775227669793bb113934162e2961a92d301c483b896924ed33de9b58ee720c63414949889d292a427467b8b1c9a0b34bca4a909d19ee2c9a44ec89d1a0934be6a990a91a5d354e2e585c71aa543f673190631c6d4376038859d23ad330685d8cc1248d43166048c1117f2303cafa8c04a187438489790aaa17b085c8b450aba3f248240e0909ca15317246aa47498c961d2208ec1bd023a1472836c31f12f514ee29d94a1092133ce966831f2d010e7e1cf8cf2a0bb2b4c1fd8af2a0a73fcc180825b26d533563b5926319a941361828d4504e1412e48792c10c053b6e8838edaa08341dc377861ea07f0f0c191861e93ef1a8cab745098a12448a317c62f13ed31062918dbf188212dca734ba586ae0aba49ec09b174924beadc892f1db1141e7f789b326d624f42838183168d2ce67f789b326d624f40c18b39162e0e5c5a34bef97de4a4c60c5037936e3d7a544ca89063e4b3281ac49723993f167e28c429b2714c429a85371b25403e31d95ba98a31d843ad86110b3632b4956869118a1402e10583c89d5f3abc6415009839a51e40724fd7841e4a1c3a28fd69fff1e842de8654994730cc0ca4509993a325c2848ca29fdb175463a4fdb9faa3f3611390fe9f1f431410c8fda9d3319bc6d64e7d8446089482d42f19cfa0bb41784d7ba1fa0b9c8ce4a75a9e25a1c3898707136913f66c084fd1af50c461888a74946707ac5194d499d2a3522667c1e9199d35160478e988383098c0e043a9875246b2146c05f05191226320848899c717e496c4c1b8cea4d425f3c26f009909160698244888f02442234b91877e2f9a53fc78914fd252629a89488ffb071c3fe4a758dc629d2519ca332a6d26ee2cb89ba914f02244534b538f723512512c01514492d065c88d0c96475b5c0aa43a1968231f41d08c1a9427284c59147dd9e9e060c0c09068874f01e4a5b87dd04710e3e1d38b6f071e2d4a286cbc9162e14345e243a987360e3c1d48ce29e9f438c8e0817f211d3d1692991d49d9b18845a4cf43055d26de5a4951e88db097c76642cd859a11b44db4eef979a4eec5ea4bc197822ee45e296b9162d3b9616c82d7022e4cc21cacb6f18da0e545dc49978f7a146c4cb4ecb81362ef21bec37d192d36c67728eca9a5f36c49dd8d2e85e30bc49034eb9994631ec1c68c70941b39147818a0c9d671e249744eaf839e2ae23acc6110c32484c3ac4e8d839e540a73ed2552381391617782ed05e2440a712c45324f51f4e3e9905c9bcb06dc32b4dc982260b526d6d3d100452a865508ca09b4f36b423a8da6919f016c46746e9a4ba1dcc374428d851a08323e5c5510f95368eaac845c96cf128c5b34da1897612e48f44d9fa1ea0bec8f8462f87820b5227cc62f09f13676061895c9a93005470b86d69a4b11849534d2388424022690d041209a108481a4d1fa3e247d421190309a3b58e45084d098eb61d844ca4cfba56600aa67bc17f030643fa37ec7af0df933d65b88d350a0a34e2668c0ab016600aa667c75b0ec21ae46284ca786364a82652ca3d0d9131be6378c7907162cf2629d1fd23d9306e63e9293194d2fee5bc826702d627125b3c49f21e92d560db81af03192c069498d00945f1714977494b8786105c77a898d1dde10642b6806106f10c7618e831f06f20acc0e2486b90d628ba447c88f12962c045b34b4f877e0f041334b0186c20e644474aa1aa863d3a517c2f7135f418410c916c90d70bdc39dc22704363fd2313c21b1f99099e31394af04ce2fea374d2dd041a4a1c02f845c8c4f099c39d94ae8aaf5194759451d81aa21aa26dcc7b16ca0e4466d4477870e2d52225c78b08950f9608989a2879f1e2428e402789b60d7a011c0230e36009a04ec627194d009e0118c650b363bfc0a9801504de094455085db004e1b1c36487470c2215b404e8ccf077e0f1c148814d2b4628441a8820f148a0bd4629409d8046166c4d7802786ae008c55086e9069a15442cd8eff02a60cd40a584c729e231941378195008e176c00a826b0bfa1d6c35c936f0eb225dc5a7846b08ee037c14983cf004e26345178f4519de33c458086d307c9009e2ed8a1114d20f9c522807902fa027484685570b26009c8d346e98dd2008a550c0230b362a8436496c90ada1b1c3088eff02a600546528ccf053a0a441a88c1b041e42f49b54ccf8d16166c1af914b02720ccc14482ad08c25492652c0230b362a844d7c6c90d1e1a2c36387610eb6184477f8015284e11c40a58211053a26ba632c76729e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb843e187b90d6657a4b6b42e183ba567450c880102aa04dc8c680f722260a3c1ec40cf83ba567403896b502aa04dc09a934f2bfa138450d838316360b541708e63019d13863c98a1924b61aca256c5610abd1206277912c879f1cdca2b433ba286518a14dc53d1051033e58d8bc50a1a4dd45dc40af815e132c263918d0296077407b8551134e033c047918f05360d4414b89a504960dec529429ba31a03dc4d380cf011e02bc2a6855100e20a6c2688621234a0dec2cd876c853702bc26384cb00e24d44230829b069a43f4862429ba31a02bc26580f70a9a269c0678071127e0e049a881dd06be1a6c01394170d8e2c6c03880df2185033e057854d0aa203dc26584c708c246340ee8071019e0d5c1a88297164e0a6c4f7893927a2292c87090b88537132c263829b1ebe1b1a14dce6321c22efa067d18d01ee269c057854d0aa201c426584c703ba033c49c862120ee4f4414d834d03ca410435989970eda084c39c92268537188449c8e0d08961db485e87391d79033e05784c7099601c42308eda815f46340a581dd00e202bc1a68357054a03dc067829b06ea0cec182859b1c010cee0ee918d015e0d341ab80f702960a94067829b06ea023c142906304e626ac60d835b00e20cec18284cd13663fcc1e787cb0a4e3a2cb408794879f0b7c3a386c10ec61d7452e85df27890eb635888fb217642cc8528b1920e101be03784b71c390dd6047811306ea28fa19dc0af06ae0a6c1a6906318360cd487e921706750e06996831582e205da14dc29b03ba02bc07b834d06b64634038831518ca0c14292893902260e0218ac29b09f602bc1ab82a503ba306c07b834d05be463419a8e632b9a0c541d0ce6309f609ccb3c95d917a2497418089b3123a3fca18ac30513b6044c63483f3228a149214dc0af05360d5c1528273135603dc1a6835b231a077403883a1062a0bf47ad87610eb6166c0f2957726de1acc3d0904114da3acc6d0801b2cc617ea18acc1b06ae0d341ad8335060a276c03884cd20860c5425693d109023b845098bf687430d5c1528273135603dc1a6835b231a07740388db107420bf47ad87610eb6166c0f295770d6641044bb8e8f1b42598450043a19b6203dc1a6918d03ba01c4182811312720e04747431580e207941e786b324ba509a14dc14b015e0d5c15280cf18360d341ad833500e2398c14d82fd062a34c481c907c862b398c9b790368537398c77782a504e60b7c8c683050ee20ac476b87cb17ee5c640fd82890f421b3c18a904319ee211466083ad0e96232c3a98542815f46340a581dd00e20e841a8835d052e1a342948a87053602bc731429ba31a0e841eb80710a521a341ae86c70eba2da40ee829706a2299427d8015066a03dc37389a7053659e42668525008e050c27084e522810a6e363875d220628f436495450f4229fc25e89512086212c6008bfd05362ffa294c68d07420a5c1a8918d0296077429480af934a02bc292452981ee1a341d083d7052e0d440ee8529294a211c87089eb124d14a627d829706ba0d448c681dd00e2398c37390e10a523722373cca1162e2f1c5d38bc50b8e5d4a346c3a107ae0a5c1ae86e70d8e27bc3b787391c9e1b9c1d0835d0d8e0f5c14b89ef0ede1a341a88ee50f6527be03891948f671b1c9b780710ede398c39b87b317791b9e1d083d7052e0d741a8918d03ba1b9c39e84cc8dcf0e8414b8351231a052c0ee86e7134a02bc7f580f71836269c59585068dcf0e8407b8c1b0dce211c8708259242e2c5a423c35103ba01c449c8cbe8dcf306c1d0829706ba0d4473192171095139e6978ca08743052c15280cf183601c41d086e706aa574438d870f231a0cd451b8ed709ce43842938bc1135243f2373c3a1054a052c06780f7231a0d7c37386c70ec61d744f889ef050a211c26649f18512299a4f7c1dd27f2044c8da8f188dcf0d7c1d0814b054a033c0ee80f7231a01c4373893f12d2524c2664969811e0dd452d917e8dcf0d7c152918d066a1b9c7388289064643845e08e6313525292373c0710eae38a21d0c14b054a033c0ee80f700e20e8438d86c706be25a449f869b004e1b9c706941692d30e8438d835f0d8e0a9460d833500e225a473889ef207e398a4f7d04320662f024b4c75708cd0e860a582a5019e463459c83a1050a023c4f78a3687432ce41aa87210e1e052c15280cf03ba306c07b918d066a25a48878289146e27c476b89c521c20e845e0496996720d540a582a5019e306c07b918d066a2fbc1448969146e398c76b90e117812fbe86e8771220d2ce60a582a5019e077460d80f700e20d7c5f78285127e1a6c0138789079e141c6798b388d37023c6a9869b09e12fbe03883351836052c15280cf06be2fbc07b82a5066a443c73890e1225e2f0477083a0a21f0a3c225910796364daa5f7c2a5099a4f443b88b1b0f962fbc7318285127e211a5f7d04317de2fdca62920aa207167c3638763194942f64cb876d21c25bfc85cc9c5192d3d7e2638b290ede269c39a873917a63b6e73190c498171a447724b2782262c9a037c07101be22740374bdb80e20a943b98e2897a329a41f3891d14552d8eaae8b6296570dd46e44b298f1e50ea58dcb1b1db62caa1ecc1dd00e20f641524b27a43a54943174b1f842e457258cc10f18912c561f3825514d11ece3d98c0c924f) (ReplayFast.packedGroup 6 0x9240a1861a80df139c0388335052e0d5c04981950a9a227427d8b550b8607749ca89d900de53341ba8ed91cc65732037c093052e0d5c27382a5032a1534651874700e238a419a889d099a2d542e189d905be077406f806f0ae20e045ed84b71db20eb22b8c54d09f62e4c4d0864089cf024c5aa85c3032a0a5c149816f0ae2139a2ebc5650aad15c62a6809319460794266807105fa0f6413884bd19b1139e049816f05260774a3285c3052e27648264297812606542a684cd03ba01c4714857106a20a7414b83d70e7a050c30d85d70bf6139a2ebd3d1008d139e04985c302c6059412381dd00e229cc0ca854d1cc643842734571812606542a68ca300e238a426685c302ca13ec5aa833503ba037c1af86ed0ae2175caa0889d17b60f644d484b70c820fcca58856523fe48cc91f90b322fe27d40e045d786be024c0ca854d194601c471484cd0b860cd40ee829302de175c04985c3032a153426685710dda01c4714816509f60774a328b552a36117496e84b7125a15941f980712116190676c8d4e8bf759e4023457182ce058492b8a310ae6236a122c2731356070c12286b68a170cac37593dc89032e3414744778fae1072208d07920f6047c897424198de2d8c1ce847681ef088c3e940a98e261c1c4da836514ea19043ad891a812701c40498293053a120426580a9198a312c67f8d351a7a2dc47108d3b0c560d0c19e850b1dd6322466185bf14e102a608280a903ba57f407b41bf844a088c81d40f783ba024c054810505260a7407b8481048206fa15fc4f904e106fe0df84cb099209440ee807126e24d3c09a8a7d1fd20afc9068717060e32fc520841118ce0cf463d452988ba141e04885fb05650906a6a8240890302a40ee81052bfa01c42ed80930526041405481dd04810b0e1618343067232ea208cf3f14aa104489d8f030ae110465208dbc84833fa40df934f14f90336390870f08ba28dc0488480815301c405484cb08ce1044049815301ee05bc081829306b61c6c1aa87210e1e1c8c264814b03ba09c406682410a0e07143cf94e308b9141e13881b9165613e43c992872a921dacb40852d0a0d0336038846703ba3ac422b84f9038a1e5c3b59555019a2d3c5c88b671e6913e604782b30bee27b2208c09302a603dc0b78103052602a41ad83550e46132c0ee827124f20fcc71c80110ac615941278cbf2d02149461f40a9820601c405496790bb6052c0ee841109f2131c230908b0d3603dc2a681c51f2a08142508e7289f302a40498293053a01c4b3c802304e207740a984cd0822176c0a5833501ee27740e2878f0f3e1e5c7a894e319b23c1c25b889d0cae37dc2928e8f18511046049829d052601c4054967900461a7c2ed8153066a077406f81b70372104426384610aa2153404f82710c16422c34d970f0a520b7c39f84f922de41d46c48a4f166254b227cc76f0bee13e2294c1b90d8e32943b7856309f31ce45e9441182a6024c14e829300e202a4b3c8023066a0774266801508ce011c138808f0bae0b7c1a682fd172e1ba42948411028600ac0b48bce88232e5c16f807108ce13340db96790bb6037cad481e519b212f425b841108260f6427c8e8f21161cfa2ebc271011e06dc1af84ad0bae524c5cb92dd25d611745e5801b2a921a3c8d045d783722f0a294c0710bb6037c44e90aa815302a40a980f7134e0ad403885db05c201c484542e1843237da054c09302de02a2037c0710bb62274037416f80e236b2054c093052606dc0ee81b902de044c04980a9069a351432840a985c21184170816f01260a7473881b703ba06e408981ed02a613340a180a913f20b6c2b98bd304e10b860b78093036e07740dc81130a5206e403881030aa227e4531416f812601c46d6816f05c201c40498293053a118426683050bb60cd41af949325ba2f2c44e8ed1226a3b8464b416f85c2024c93c83f305260a74230800f0ac21334975949302dd0b8603884670a9a131c17085db21163b8434d42e180e206dc0ee8467098e15342a88093053a0a4c0dc927907e652c400780130ac20b8497583050bb6009c9a985d721163b422ebc5db225e535c92045719602351a246c48d060515a62b885690bad1ace865916509364572049c10501251ac625692ea8127040c049437b86f60aca1ecc7630eba0aca1bdc37b1bfd033e2508cdc815f0d7c92e83d8812b2cf45dd8c79191e4dfc645409380e2033c04984cb0bb5024e067809503d603dc05781dd00e205549a781bf2b3a04ec90694d508ce011c2be80932d6a550422e469b9a6a356c6b68d672bea35ba2afd1cf0d3a43b2166c2811fd1033e04a80af03ba57f48318fe8812b01c404a84cb0bb6025405782cd231a59e42658461098e01c4067859b1eb624e483b86c92082349435881e72bba157a166c0950a9a132c23084c701ee0774038918d0d364f4449c90771496349435882cd1a691ac658a90c48d37132c23080af098e01c4067c7052189025603880cf012a1c5c2ed443d9762303204ac0cf015e07740aa9679008e00542be80950a5210f474785250d1b39f475345fb89de11122afd59f1f2514f6b5a82a48a5301c423345278e52421421388088a1b4f6cb1084cc89c30d0c19c8bcc87b301c47a181e50d650b8652595251505033e0578307015e01c406790db03ba56740aa80711002)) (q (ReplayFast.packedGroup 6 0x455c4db80150d7a132c96489cb143a457c8648cef0bfa13ec30c86110baa273c2df89e127562b4a4f0cc5f214e0f147dc82b4939f186435e912b07e6008a4e5c5e522ae1cdc68884c91a1e2d940e58cdb171e48ba4ddc9bb06f5271e06188ad8f5e22b24ddd2c90f5e01c456989b716ca072c14a8c43018633fc456c06d1ced1c7e0378ad28bcb1794aa98b648bcb0e947ce44cfa56e20443f1880b10ea00dc2f0807b086e4f1405184cf0bc9188e3b388ad0c461c7c2f494e90b36246c2f58a28934b0d84a6d496b894a271a49fc4b72671208633a87210bb5002602080088fbf01e441087df11c2376c05183991e0123fe0488a08918b165c38b81e52ce921f6896802113611fce3d0891b2866065a328d3c1138118ce39a93e08b5716ac92c83308a434f44b3c85208a770ef4aa44521a7d609c425a951b01e601bc2e184710f760a5427c42d384d20b4a25ac7892e19118633a844f81e60dee0378470843f320c6368eaf19022e3c63f420b81e611c20f2c7630eba26448ec419d9872367a079c4cb11fe14840798770826300a469a40f381e614842a9819d11fe06549a38b2913264ac499e40f3833a04c415285210aa61184038819d118a04c44dd845f0f7a0efc3328195126e079478c84ad25d6131c1a880f283cb1ef4af040f381e644dc0f28c88833b1d1c29087bd0aa623fc230807108be04c4b3c825125c2549c14f8191036e065405980150bce1dbc9a394170cea26ec594820b0c9214ec227837b043e1fcc47086070d3e131c0ce8ef514de4aa4515929686f726441bd444f9ac62bdc69f8c590c6627840368ccd275a12d210fc7bd0aa61184038845f026223fca93829f0a424d1c5949417032206dc3b78195016619d40ba9679002a179c4dd820b0a761a7c263819d14de3bd49549297148a254401d821e833b54a449f85cb2af61bfcafc819d03362404578844f15d914ee5698d0b1886345c67f806d0b9621f432883fd12d5082e4c8917f07ca1b0417e80bf04160cc21bdcda10a75087e0928121021a043c6f884a1236104c6230829508c218ec038845f2afe0f1432488ff0aa61ef429089a50d3e59e4462813105be076c0ca93470322505c4988993140e06dc1bd92b1005a0a3c33a963909864cf419a893f14560f9c9009114826311840388131128a2694b3c869f0c76117cabf88ff0aa61ef429086750322505c0db837b051e58e47b184c7127e480410f48c5802a004c00d82c1118926ee47f87bd0a42503a230c52108c206524d4c3f324f21584914493f99fe2b8c69b956f1a7d05060a0877288c324fc00a88ff0aa61ef429093eb134a26a423092e12a4e02cc9a381910ede505c4538991036e05940b085e70e6a117420a841300ce528c00b80bf2dfe1b042cb892d02aa42a44dd908b206526ee6508c89193631c464f8c67192e326423a85c50f0a486c250911c935323fc2908b2888c3148447f95a5127e076c3de88a70aa606440db845d282e0dec23084c70281118649f84610551269647f85210ee116662cc9282934314d42998d72927f24fc235498b939e0aa24b5cda1098524fe29081030329249e02080fd130d222e5249517111643ca47fc66f0a420654081846b11f714840ca826f0aa614840c881b7032a118422f88fb20ee112c49b845d098e107247dc5530a4217b492b819091b702b40e248bb91760fc230fd7150fa5112e3cc879f0896187cad2489da96e2394780484ba5ee11940c748478a3e1cdc3df876c8fd72a8c0368bba8faf0f5465f47d380de20e23d9d147044a42d23cac06f05511d2e0e7925e890306dc0b28480863b0c7465f473f8aca1584733414d8f76165c3ad860d0cb605348ec43e187c225aa394d1bd237e47047e591b88e4301bc15e44698cce2dd2233c46908cd1c1603782ae8dd734144e0425993664dac12c826528b63fca373d26d174d1b962f1823a836700e40d994068d37419c12b90728caf3d547a546519886342c1868d0e8c83165c47f46098fd603a22fdc59514164c422fbc49313a10c7e3d0831f1371175e3aa8608830b09341258185135915f62a684691c5115c608184708ad31c5c4dd44e79396276a03ac013003601d2268c617004512ee02b80dc89131dcc22e81b7035e06f4b45898a875b19bc1d6411d836e04721d6ce9917490e862448654872b0c8c107438f8fa62964b0643818cde008a19dd25d0dd249ec26142bf8b9236d214bc24b048e17dc93042938bee092a0f2cc67192a32647508c2e83bb1dfc98e416f8ef65442078cbe117e902c62a689c4815f2dbc1c78b1d072902b625d8a4a814f546c66a40938a9a1b92037c06f03720f141df80930b8602c4152406f80de024c05780a7015a0054078857c80df01bc0389350815f041405741438bb6427c2b48595145a44142ea89a8815f01c403785db01261c8c452406f820a040c037809300e202bc45281950b865ad4152816502ce058c390870f06aa132c6518e29225a55045c98a370e6a2e32057c09300de170c452816f0e361c8438782930996328ca8d82be80df024c0ee806f269e56742a68a7a80df0a5c04989d90286170c0b181950a9a2d541ab81dd272a01c465181e509ce01bc26880af0675050e04981dd07e659e42eb406f81260a5c1ab84e7054a01c40ca8e290a9a13344ec82df066a077403783a1008e) (q (ReplayFast.packedGroup 6 0x1c6c01f82b503f61e6c1df802700de0b7ca7a8649044237ec5a88de68def054c5708ec083631a4403a82dc80ff00341288ae1040a0f041e2847b29b606c403f8fa51f6237ec7998427200501fe37b807f056a0bdc10c8e028def081459693e9101a238437b8f79084e379a37bc2b51f0208646ea41b1840a287c0a98ae1141a06c47b58fab1e5a06e63a893c483632834570913f012e1e3c3cb876b060e06c46508ef10dee3cd20d8c3c1036206e41df818d060e099a50fc251143d2b861e283bf00de526a50fcfb1269a39e21ecc54d0afa115c22c8a1f2daa133475883d90e2e1c6c3908c6b1d82282250fc54d129212dc2be8457097a0f6450f84592cf2283c2e1809700190f661ec8dbe95a71e642a6857d08ae509a567c54d099a15f4390863912352b2e3ae876312ed2a1e2cd838512351ed625b8e9c86170c2c85f416d8f6a05b250eca1d0419196e03c865a94ff3c9c4a48f1e91cb09942f0807b260a23947d143af894a0eba53dca7b030205fc84e4a7b9666480a539c1cd0da62782538c06d2b7129be0e494be94cf0584275940d24ad0ebe2c7810d0cfe0eba532c5ed1b9521f626e958110f9298e082929f219906ee1ee81ba94b7054c7ea4a598bfa295690c825b04ca419a190c32114f920bea0a882e94a7284469682f91489292e2b68775042522ce02188b2936b0c4c05f89b50edd2926473928487ef3f8c1fb8011002644e2520c10300c5153e2a787630a5928fe33284708a7712844a941eb83d614ea51ec58b2569050606d814086f31e5c1bc4a2d8f7a28b2004c0fd001128de02f8e3282d305a46744a3183a201bc7464243878a090a1e1c3c3214508460f48210945f49ec541436b8b160daa34cc59f15c10de634c8378873f0e7c75c4a2d8e6e2b2a514c61706d9092e4e1824a8557079c1554a27892a3f723eec7dd1e9e424c0be90ec943b0d4c15244ff9a8213fc69c4a1585222c82509c3590559282e1349392940328043d787b11a0528066aa87b71a0d27d69688e3093e3313c6b68d71180e3ebc67549ef93de1ed43d58d8693df34543d38d1893db0a7ca9449eb9d0a13742b996cb091e3bdc08a49cb80de37824a4c4510af923664a48fe5044e449c46c9351044643ca4ddc451215d1e7e137879e91f71884235847111f64c92105cbe7041618824dbc4c91d61262e2c3887511be172495a48d991b225241138fe492932084893822502a643ca488c089002a01046a4832d142d236633a91269167016c95148b185320d44a48438b87160a92454c04114091e7e33786210206082c5f3478b8bda137478995810042123c4d885650eca19aca6543a1874229722d6c5952a8e174c2d6891080c707ec15a8e9500be018c50b47858d1e02b23acc1e708e118fe31f8f4523c518fe31f91db0932473a31fd253092a4732319c63f0c651cc603782ac8c831c5c320471d8de63084b8e878b13151bce95d82ae8cb700e4379414d8b36053468444db8b2a57a426d85d28c3b1e7c3c587990cb6187236fc06f08d5194e6cd8b8d03190ea66b88d6919d6332446c8d66872f0ea41cb8c8717920e2463b43978e8e2c941cb83a318d9191e0b283c1130e01049ca45f3842e0894359436784d20a0c15240d5899605941e0806f08e2119c06a80d1134d03561e081650996119c2f98a0901aa0d9c95885c28be7132c037847118d64cf409b84cb08ce01bc238863903aa57f410987c10dbe2854a2345e598ea0aba26dc71d0e161872258d6a1271d12ae1128e8686cf07540b2818d078201bc00a916701660cb44c3933c850b19d42f9836708ae0a14323431d8d2a0c72253cf1914190e563c8878912ee0e521c5c97d0551039e26d80df0ca60e2c073834d19661cc40378ad3139633c42f2915719fe09d4689836d0eb248ba073c0e7060e136a073c73101be194c1c589cb19e217948ab869f245e25241c5806f15a6071c263836d19fe343c68886d108ea141492488b1116622a44518625096212cc25584a7034a05f421180e68eb3344428287850eb1252606f8653071626ea3acc4c71a1d1cc600a89b70bca455c26d80df0ca60e2c30b8cef0e62272c67887ad129201bc56986110c3217f43ba92ad0eb207ec7e24949936e17948ab80df0ca60e2c4e5861719de33fc67885fd19661b4ca948a2e8ca7136c2f29157136e00544f58cf10d7a1ee41ad89490c32184432985bf144d25263dc86bd2ba620d426585248ca72524677806f159e27ac6788cdb0f6a17f432988f31196132c4f649eb8de225248238cdb0692336c0378acf129233bcb0d89c093c31ec41a492d49293336c2f2915709b626dc30b894919e201bc5678295187a0d24061895d00da33924a4c35b11eb27ac512477f83020fea398cdad136d037e06f82bd80de2a4a06fcb6513de33bc06f8cf113c22e0c3bf85e522ae0af41b68b8116ae1cc41db84c712922dfa15ecb6513de33bc06f8cf10efe07342fe834911e9037e4f780df057927be5b284db0bca455c4db861713de2e1c35e8a1b2ba627ac50c84fb0a9a0cd41fd92c893df26dc5b28295165e030c1a4895d00da2dc24f6d46d259127ae00a86bd17c51dfe378877f0f6a192482383490e0231844e049e1aeaa33c226dc4db13c22d5c1c38b3e93c30e2c1ce8c70939f1cd4a0949bb939626ec67849cb96ca336c1c88c7b0bca) (ReplayFast.packedGroup 6 0x27ae00689ea950700348e24785801a1e12142c00d05091e2e006878a874300341d04911801a244226dc00d09b50536006814c8b5b00342d648ff801a23fa4e1c00d13851fce00687f283cb00340f24927801a249a311c00d0c45231600688c48bf700342fd4569801a15a218fc00d063d11de0068476863b003418e433b801a0cea244c00d0911033600680cc828700340a140a9801a02a21bac00d06e925a60068968815b00340564a7d801a372253ac00d14e929b60068ffe94d700347eb4a5d801a368252dc00d1c49296600692368e7b003439e43e5801a0f92517c00d145d05160068144949b00349324693801a1a4a51cc00d176d05ce0068172942f003450b4a07801a281a34cc00d0d3128ce006914e941f00348ba4a09801a2a0a4f0c00d22fd2736006912c8227003408949bb801a447a2f8c00d0be126e6006910c9363003486349a7801a444a4d1c00d17650ed600683b49337003452e4999801a3a2a4cac00d1af9264e0068dee93230034542498d801a282220dc00d0835261e0068a6c9307003451c497f801a29f24b9c00d141d24a600689cc80a7003402947fb801a1fea336c00d0cd9246600689189237003448d4923801a26e2274c00d09d1240e00689b091b700344d3489b801a268a428c00d133520f600689988f4300344ca478f801a264a3bac00d13211c4e006898c8e1b00344c346dd801a226a36cc00d13051a86006897e8d2b003434a4115801a045230ec00d125117a6006870c827f003409f45e5801a25ca2dac00d0f41071600681c48a7b0034526443d801a29aa108ce9304210f0e00688da86ef0ddc1178a2c86ef00342a88737145a260c2cb883c8623017446642d19c7a59d2127c26900de02ec12786c72d6603546cd424f810e01bc05d824f01aa1c4c38386bf146637fa127c087049e3e24126424f80de021c05c8041126e02ec0ea95fd1cb2084c6358de1288d08a6250878e804b2024012912e842b06f4a99417b801a270c1274117801a0b5caa6873900361e841de8214812b02541aa86e305a244ac35d93810d220054b1084c91d620f0c29e409586224e041bb8691120600341bb9381012a0c4478c8013022e006c01086912d6a0e5c26482b1027258841aa806f002a3ac4b50817b2d661b641268a37141203fc1148a1117ae54545ee8b2117d2195c60143bfad6a1c121bbd6b510a10b46b5a86a0812b0254b5a83550dc601bc2f296212d6a1b8c037801526ae1dd204ad38105a20c4436585610b6a0254b5a8311027258849c0806f055e4f543e08287130a053c1bc40958b6a165c2cf85630ac20efc18896b501aa2c6c265962127020d54371806f002a0abc3e08985259a13241bb91291d6210f45088e53012a1b7490a45b5ad6a588414482a4877f4e04168962106aa005430e85b5077e17a42cd83128c3b0d54188938105a2187449196b500de460c4c2492382f6286230ed6b50dc601bc00a861d0eeb17441574311ad6a5884188820705490c4600684c90dc61c14b108eb122921c5c3e080150eea1afc1c284cb062217c451b885388ba119a21ec43d1dcd2146371835500de0abc33a8c748fb332bca9447978b72402a362c4cb0a45051e00681472ae11a86037917c83bb56442e281dc8c37071c0e4871e81ff00340ea80fe8b33078494042b3801a4354228854708ce48c46f784bd0aa20aca2a3c4511b6d027e00684b7013d10de006806f029e261a1d8d4db1b450d8e26586c28477075430d400386c60b8c2c687550bc60ec44288855103e203c11d800303f10ba617a803b10a50ade33a8598843b056487a821d29aa43fa10ec5bf1fb60564a1a90f482b31e5c7ea89e100b60874880815904c6095c83580ef21a50566006854721fe1f6487b84210f2e3f544f0803f00b60874880858b056e15ac1f693e910d221cc436822510ea1f9447090e30d420a0449180ef049e5244835831b2d020ba40ac844521f105662f08a3d1f0227f403d864d086e0564a0346a18a8e43fc3ec90f708420adc11290e3043a44042c5803f07da21a440f93e905be15b42b085a50f2e3f544f083db21a6178c827874717161a8446c86c50b4e434c3cb8fd513c2016c10e910120d609c478b827314390ade2a390ff0fb243dc2d284210f2e3f544f093d504e60a04869821d2202178c01f854721fe1e5c7ea89e100b6162c1ed83ed27d221a4112881f1716438c11b8dcf056e43623ecc7971faa2784037821d220216ec96e89bb2bca58e4b33827321f2010422490d314b21f622a3c7971faa278410e85a700b638b433a82710a8d287e2c583ec93c31e5c7ea90c102a6085c87147978f2e3f323cdc25729f11e5e60d822321c51aae355880a8f1f127c46c46fd8a9a542237bd58108a6146c233421d843a43fc37b822521c51bde52d821d1f990f16037927e843b165433493d1043a008c8719283042e430210ec6690a8e3f542ca83c521c64a0c10e90c08a8f041490785da878b19a49a8424b801a092a1e0c5cb13c10efe2a3880085c3539413842b5a2ee09c2021c00d0ece29d2006c04324f20032021c00d00862b8415a821b05c10e0636986fc840b0e44566400d801a2b848c683811d8101fe3378de0801b463457086f7001a37dc10c82b4801b1bdc57082b503f63fa4102807f0dee003404b83c5078209c4a6d82511ea2)))) (q (q (ReplayFast.packedGroup 6 0x383a004c3931f6600243cf8e3e801317ec1c98fb3001216a47c1808d1ee6381421183e30d2b1f3c4348d5e8bf73d741c993d11f6516a61c98fb30b524f447ae45a9801238141c98fb30866221443a866f0fa221a41f188031ee627547d64009801216a475883931f66275c7d6866f0992422a2d4cead00120e4c7d9821b13ae3eb2046d6ef08a20234048899308cd00261c98fb300123eb4082866708e2132cb6340099ee60e4c7d983f91eba108470788790f9e221c4348fe70bf63e0c2d4965b1c7e002476a45fb87263ecc1fc8f5d0bf608a47d045fb87263ecc8a1857d0be711544c645aba53a596a2d4c5932cbd152e29985311af1122629b85311ac1116e708926b1479105601c8a1e87c714dc29a804f084610221c9c3e31f5a0e4c1118c1b1e210f8e11383939c0a041470283931c7e098c1f18f5d1e6e116c2198f8309123eb42a584148913433cb6385351ee613242448d368a97202c408887510e210cc6af8f830842298c7b943e5811a23fa1f1d49f1f5a233c10d8eac87270e4ca1a8f5c87270f947c18089219a3dcc02080fd140a0f8c1348f371daa12242f1803f0b1a14dc29a83ed27d2413c4348393103e1f3c37280070811122621088211f59116e4468813082b39b446c43e5808203f429b85330a6a178421888850fa257944668f730092016c20785a91d590f8e1308f36854f0a9c5458a7116f10796b1b8e3d002a59d42cb9431146a07921c6cbcb09110dfe13a8bf0841720bc49241db9da6327a0c9c97913c1063e137820a8263199c08285950bda532c235847108aa114c3de88ff0bf65a4c39b86d880d303444ef40258a9a152c01280f3082a01bc0ea84c70aa2076c22d813108be01a42f9818f03ce4ae4059854d086e23340db805b0b561e64169418f898e132c037833502a60d341a885db0d8e02c41bf8951192d01a62a68195004a01a4098845f00de0754263855103b6153420a84cb002a02cc0558193065a06443a0816516561a5a034c13103b615442a68415098e132c00a819503ce02cc0c986e9268e1d040a9806901fd0096098845f00de0754263855103b6116c2a68415099603cc1c68b330d8e02c4012818f288e0f940c9d2db0ad6064a0c7c13903a61e3c958402580de0754263855103b6116c07984cb071a2ccc36380b10262117c310854d082a063c997816307ca56040bb84451d7a50fc01283e287cb1dcc4f8438d914204c20c9d2db147628e2098c06f03aa131c2a881db08b6153420a84cb01e611ac3898193053218ec14a8675071a152c2f98945126e04c40a5835f135a0f944ca83050d86396498a86ee826331ac1098e590162253c09845f38a9a06521c6c54d071a152e9f58194871b01bc3898139032611ac31d85f3051e07544ee8163135a19bc33a82950532076c263855108b6105426580f30a9616d498a899901620e346b386d11add152e03786cf06464ae4958838d0a961a545fc454b8e52172c404854b2de11ca66088d771ac60ffc4f945f38e2604e44d681d513ba01bc2358193052a18ec14c81db098e154422d84cb01e60a045c6899d0ac63e2436783f301620e3669a8d6f15de0f0468641938a9a064c0ca437fa9b21d120c9c54d03b60754425806f08d6131c2a8845b099603cc9f589d902ca28cc14f838d02a6064c36380b106fe3d8c3944193a7d627640b1816100de005451980b300560e3402d815308d60a7c12881650a9a076c0ea84c70aa2116c20a80f305be29ac0c985f30f660c2c78e84aa832758c40c9915094d715a418349b58cca26d21c6d3eb13b2058c0b0806f002a28cc059802b08d60a7c0b281b50e26076c2638551082a132c0798069168a1664535437f86fe31f4639838d195528ce9f589d902c605942a681db03aa01bc263855108b603cc9589349066a0a940e98961166602c41d449d98e260754037846b131a236c4ee897f18d51c4e2a6874088b72144349845b08d618ec3894745962a350a389d5952942122a34ad5b71c0d10562a684c703aa10540db8459163910560ea81910aa2131c079816502ce105420b87450e2510560da81d50aa2131c079816502ce28cc02e8155066a003c93c88510996117c20a8f89138a2c940e995e1075110562a884c701e605940b38a33082a115c0da81d500ba055475884cb002a276418989990d2a315426381d510a2003c93c89c5066a03cc18283a896a31bac65449d988ae117c0da81d50aa2131c079816502ce28cc02e8155066a003c93c88510996159498a8a0f13b2074c36389c5164b132c0378b24969f117c1564b458d8e535c94b839f1a3d2ce601d8e6a81d707340754b338f925782598c5e92c6d2cae3b983b0965301040c4870c964f34cc67f8d4115c62fe406287ab07464f62592cd351a1a35bc6b686eb15dd2c7e00a845900ba03fa58ec05308312c661f28304840b2a3c1028ab8878307341e043a98752325a58bc929130d053600a814c936b226c17f49938aa6264a2ded4170b7a26d258acd0115ca55bc6a54aeda23a10948884a27a62e23645138fde95c319bc235826b15da2d12172cae105c912ae74384ab163d2c0610b822522d52bb614f875895c3085c112907e959f19bc7664085810602144c646ef8dde16d2543d065043641c2006c00d159d21f6006887c8643003419049b5801a26d2542c00d150d) (ReplayFast.packedGroup 6 0x11a428884231bfa593c6f645119292008c00485331ee21444241889711ee3f3c78d459d892a162427585830a9a00242ce85ad1bd2399421184a51ec217a4b278f748bd314d429884b71b2d16b627585350a625934094964f1aea221425287d11b8239a41f1966a8b3b16242c1857d004639ec6fe8423084e3dc47d384590b5e4b0c50b8103004600242998e95017652a41288f910906227c2cac813121d162602080fd0292053c5948a588b07153429dc5311a7514462a68023001239847b28f71094a11a40948f6089d700cc01e8dc0893b03f46a48911004a115423344958196387c70580cb004638ec01e8009094a04a4713854d08d2593c71544698a6614c426e8d9882531e34b2640cb819614c40948d6a83ef0414af241298a6a131c6b340cb8012032c2c4812908d2125427581f71e8e127472e41f78a6e07dc7a08263130113ae23484950012032c2c485370072593c2528e6903ee39944c0826502b1136e29a85311ae9130629b8535158912560948495001216a47a64469892a002406587511e4e153400486a30a6a14c46ba84c91b010f962a684cd11b62862094c4950196002423487470d5213041f9854d29aa49e4a1a94b10aca004c09483e510164ada1f2d4350a6e14d43e788751c2237a47ba8f7b29560a8c62083e482530fdc7c582270251130629b92b710161f3c43a8e1109b63dda234c4950012032c2c48537098211a473782631cb626044058f770f9e136eb6294d5286a3d9c7cb8e131be511a62c4853707e653541fb9279286a15940099339096e098c23485890a6e098c72d898110163dec7b096c11bd1130606580090b1214dc29a84c1093a53541318e5b24f250d47c58981101604a47ba87cf2d8a52ac7b244c1a96239a224ac009093e128c21c44699302399221cce5d29aa50d473a82271b81032e01180cb1eb2008ca6a94351f4e089c6fe42f980f614dc29996470785032e004858f00460be47b884391f22014c7bf80cb1cf5014e25b84510832364c4b1855300a510e601182f91ee200242c784990b5659547bf87d5129221bc0fa8f9a85f3002401184691f4e10e42118dfd020a0be47c884992caa1f5443781f50dfa3e6a17cc0230012163c24a8f9b0a9a0be429985310b56366426e8f7e892b008c00485330a62125221cc023007200242c785330a62597c9d18f7f1f2210e47cd849583ea127c43788bd0a2605fc73d44398a6614c421c4469807200242c780230a6614c421082f12cbe4e8c24f8f7f1f223e6c21cc54d09ba35421f2cf6107ee3d9a1d7c115143d0be62528e7a83ef14cc29884dd0a9a35e201acebb2cb63d02011d3d10046002401a85fb1c3e10cc3a9888c82f33d4c2128ddc824b4a0c7484023806a00242c780230b56196c2d440238bf6008c7054107820a36ea03fc1831e2900d6011807f1cc9008e9e8807f004617ec00485330a62041c1d78035024a3d0425282f11ec207dc7bb817903e907de27d854d14fe097c2988c18824b00249e885fb004601fc0838583075e032c09284a30e5104960838583075e032c092880f03ed04961d781070b06032c3fa8f1502fa0be409243c38a6614c4b2543af820e387c1d7886f0a76196c71743af8cde14cc3ea84831c5620ec3fa88e7094a00f41788e231272386c17c83af1c2a046c49f4107820e0f9471a41078786041c1f28f7a82f305e443743e58cce436a1e1c4a509463d4c7a685950cce16b426d870b20ee544c4dc4107820e163c2d5410780f6041c7a9417982fe5992083c6670b2a14dc29994c908d2544c3a385df0bd650fc21c86f10bd2222477c88e705e61ab2065c4a50b5501fe2f680230bf6002429a853108d229942ce866f0c421d1c0bc8e351ea60f0c7cb807f0a9a450c3af87650dee3cbc0658107038a16d412f84c118390f0e299853103ea127c2884179804600242fd8a650b3a2ea4337856502f2387c24a8f47044e377408283e508e211acb49855308aa13ac1e14495892a595444f8753902607de0fb8f14892b1254394cf4d0cb701bc03f41798a62196c0bc849f093238ac7b28f8508421534791825f17fd05e60bc87291c4505e601c82f11eca59549d187d5084e21bc6f18179020a01fc7b3465b8f16196c7118e2f093e1ca601f82f08cb71e2c33786210e8e14cc29880390cb60bc47b3851103e9196e3c585a8825304a46f645ab8866220c7c3438d93360e84271865509be16ec1c64547896e151a178c4210ade045695e8e0e804701bc03f85fb001204549e8826b0046387c01b874480470944135866f00460bc424f872905ee36f2178c5ab1c5d045600a82510bf600249e8866f08d611c4011845108aa114c08a8e2f1e4e0bc47a68f6703ee202c3e783e31be616a4a14842102623e5a08ac65b093e12547a385510aa60454517465b8cde008c135801504a2196c39481831c3e388c17b94290842108c71a81311b751ca678a90831de5196e3948f151c363adc2c7865a8e5314cc29887530a2a22fc40982f703ee2cb470f45ab806e1d143948f771d8a16ac79347459d763d0478a85ab8b56241a394c1f5093e21a46de887505ee10cc78f4713844a088c6fc45fb84de040c33785fb0ddf025c2fe8be70c421e0c299819f034e1de429880f3279636ac9858b068bf719bc74b86210176211c15745a9893e129473743938842)) (q (ReplayFast.packedGroup 6 0x2403f87670a46002403f859b0912136c0d3866b123218e4334801509320e320d3c7672aaa11c203fc4890a62152c0b384db1ad634ec0d383f101960034730849b1eca137403f41a78a96147c00684db0a6235ac69d8365034e108c00684db001215a473a8df9093604147c58a3f08e2137c25c83af8cee16d21b2c00d07d6002473d967f090e1ed42b48f7105f310847d342b3801a39ec2508f9a850b132c36341a78196003401c8421075d028673d8f9b05f23dfa03fcf71092a3d82006c0330862032c004800d1e9a01fc7a985970cea4a0c74880a11e8210cc44688850fca1f442608f3d0b5e174c142803709e502867a6867500121e0c0cf81a70ef2005478a8183056602847ac42b38b2e17b407a94cb0e220d943ad86d8815316c433389fa80ff00347a6843101961e0c0cf81a70ef201fc7ac8f15030602863aa8265056622fc45e87e511c60284a0e860680ff00347a68431019600242cd80a91bba00bc2128f3d011a3d04219888d111219bc3f288bd00fe5204279cebb0dea3c5203fc5330a621d1c03f8516815300347a680cb001219bc53a8f1503060054082846b08e202a4079907a89d7125cb24400d801200347ac859b0ece13ac82496d92ada12662f5849889d700343378f5889331d9c48d8ec6801b10c406589cb00e212642758ddd253e0034229953e801b01c494f96d1001213cc7a9821b0cee3a442da800d0dda25d2279c5970ce2179436c85d889d7002400a84eb1ea619843388775118a15ac74444eb884a252479e44998c9214dc7a08e110bc221d446f86751ea6160478a82650c09125629b8e1110ea237c44687e50f06067c0d387790b1a098c4fe941d256911a61138f52886300cc72e80cb086211a47a6817f16e111a62a684310a6200cc72e80cb16ee05f478a44318a6614c40128d5102ce170a1f8c45912e50bce27d819485e3097c17a8e18856714cc29881830eaa145a011ce0f004637e2065c0cb1c150a8e2d78e890011044634481110909041e3378a7481eb17b40a696ac819700240658e2f020e38d42b487170e8e053471d80f50a6614c4250803d0b163112083c0cb1c5e041c71180331c3e12841684107819638bc0048107092e12847158e1f0d1e12dc9a293f0820f041c6dd800901ea109c69a4107819638bc0048535293a387c250895310d2225cb248e2b096e359a065c009019603d670f949d29aa03d2065c0cb0012126c715868f0a9a041c71a85970ad21c5c3ae8763099a1b6400a84b90ff5041e2a680090d1e0f6471184211c1e21e444381071c76593471396bf09ba52f4010852309721d8c4e641078a9a1a3c3b38a7529d20a8c32e891a819700240198e1f007a032c6dd81011c460acc71d8767020e38d4168c42105a1041e2cd86672ada041a168c1150fb50ace0948e270a6614c42a6857d1b321154272898c820f199c16885790bd61792065c0cb1c4604061ec8008819700cc70f8531084615346a34033acf20026065800900665354a1a80f59c6a089c6dd4033a7d60022011c5370a6a590a004c00908d200cc01182b31e99008e019810108d2008c004849f09323e6c7c280f510161f3c43a83e32c9a0fc47b340f5a60e3c9a019c46901ea04040198009020e0bcc2888875112e0bc4b2a84eb0046002429b853309e612547c88547096e3dfcb2d843113423b3c2ef865904d2366a279c0231f363e1409483f18a8e3dda179c0f5020200cc004858f10d20fc2178c02300123d9c24a8f70820f008c00481071cdd03d607a84690196008c00485330a62387c7ac8f4d0e9e0bc440588b90a2a05d405d8e5d04a2243a178c0cb1c3e00240118f5908d23d343a780f50a6614c4179851502ea02ec72e82f104a2165447e42f38012008c7ac8101117e204cb2b42f180121f3c0118f5908d23d34b228f410e9e040429b85330a6239741788f3d08a2363c6c68a2d1b210bc629b8535009e103c2ad82fb2529040607a84690196008c00485330a62040470f8f591e9a37743a782f12c8a3d044548d4904a205d428a8e5d0b2a22fa178c10108d23d3400482b389463972080c469001216a40808469056637cc737802308d23e6c07a8009007a04a47bb8089115243341288f670b4e3a7c260859510f50ace080802300120acc01e84951bfa008c004803d092a0bc47d385a71d5201041798f7109821f3c434929a85e7005423485330a62433c29c805d2cfa13cc2638d9885e30104004803d092a005401182f11ee201740a48153029e1e3c787802b05e6042462442b38046002401f8107892a39ea080c00908d2032c717849f007e13aa07ac0f50206032c08340f588d2032c2c180cb0012162407a849f020638ba07ac033001213ac094810101ea12547bb82b31ece108c1f192bd0add12562c784948b13032c01181031c75160e0818e1e8a23108c1f192bd12d513ae004858f0196008c71d8e2f092b22ec2ff40358112021c01a44838fa21302234c02308d23d64004854d09063c543a8849504c213aa24ac009004611a47ac849509063c543a881751cba09a401d882b0e8a27ac7a344eb8a6614c460f851f1849120e23484951cba002429984eb101621d444b84831e8e27ac7a0965b1d7609a402644eb892a00244878251009911a624a85830b1216744a484691b82108c730446989d615340118009094a) (q (ReplayFast.packedGroup 6 0x165c0278f650d1e032cb3a86c91ec21d1c16f8e4104c23c6a027c001006600349338f3d0bee21a444b81591cc100ce000803301123db2019c033009e01ac04487131e1500ce027808d006611a2046c0090a6e14d408080891f2e39d4250808d1f1612dc3da8d8b0232027e22c88da811b05643ea886f0bed0226113804f800214cc298804f0112054c6f181011be6370425089d110de22f428981811bad0226000800d011237441888efc81130894000800d1eda0c446fc404f8012013ca4e808c809f003400494871bb900d607e801500820cb4ab88025163e119a011c0751d3900060118001006a0284211804f011237a4b26809f110a120c6e3404f801a002402080fd010a013c05b40a1800200cc7a0803500a63d6400485972c9a22143e886750982049201ac023001a00d43cf8033014100d601180f5006600d4046cf5302a6089477c4035801a008c07a800108423decb2688850fa2130404640018002008c01a80890bfa032c07ac0f50842108c6fc40f5806605e2065c06f001215a4347800d21aa013c70b848f145e0db433884708113008c01980891eb2377402984251ea502260118421084637e40298dfc806b00340048001004600cc07e8d49009e00d404480a185f23d62044c00d01fa352453385f329dd00d60008033006a00344f58f4d01124ac412880fd1a9205d400a8041126a054c75d8f1500063b7c08d84e700b61b5a01ac00d01124ac41288009000203f46a4804f008210b401184210b1600d449a81531d923cbc78585e329724b042eb4001804600cc000800d00123d1c21084231f1637b40298f0901fa3e4474d84c110f2221cb268f75009e352203fc7172d8d008e00680090206008c2cd826f0cde299437740238066008c03f8ddd08d2002429985310ad219d469c83771a7501fe00680fd010a010405b80250a75013e230856880471a540114035801a00d47bd4023801a14dc29a84090092233429b8535080e168c0048e89004500d64f58f96800b09847364001801a0024a4380051cba00d40029649113e22643fc87d109823a4429b8535013e3d4c70985a51bba103c0a9800105de3be201ac0050872003424b8f4d1e2a0bd408785370a6a01bc03f80a1007607e459c880b02ea1f3c43a8897006a1214ab8855b1bba013c20740a18b1a161c7ac80531ea501fe0048f15002a094413086231eb100160028493093611cc03f811111321f44050407f87fa01fc21183e30f9e21a440180090a6614c473a8e4d1cde15a42cb871703da15342be875d0ec62b4c26d8d510876266a03fcdc107fa003429880a110f21f3c44388dd00fe161421085a51cde03f42a68de102a6136c3248e5112fa2f2c4ff85cc80ff37040068e751cde014c24e8e7b2c9a3992002c00510d21f3c44b964901410016299853500fe592423f847d000a15641f784211cea014c48f8e7a80ff22643e8807f01430e4c2608009033e39d204fcf09001101fe44c87d109820f8c00482d100fe37e47848dc680ff00f416888990fa21304006807f011b169c752407f898200342d38053123e3aa2029c3c30011003603f854d0142027c065800d001214cc2988129022a048c0bf8513117222f444b886f09d63d244a98053011a3db438b80f480a7027c7b880531f21048e04f80091cc25b3c0a68e431b8208849558e74822b032c006809f001204540918e750e2e03d473d8f49034e21a2091c0cb001a00e429b85330a6a14c40bf8513117222fc45e87cf0ff221bc7c385550246103a094c0a1013e00340658e6f025205347b382d11f2e0d9400a87cf026221a47a48f9a829b01fc2a8809f0012114402e8ee9273a2dcc20d87752cd21cdc36141299be6053409482231e09053673780a1013e003440587cf112e0f8cb248f670a8e3e12094c12918363e5a094ce6f01960bc479340a1801a0284250849b1f0a04a47b3814d022a3e5a0a6c00d0142128424d8f8502523d9c004868f0196165c38b85690d92053416f82b306ca21ec40992b686cb00242608f091d3d028600680091cde124c73481291cc2045473a80a11172069e3e784c1033f3c24721412980a6027a08ac00d0b0a032c01c8421022a0fb2050c009001a39bc1f585330a6215a43a38517034e395a04fc19f0196003400485330a62027c7bb8e6502fe128428988bd10de254c7a48f7b07863dfa04fc19f0196003401c80090866222445e809f025202841b283c38e2e199c0a6864086cb003406585ab0b0a3e5c1e18e74813f01fc2a980cb033e10cc43a8869001a00241e78e6f092639a41b28e750b0a200cb2f8dc10842027c7304365833e01fc1b28008879f067c03f800d0012128424d8f85079e3e5c1b2c365098e57ca1e7c07f0aa6067c00680090b0a200cb6d8df308423d9c04fc4b71d7e116404f43658d1e15442cb85690e2e50ac39b83cf0f4212e47da419f8a9a01fa0acc49b2c9101fe2a5800902b20f640ac807f0012067c26f854f06ca0e360378a3e86cb14c429a83651ae9067e0cf85370a62358429a8d7500fe533c6f2845c833f14c429b8d6102b201fc065800909ba138c229845112360dec2988d810a6a35d45e58ccb00121a7c3c0819f00e22e7c606829f1a260cfca7d4365897216d20acc07f019614c45c181a702b205fc793415982b200320d3c0cb02fa060c737407f832a) (ReplayFast.packedGroup 6 0xd402986750b42003433280330e1e054c134829504a201843e08015259a29b4653864921c232245158d2d148a28441f385e320950196068845c80b331a489140358e3600ce9f58053053e1994030800d0cde1f04038806508be297c01a8c6b119a01d4ab8805700b21324b1080331412285c3178707096a27148cd82c30a110196029807100c60192034c0250175014e03880bb004a19bc0298071001a4fac957870f0e461c6c05d89370f8200542338a3f00ce1dcc22e8a1d0e8229b4053852280cf1c3c3e089bb0a0e115446d405380e2251c49b8c6b201e19d4033805300c25a84038894718d624dc04a821280c319d40388061017600940388061002a0d6c79480670e0e003405d9629054a01a412486bf0f820b042338a5f0ee608bc4e68207239101a600a8f2918d60914958406780e224dc3e0808d128e31aa030c35b00c2019601a8c6a80c30184038806388ce4a7c012957080c309a4332867506b6003433787c100e2297c9f58035174631ac0e1957100ea3a04b1089b480bb11743b991e0806b19d433b8295006a1c9450c86e31e0d00d626580710cca19dc0068675052a014c233803500c21b8c02e406184d219dc337820f041a1ba42b5801b056a26d202ec67500e2199433b800d052a014c23380350d7e297c14f80152e9a017422e81b7035e249c034405d8b6a08bcb688797008202cc7c98b5919f22eb4346403589625acc51b820f25d6117437195210036018c74a92db09d213d2019c6750cee1c9402986650b6a003463592bf0082233421b80571dae0bfcb59852908cd003603880150066004c010801b0582385c2f38035247a31ac04f800c8067018433787c100ba3ba4188806504fa019c38d85b50066024c2be8189031611641f284bf038900ce033835d00c2017477487c104fa4fac038831100ca019c337871b0ee216d401984c90832282422c814b05460a9c9b540338e360cd433780151d6216ec8d98dcf12824abc26280bf0caa148c870803280cf0c444db8c6a80cb1f0413e85cf1c8e1c8c5269499258631ac952833a80c319d418887c100ba09f4774801506b631ac43387250b7646cc91e86bf09b237647c9405d80ba019c635835b00e21f04337806500c201740338e950547285cb1084cb267a03549f5871b0992236c19a8a3f0ee228240b389c507510a2e33285b484fb1e443708476848f3f241308fbc8477313413e8ae8845f16d432a89cc8443555c3804127953e2c4c0938b08806300c4ad7421583aa56720f6c4c308b208520f5c467087614920f2caa3178a2e9c0e791eb11d506a638b822f287e5b2446241a78b1e573a0cfc08728a9064625e8a0e830b25dc97541258e2e4d6a06ec283048d00ae348802b0d82049416b82db02c2006c0108561002e07544ee8191146e1d8c3ae8f2101e62a0418f828b055a18e406e4179819e0872092c165283600ac360856303aa170c50589dd226100ae0158b551ffa26b400b869102f21eec015819503da0e143ae85b51dfe04940c282dd01e614320c2c013003608ea092c3270b72084c00d889a8057049434881ed02f20e143dd80170eba062c77f86c90b6a061419482c9064e285c3c78c6b00ae01040154185831606243dd8b17165231aa0bcc0170d2206143b1875d02f23bfc06b97152a0207548b381ed16aa4e541388a8303d60ab411f8a76830b0654092c0170d220494364417b958209f461a41258d220bf40924179802e3bfc8d4415988ae105a098c75b026219b4227414d8826119a098c7670262295c337806f169104c6345859b0d92005e35d80170eb60054098860d0baa19b2098c7b90d7a005c3ad8131002a1aec3f94131802e1d9c35a86bb016e01bc52b82a8825300541c240b784e626ac1de401781aa1ee435a86bb0d7a005cb8a80b7032a3ff43ae8b55002a01bc0ea85c3114a27840b187070fe60cbc0f5897504e21bca06bc015251d02de079846100a60dea00bc7190e121ee4970801500de04a409880b30156014c134832d139a59cc319899f002e1d7406b80b6826304a40ea806f0e123ff409896730c3a05ec13841318e121ee400a86b50d760ef409841298e12005435a86bb0f7204a41df8385026316d43ae819482531c6402983be824b0754a0b93470e82511c9a4878f150601041e4805b0661000600088d4824700043a44119800249f208ac0010351044600088d6821f000446941018d721b042bb40f58da60734a7d40cb80b64a0410740b78e8203fa050d2730142025427040a1977249cc19e80951769023650c89a680bf017c6ab8b770a1e351a02fd09b1d563532029c71b0d7619bc3e08071002a1ad41c2808d2736014cade829f052a09443c8873714721d7439c86bd09960284635923d1f2602dc02f820c816f4e0441e9349021209044a882410d1a29140c08b3880bf017c42940a1802a0104af288cd00b616f2029c08d0eba1ce439a8071002a1aec05f87910f821ad41c28dff0142010404294550e8202544c681610e3a014ca4840a1811a1d749a48f30813b394c414408d8d76005435a8385123502263ad8a8480a70104466929f00ea016406b81851e19013e1138fd28067271404e400d83aa132458e4009863a4382000c001054600ca000c0010066002438b800d03ca3d9a006c001001a00cc9338f3d007e014c7b880090e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c3ad8761130e25dc00a859b02a657547ec83c98ae61a4465640a7820a054c053810502a62b821e2c6c714961b0a1e1ca8306090ef67658abc877319bc1dc43bb91e649a21dcd45900e200ac60a43b780e2256c60a802b28b10496a1a812529aa3fa493c83f3001e158495c8212824b535433b94350cca04940468fe9286a49e41f9846713be003c009856108ba133452d8bcb04250ea63ec8f62874702dcadd408da9aa50d4b3c9279001e02343e08720811b20040468fe8848f091c131825f205d0e6e07d80852ae1095685b82552321099e1338393847a09c21c5c31f05590e16082807486ef07341e588630fda4bf445a8c3086d318ec31b86391e4a54fa1b2c2271fbd0d1631d863929410cfe0c180de867711b48408253211d0cce5f98071154d0cbe30585f902890ca60a98eec864f08741779198863f01bc0f3897d08e10c768b8826122e50c3610e82612249044644a811085871d6c16142b79f3e0cd47c98f0904463e7c19a8f93056e40c4811821d015219d49a68251078a3952185c19526b2037a17ccdad055d0b6e518891316d50b66337837a85a31b1ca6288d885932fe42e58c108567157c34e90348557496499e42a394aa1a6c12a90d683731b441e0414385aa2f9416c400985be00245064125a9aa050c092943529624f4491f822720ad06a696e8fee834f0bd417b88d8828712dc4d44125a86a0fcc2b09279001e107425b94d5296259e40929241044e4162092d3eb29620fcc2b09279001e107425b892b089204940a190992d8a4adc35591f682874faca5883f30ac249e4007841d096e24ac224857f04c21d440a1906f13025b1488b4143acf24faca5883f30ac249e4007841d096e492c963880d11c220443f1880b10ea098400985650afe5b140d385e10802050c30190b10c92272a0d3c75104c242b40be82e906c213dc08691af05b60b741a68306828700ec13082f51b89049617d82f721f5040e12b911481fb0eec1db83b9196101966fa94f8809f03f4877806521ca50d402740fd80ca53548724065834e019487880fd0cce050a07ed0ef00ca43c4155804e80cb03f47e982a3034e019483481030df903f60d3806520d203f4020812521de12742d38675126a5b1c23596b52c421a5a092c06520d216fc1594065834e438c0928fd300ca041433a85db213e5ad415681a9251605240a781450ee506a6867959921d2165c2f081b880cb04947e990e304ca43bc032842121ce298c874807b0bc2262c21a84492c720c2a032c1251fa6438c13280390b16069c6af93e910da0c2c16f8a0d0fbe4344140806527a9049615181a7035243a409284231292439a092c675024906a633a90e3002a17840dc81a9034d06e646c8a0d0371069e0d387dd056b065406f41a78f3e069c03f90ef009e0ace2d3830a834f4fac872803f21da43c446c81a710e6204c96390e2824b438c13090030432236485f859702490aae15a82b3013e0414337847108d61d5c15542b3856a0b2487782d107f2439421082b321cd0b4615a879f20d2041433788fa859304149d3866927ae4bfc1b4828923122612161c7610b690af6037828107150ad6037866f04de11c48719069004a556c06f42b3acce434492e85bb012a255c877866f0f3e41a412a9042854f0764a2342a3844e43ba13ece45245509163ee80de81130054122912b011212d2122c0150cd22f8a119c0170ee108be32f857a84131d743b185b4835f0a7c60640df81be06bc2e58b7083bb030c0fe946b108a210c3f6883101ca095413d41af841201c4549822f1706073c06f81dd035e559c5bf422f841201c454980df035e2dfc3688b710b9601b41e08b6505322cbc117830d16f508be22f820981be1bc483d8b8503ba06bc5bf86d116862434432820904fa2d92104c1dd13820af20eec209170a07741518b64841307745b2833512f907761a480de835f07745b281af01be131c5c181dd2b822d920eec2bd01be08bc5b880df098e2e0c0e781dd048a2e1206fc2a705662e140378a93056a2d9406f8b4d067a08ca06fcb87054e0ad45b2813905860d0c59f820901bd0b0e1598b85054e0ad45b2806f04662a4a15ad6b5170d0ace5c396b5054e2d9415082b316f618e45b282a7170e257c9dd93bf01ce0ad42e886e3067a2d3215ac2a716ca4efc5c382b516420e8c1cd8b89144a2cfa15acb7116ca01c454982a7052a2cbc03683708113177430686130ada022486f42b380e22a4c1538b6516e21edc0368edc854f2e1c2658b8285471924b5a8b8704fb08bc5b88b8500de09f45498b2f0186581cb0088ed03f6241411a8b7f2dd620b45a6422f845e2dc213ecb7104fa08be1179685170509f65b88b850b8a1bc413e8357167e07bc50a427d970a0a442ed8b2104fa07bc59f427d964201bc7a18acf2c4a2e22117c06f152609145c2822f068e2cfa122c1cf0532271c597422f9e862e243d7806f152651b446488ef0b8a4b7c8c58a15165d06be1e384c9170e131c19f834517062d3459f86ed1d46037e06f93be827b08f415740d1a29a479a04fc09f00de09ac053d5d51071027e135969c8127122c7618693003604f4add833280cb2b2cb50406188a6119a029cbbb19261804648403596722912019c60911d5003600684cb08cd00369f580330e1e199400687c1006a28e403240358cde) (ReplayFast.packedGroup 6 0xd441ae81df00de2c84034825f21c20f4413c829790d64daa13cc35d2d8d097e6508bbb0dce1fac2e5934b266a4d72034c02506ae0a7c00782990f8e0d441ae81df00de22c438681b72d8e19940048ca117761b9c0c685cb20fd003e0a9800e8023278c650400f86ba0d441ab87c7002601a4023806f053e003c332862f0d324382007c0470532003c1068011194219bca6a825f1bbe398a12fcbbb0dce1fac2e58ff080d31e7c03441e58cbe0d5c1ae801512c212b41da406980d2131c14f829906a2003c10680130f8e0d5c1ae806f2d8e199431781e521c240cca198e5f20a60b220f2d6c7001e083400881e520a60a5c0264069853e01bc034835d0999079665087eb03c90956037825388e228fc1d7422f89be1a82110c2211a464032110c423084e46aa100c02501bd07fe1c980e683e719bc73141a38346248a0f8c23d25a507461a48d6e83470b541a28a7c83433a74246419b882e10642b69650833308941118fc6831b0ef406f415f84aa0a8c250908482bb047c027412f8c3a1ce44bd863716a503f60128d1281bb0afc6ac40559cb2084a000c34d06b60d5c19a802500de0004218805501ba2aac55689e5154903769dd8c2314e62f5202acaa7179a0dfc5fa4001869a0d6c1ab8335004a07540378001288e13ec02a80dd15ba2b1c56f85cb12aa242c465944081bb01540ea8001288e13ec9ca809700de0d341ad8357004a03740728cbd0da601b42e5833501d21fa44828b43044234a441c83b681cb01b401940dd9a5601b40e880a58c12151202ac1d50002511c27d9395012e05941a6835b06ae0cd4012806f07f60154052806d01ba030480487ab1b660d9ca0d40dd8002059446d40a5839a0754a2384fb07f64e5404b8165004a52fc43187ed014a01b41e080e50da2030436e8cd2814b0734a5f885f120a21043d8852f0d3e0c141588317034a03aa02acb0b15921ec42e5801d1202243441f886504f20f4c586819b28c24cea000c34d066a0094037843700021ec402a80a510be24149dd8ac90b960072052d321079a0e245684055800210dc1a68335004a015436983c080ab0734a5f885b1092218c3f693bb196a0e2403683c112ba03a43bd81a2800310dc1a68357066a01bc000805500da2b1a02ac06f004a1b4c0368add0b961ebc98e80a50336240441f82190631000621b834d06ae0cd401281d500de0ff456e8cbd0b961b4c000822b1036205440c87ed107e2424074958b0dfe088404b82b10d3e55dc2ab4001886e0d5c012834d07fa32f42e58cdf00de2b7419a81d503f6000415c812f01fa1bcc0af815c800300941fe8357069a32f4510800100aa03741758201086e172c0f881f305be05d40c685df0bde20143fc8121061906365c688da82bf2a0c2b9865280ab00941fe8357069a32f40fe8c47086e172c66f806f15ba0cd40ea867905760154541815d85d6054c806405581b60152000c02507fa0d5c1a68cbd03fa311c0fd833500de2b7421b81f103e6337c3ab86f30002015602a8d1a81fb21143f6815c80ab0aec396805501fa0576074809716a903f63f3884906de094c1b940558342066418b94f325f9000601283fd06ae07ec1a68cbd03fa311c3ab8d1b086e1b4c2e58a2119be03f419a805502ba057c0ff8d270e5e18b442b955700010156012835707fa0d3465e8cdf00de07ec37981b7086e172c3698add066a075402a8b43014a1bfc1108d290f461a7c117818d132a0c1404cc2c105b90156485890510b21fb421480e90132097c02a872f08650ff621b834d06ae0cd403787af08722b34563893b0b961b4c3f080a5263a2acc48589010336232c42c883f062e0c64a20842b085204bc15d81fb040213ec2c9803f07fa47ec56a83ff15b204ec21687410de510b61ad82df03aa05d44e1824d106e58dc3f88121085910e613a8cb8886f0d6c1ab80251a2e0cd49dd8d8088671fa442693af01d104be15c812f062d10c62e580f0885b0fac0378153075a29442168261043910b60a983eb00de0eb4528834d148a497401f859305be00940fc880d11c210b423884670c92114451e9118885b109c31344218d222a0a209c29f082510761ba86c684af0a54238425584aa095c131908888372844176802883a307440e78ade882700941bd440f8f6e1ea2204c1cf1159101e130959a87f3185c6d641478b1a1e6a07dc0fb028d0c860da832087e317c428341598b66056206ec08b01b90dd6098802a806300fc01841e9836e0dd20dec1b703d102b60de80ac868b01c41a240cfa86a033c629425984a209621f7c01519a90b4e16982ae87db097444e40cd836e0332091c64d02450f9658089c887c704e428543c994ba14f21e2c1bd0f090dd60d5837483d306ac4b440ad835a02b2082c66f014f04140538566820b054c08240d181a208947414105a422029e0a9814f014e4b9c3e4829f06f5029e037801502a6029c08284cb08e2183c30a81e8820b04140a983c507f201bc0538a0d194219bc23883c90a9a222a1e4c06f19162afc5a88c7c878b04147b141e98cea3fb2082c0a702a60c1a053c66f020a029c53a410580b6166c0a981e90746041438382c3020d041602d859b020a0f120f4c1e90ada0f2410943cf879e4484885849322390f3eafb84a12e1104163ad805b0ec2261c00a83f9020a13446284105820a)) (q (ReplayFast.packedGroup 6 0x5c74199802b00464eec2868a0281e3018c05880992e3a03c47b480b1004600ac54040f1804602c404c8063039e00acb8e806b01e24eec09f87af11d616dcb518edd11922fb431291fb01da030c5d5413f853603c49dd8275179900ae00a805b2e3a02641528287029203fc0208023032a19bc03882ff060e00ac6194099813207543378071052a169c32393d504e2170c2b58bd2813301c40ea864700460c1c17f850d00e206c2031c1f30046143433a8063013219bc731897d04a20a94141815f0656263204cc09903e6008c286409984a201c404c929f28a90266128897d06e201c404b815f004601ac04c813f05f2003419b8ab70066328209fc0710582050a04cc37104a201c417f83070d2204fc3c8924f013104fe006830705fe0dc401180710cde00ac0ea8041002a39644ed8149010a133499181ed027d0dc6128804100e2465a195cc6303d20bfa0f9c05b119a094403881f300b60a0494f840282bf09444a3866f05950336a138a61099902c633a8063a86a008c03887c1147e018c05885250a5a1cdc48d866f096a16d2058c06300460034038866f019a1642031c0690992008c3e08071147e01d45048063044a0f3a031ca471d3a095a011c4c70f8a50d40388069004602c433280751411008e22f854d0aa650d4263806900460524265802503ce19bc038807f06e23a741e78063052a251c164929f1ec654a40af8249065613c41418d5280c701a474e866f00e2018c94f9529054a12ec1f1898d13f2039c067c0cf04390dc60388074804701c4523802304ad0dbe12b8068821709c4152404b8096042c3e641e3839a078a1a2cbeb18225d546064327955201b45fc4259a58e0964407855d14910c6619084f903890c5e1ae81e686271cac342430d8a3623c2180d0452a76109cb814215804a085217cc32705da0bd402742eb8386027a046c06f002a02341ad82eb05f21c840e183010f82029c41a887686031c8400684cb18650be638487150b3e08243ba96b32d420c4a175c06f099628fa131c263099d0b463c484b914110966130875104b108be5048903097208ba15fc2171fe90aee353806885732c6c0b283968567477c60640f781ee18fa149c08705250a8e2c681f8852709a48c982a505260f5c2da429d86360f541eb83d0852f479c113902084f3039c10e416f82de1a12054c10520264bec054924c8333066484a425f806207e212cc58d1e71095e159804e849707340e48a9c8467505c30e41ff86960f0a095c015025617920f2d3b10fde4bf20eec2710551065e0cb82c28263188409880ba833712dc0cd41d19dc234b452284a509465c0c6968c8d1489070e0e1806f07f219bc907806f03860b641fc83ad0cde465423593d103c21ef415489970c8a036c4d180090162325a0e1ce992d39055e00782a4828b1d1c16840a7802a022406681452e2a0abc053928e828b033404484af05f10336044932b0465022600b866f0ee203cc2338017001a19d404480cd0a42457c39a815303aa13247fe835504060514374892f003904f609e845c819b0754066413d90fa130a066c675002e1ee43378dcd01e6119c044813d0cca00340ab85bb019a170a0abc56b0386116425786530de504f609e84af054904f63dc866f01e604f400b8dcd0c3a0754233866502ae025437493410289055e06d91fb09024b0c0e2413d802e12d2044c017011104ee09e875680d334d40ab807115de01b40348335027634340f38d6b003a0a64627874b0c4a23243f392f1039e030c4568d6f012a33240fe946d0eee24920abc37b00d20cd409d81e71a1901a609d8d0d003a301c034835703de325a034c06f027634343ac8d3500de2bbc036813b1a1a0074603829903ce313c6b580c3039e22b46b784c9012a01a209dc13b1a6a00740378aef00da301c0ab8d6f0f6257049e782011ad5055e09d84cb277635aa09dc01d03a20cf404a8cc8803b04ec686806f15de00746b582571a6a01b41b88c4e803b04ec686806f15de073469a84cb1ade0744a5f88630fda08c46ad8b4f003a33240378aef0276343469a84cb03a207346b794bf10c61fb41188d5b0b9601b443088ef10b621243d8881703f6078401282950c8a036c3ab8d6d05a62774116826b047a563c0ab81ff0efa33aa00ec06f15de04ec6868d35099607440e68d6f297e172c42f8905003904ee69a829d053e0a445778d6d189e01b420980df038e585cb0e87a719925c846b840699ace07746644011836e5022007c25900d21a7c14c829f06ae0d441ae833500de003c6508bbb15462e9c3738bb50fd6172c11586d3102a20649788909124a1ddc37d400f80d2003c008829f06ae0d7425693b5059240ca008c29906ae0d440ef806f085e44c422f94a0801f01a41ab835d0d8e0d74266806f053e003c0ef813b02a6281c09d806f06ba0d441ab829f00d2003c14c87c703be4fc4a19873d03ca092c3328c0b26de12b49da874700221f1c12f85b50eba065490b8b2084bf56f492584bd12a22f744d9830126d63fcc1c883ec80d3096414f81df06ae1f1c1a8806f06ba01a400890e105320f440a996c7052d09660a5815304be0d441ae8299053e077c0f990630496270cb1b825884bf0a7c00781df00de052c5034069853e01bc01280bb02a601a413c829f06a219bc87e4069804a0d5c14f82990f8e) (q (ReplayFast.packedGroup 6 0x366c7298fc0812719bcad280711d2a02ec049801d13d21cdc11992db119a119c635923d01c7277c22e40938cde1dc403f801d004601c405d829f1d2a19bc4f487390ee20a54a438c6b247a0834044802781ce284200ec027069a19bcad287710cea024c22f80270d8201c400e80bb052a3a543dd8775002a083426384190b79024e3378771004e01c400e8e1713d21cdc3dd893105fa0b7c33a80bb04d20a5412880fb1d2a08cc96d8e8f058a0d341068c28804f19bcad2877100e2007405d82951d2a385c00689e90e721eec3ba941701e21ac4496401d8cde56943b88675001a0cd44f4873704664b6ca0b80970f7601c400a80f306ea4d1c3a080e3052a02cc290829f01ea03c4013970101fe48f402d845d09da024c00e83cf023204bc5a084fd27761ec45798c5d01d504be6bd82f506c904661be8e4a81eb054c337877105be19d407185212b7a094403880f302ea003419a869f0e8e19241a6825f101e203442a88e10c0e56b41d993bb19962bcc07a8d8081c7003c33789e90e7208cc6cd807105821d04079800d066a1cdc37980e31f8248140f7837c81c703cc39b94170ee21b0474980e2822b19bc39c89e881e3003c1af40e3adce509a070c221234e468c212900681130224064c00f12f9022602f8cfe810f19bc097824080bf0324044833500de0d541a6805f01c22a445758abb03920e742638ae515ce1a9c04340e180be02241aa80e1098e02643d88d3e81c3017c044834d06aa34fc6a08c89098e523469b405f80be34ea064c05f004a34ea044c0c90de21ec402f806f15c634ec22f84c70111032605680c900be4f741588d3f09962ddc0708c8f0686132c5bb815d1a8d0386265866f2d6e339c32b88f51aad032603786e315c634fc37186ed0192117c26640ad827202b2064c6e30f621bb40378089878e56dc23380990109017e9dd805f078e01bc19a95b7011219d437188670c6a09049df405f80be04e49dd8335015b00ac99e405f815a15041e395b700be0fea056c0ad001a350467083c701c203241a19381167a0b1c44793be81c30cd401588a481930cf45a540ad801a15041fd84fb015a13fc1fd40ad9102017a04cc0251a6a0f1cadb8d3f1a6e07341e9886310fe19bcab7869f145a305467a8ce5249234e2043c6d1061d02166a08d3f15c634dc4fb8d34810719bca198dc2810313fc6a88d470a06355a03dc335269101d633781c3071501861a5897e809714046c1403d807a025c030804b0615018604b824703f6303c138822d0502315c0378af5018609ec41987ed01da071c0e780df004a35fa025c097048e13ec01c804b247a46cc159845f2c71012e33b866507d628441b58f930bc2178c8138ff9109e05dc1408395259900f6113802f80d201848e18083009640b401e809703864824203802f23de00e42c5807b00da10549f4807510e602043f289650366537c8c0807723f217e4140844329b62e5c06f8455064a26b2041c04b26d501ee025902d00f608648aa407b807a025c03091c303864824203802f23de00e4041807b23f22244446407b809640b401e809700c2470c0e19209080e00bc8f7858b010647e403d8e11122e112468e4083809600bc037814315c5020608f821c80970184078402f807a50d4816802f012e01848e181c324123cac10e808123f20f7c03d85e1080e59e490582fb121e070491693c51016204407180e110ea012c3f19641086a537c0ad8629022a0eea040c081043a00f404b815e81030fdca5891fe807b427401e821d01024fac4f591ef23fe126c0344081a40608749f591ef094201a201ec03d27d647ba01ec03d04d2021c9588098807b01848e181c32412279c10e808100d208749a6920b007a460424d91ff07b2020c16f89212065020e1f580612386070c904810327d21924a808a108103480c8c080612386070c90491f91e5600f4250891f10d221b443a88e129a6538426a84d313ce207c040858b0bc23ad47c086e5122a18a43a680c924d2046447988e9112a4bc442492cf04fe51d434181ba80c306c48f7818f0b16087401e806f05de020c84e819f080e4adc6de934d10162044406849b241621d43f188e123fe0f64200868f0a9a15f48fc94bd015a01842388455097219dc09e40838106480c19a806f1f265404042802b2ae1020e10e82ef031e06c48f7833500de3c740418f98831f4824337806f08e215340c7819e83634fac19a806f033e15340928470833f08740afca7b0569050eb678a10827f087408f806881e3054c8e140838106279a077c92901dd02e6140839505250266134806f126e03bc9b5408384d2067c01589591dd901d616f93e904a209244f3402b83aa00ac03880750132191c16a81390a7e01c403a80990172020c015883d0f8e3d8a05cc1d500561f0406a81a3107a04e429f40998162018c041802b01320a7c631829507c50266015834101420a641f1408380e201d4041809903aa4e5414f802b0046065427d8e4b094e0be204cc083053e04940ea802b004601c433780b108ce2ca418889270c7205940088cc52c6e08cc1cf9086810701c400a8099008224dc05c808301e1026604c829900c6008c058834481e3179c4c640998cde0b2c011807100d62ebc6068aa9018601c455486af12fa2faa015c0230132018c606809900e2018c05880f10c92) (ReplayFast.packedGroup 6 0x2aba07fc06f156903d60378afa81df01bc57140eb80de2c0a072c06f1529035e0378afe818f01bc57e40bd80de2bca05dc06f15ed02e60378af0815701bc54c40a580de2af203ec06f162501ee0378a9c80ef01bc587407580de2c4202fc06f15bd01460378a96809301bc554404580de2c1201ec06f15f100ee0378b08806b3fa403f95c5057e4082005c06f00e9001e003902300164f44817400b808a0c2c0039023008a3ef493c83f30a9a08742cf80511b7240a41318034800f01147de80491f264dac0e1902f007a01247c981c3205e002c9b580451f7a00bc0378649000e3fe414082ad053a00ec8024045808a0124017908b27d6408c01f879f205e01ec1348ff90bc60944324801d00be087403b94a5205501de2508dea80bf012403b807b015602cc00a928900f6011402480f10112017c91e936a80f70114037807b05be02ec10e82fb05ce40c420e900480f70124005407785be002a022c045009200549b5800b05be087417d82e72062401438a87090d220c6c39f81170d9501ce037813080935b1c3918045856e404201ac3f7204d001e2c0825d012e17f411686490b921704037800703ba09c4139898920a1001e01a85bf000e00ee173821c806b19e403786490b7e025c2fe822d200a3e4c9b5800703ba09c418d82df050e1f5c157400b80de3e4c9b581c3205e001c01d8035009209cc1408ff900e6031c0e1902f123a3ef42f1802f0b0e07e44058811103e1fdc11c800b00ee01140ba8121043901ce0e1902f2046018601f81028093070c817803b005e161c037839500e63ef495b880d11c24ad4813807b0cee19942da839503861e1c3c983f100c20a94024827080c30f54030407b838601c40ee4073a5ba017c0e1902f00764fac7d4405fa04a4fac2ba403b8386091c05c8e7e806b001c64f936b005e08947c981c3000e00d41ca806f02ae0a7c01d8c2b15620ddc22f93bb186900ee14f86650cee16d40e1821b0b0e0894037803b157201cc0068ca106be172c02f4073a05e3ef4138803719fa409c024cce3172d00ee061803b116a03b40e381cf01fa2cea01dc0c30fce04b4978827b045a09c40068c790b96328201ad02f00de09cc1408ff9123a3ef401a800d052a0a646508aa317724f047b7403580de303c561829101d2078c64240079f26070c817802f0436161c9b5822500de19242e4864b0c9a17042e380a51caa3fe403d804904e60a240038ca100e601f401a8fc30076409c1ed83dd20465b14812407d838640bc326864b0b0e374c0878727130640c450d867b0246274c01d407380de1f9c42d80e91dc62a8c1488ab8806b1a0c34090050cfa40a2003cf93005e08949b58587043619242e481c3205e192c32685c10b8e0124139806f014a01ec7de8ff91caa001c1a7925d204a0f7401a803b8bc6201c402880b104e49d41514035806a00ec802403585fa087481889bd006900ee33f871b2061001e139806f038640bc32480a500f63fe46e98357000e0c2418d900500e600ec3438683021d00ee10e803b021a09dc0fc407380de1f9c42d80e91dc62b7a003c1c3205e178c6e9925d204a0f74039880b103e1f3c4038239046e2454003807d0e5a103420586d502221132039c1c301ae40ba024c06f038640bc0528ff90bc6395496e82a905c2409414e83d7200a02f4509834b041a3c1c024872700e6202c06bc2a3018f00ec10e407387ba1f3c403840d08161a0c0638073187502961408071072a0ab465083d50f860d4c4bf928709f101ee04b85fd1ff20774139891c80e30a041ca82ad06960f541eb828d250e0c62021c66f008500d69f59022803b19d401a801d08be15f201ac03500e23a5401a801d0a4a029403d80710f7619bc0068a3f08ce00d470b8295003a005439b883504a6061436084cd07b20b440f583a0814b1eec0068071119a01ec14a80a50e6e094c0c28c6b01e21bb426640a580f601c414f800d01ae00d400e84fb012e0394075834305b60d1c69580a515bd03ae650834901d5039603d8071053e003406b8295006a007427d809701ca328407583fb0f6205ea075c2db1906029455c40e580f601c414f800d147e035c14a8035003a13ec04b80eb05b603940778adb15ba2b7c2e588d1263a0814367897a81df01c404b803501ae003403d829f003a13ec14a80eb01ca0b6c51f80a5188e349c69580c300da056c2e587fd203a2d6c078906d2065029603680a481cb2db45b580e5151d03ae1fd80eb166a2a6c5ce806d1b3903ae1fd8913073a0f2c43187ff25c6061c0ad8b0681af00d40388e95119a19bc03d8295006a0224006820d053e3fa49b580f112b6039a03dcf31006b00740c5807116521eec00e866f25c203cc038801500f602ac059832d142e00d41ba86650412035c08e846681af12e4af94035803a01ec05980ab01ae0054230832d142e19bc29095bd052a094407981750f76546c23380d90a3a116408480eb1c9208348708035011101ee03d800f00f600740c480ef06ce236a077c01d031201ec152809301e61d5c23340eb8b420fba049c28711b501ee00e807105821eec33792e101e606240c584fb2e2a0a949f5863b18d6240c0778675001a01ec0568b2318c62b2c183407b809e394c92695cd09365bc41139018803b005433789e904661ce400e809301e600acb8a807b251e)))) (q (q (ReplayFast.packedGroup 6 0x37c05b8d0f014e34440608d190996345c2e586d10f4a01a47db84d716c21be2060c0a71a221c7c67f806d0066009406f805b1a2e01a42e585050a9a1ce406c94110bb6041482d40a7816e00cc18680a71a2a33fc019802501be186c38f89ef2c2e310c77d8704814f02dc01980690f8a05c43a180a703c2343c2658d170da203a40868c6b066a045c06095111a31043658b8a7913b90306486881d12161fb467f80330996345c2e58171014e1c7c036802501be0cd446d834d045603047dc86cd1df62faa074c1530045029e67f8033004a037c63d80a71a2a132c0348d17023e172c0748d1103de2fac51481451a31029e053803309963d8a053c033099633fc324871f00da00cc01280df0c3602dc6878d170da24e948848d0b014e1cc2074cc7b0066009406f80b71a1e132c0348d171ec61a9c08f850508ea1e72067c0df0c36336c073937a816f131c01940a783f604ea019c37b19fe1c7c019805b1a32344c0e780b701be5144464862500da03a407680c3014e310a05bc033001a119c3e0805b03aa0004056802b055631ac9a786c50dd2138c58b40339a261c7c67f8d1700da102413a803306f6030c65c8c43014e037c00080ac814f1c7c04d829517d5021e68a89ef0f5a016c68b4083948a29a42a680df02fe0c0202dc0170f72132c0538082802f132c00b837a804f2b5c5278178802f1ad435d812902560324337805b016e1af400b87070e36246c4bd83f318d63a4c0438027027d021e35a86bb0252246c02d871b02561af400b80c907e631ac74987370e0e02dc7478301010e382202dc71b01625ad426580170d7a043448d87370e721aec38389b905861c6c05b80690f720efc2648b7d00b6588449182f902b605345ad80ce80b7016c2d3820512de083205bd6b50d6a1aec0b08129016d05863ae891a821b1ad435d810d02521b7a0a6c017277e0f1c073413d86524daa040c3b9010104e61cc8312822f070c1b640fd835a0c8206cc66f13d103560d683c4819b094487e40b384ce2c6a046c75b139d019612e806481070b6460b408185b2256a001c25b000501662e595f88003020427d800f066a00940ea800106aa03543e0835b011a068c00685c316aa059c33a81530e36132442890e100b1000600080d901660094233808103120754041818f11b604f41a680db12fe007427d800f066a09a433a8169019a4daa06cc0250102003c000818908ce0a9406d88da8003020c06c8001004a0b641a6808109f6003c19a86752bb2054c87e40d98b86058c01282d901063ff45aa81d5272a119c31c834d04e20a54a029097076209542b98677032103368a983fb17b1032e03680068107003c9db8083004a119c065808108b2285a065cffd16aa020c04084fb001e0cd40ea80cb0aca064c1ec90e10199032e065808109f600940418b5507b203c408b8ffd001e0cd40ea80cd21c20de412a40cd804a392a065c1d516aa3ff42b981930106009404084fb001e0cd41ec90e11c95020e007835f004a119c31c80810196170c5aa801108ba17d40418dbe819704e401284670102003c50b80db01b2032c0d982a48197020400e8025099a1bb40664081801e009445b81952e0200740b080cb03da19d404081b3052a088407e805b25ba4fac1cf8a1081fb5c043a080cb004a0d5433a8195003a020423381610c7206cc07e814d08b903f6b808741004a19d40ca801d010202cc233816102c611440e040cb832a00340ca801d001e0094b80816706be08cc14a81dd01fa103c4a18543118e24141c6846701661d0445b83350cea19dc11b869f0482032c0fb81a88483341c1c08cb68467065400e802504650776007835f2e0205840ca8097066a00949dd81dd000206cc23380cb029b053426640cb804a00041c681952e0205840d980b302c61d040ea80110ad6032c0e0c1530381077650081dc847719dc145423783aa0d3458c42338cea0206007823300020754a2383e92e02059c0a980811dcd08ce007823305725c02119c153045b00bc11380068443003403840f781ee081e10382d881ef0824110810505b219bc2ed81c30e623e4c322865b0f96154c4c893d10c8a036c1e4802501ee2de2110c4cb05b1087e135875684375ad4398409f813e0cea104c66f0dbd081e0e181e6840b081c39841f3838609bc30f804c80e719bc1378072816f02dc39841ed869a02b20d7c1af1a2504fea0880f301be322409f80df19120e4467241eb85121cc20d8c01d06f6040636081e300fe00740e180f306da1ef4087804d020206c451185b504123a4c45381eb06960a4410641eb8e621dcc36f41b181e60134134801d2e3e1cc43ab86de820303cc08786b90d820e8c080841f0f7a1534ad281b083c7131c00e837a80e30224078406f80de01c2042c06f01090776037823a839b01bc193419780de092a09dc06f0275005600a8196814f01bc05341c1802a33ea0c6c06f0319049e0378126837701bc1ba41b3802a33420d8c0150b79067e0378b2682030054080418f80de2ca20c3c01508790616037905c82f701bc379415f80de0b4a0aec0150fe5056e037821e82af01bc52c413d802a1472098c06f140d04be0378936825b01bc545412380de3c3208ec06f15190466037929e822f00545214111802a1ada087c06f1d29043600a8576817f005405f410980de) (q (ReplayFast.packedGroup 6 0x4ae400f406188ce1f142f883f50885007e01684670c161e440f387c5003a07844ef934f162e007a002c02d08ce079c031800500c20282002c02d003a31acb1c8063000a00a40e68089052a021a016c60b001a0244049863b1f1a15ac2b185f5005a009400e807916620fcc04189bb00e100b600780930c76182c0488f8d0bea0a5411d8789051e034c22081b70cea027401680f1151202bc09e402d8c16024c14a863b01223e3414781b700c6027402d8b210c92500c016409d801a170a049c00f0c160034337810a81230da404887c707aa0a641ca80fd0be20fc405b409180c2018c337809d06be024c048846509ca13bc0b892f51362132c3b485488127018404982a4813b01841528287064608ec22388da80c3182c0304087841e2cdc1064063801a19bc731860b04a24cb40bb817108aa230446d801d18d5018600688c280473c1c928820c803b054c05880630046007404e8061063e00cc7b180ad277e021a056d74d01cd027604e801d01be054c05880630046013c0568033035e0a7c0e58c110592559c60440ad8152360469d80bd037235d2054c77f277d02760a9809d009e01ac01b80b1004601a425084a5019200cc79d818507f601646c0409d803a037c0a980b100c6008c030831f254a00cc7b182c700d2039c9be808786923602030c9ed244100c60198d81017a00c43d893cf018624cc1a240319b02257405e402d931e033a015c315109d007e006866f04e205ea006c00d00820464a7e800d003b0004015401b932a07fa006c67527d6006c006834d00020134087802d0036003433795bd00020134128801d05be003c324825f101a238400f402d8cde021c7f9401f8066037c1d28606803b006c006834d00020134087808726d50036018801b001e00341af93eb02a2052c00f866f0c9201340ab802d003a1f142a6845f098e0a544a58221145628440e88d2d14a6096200ec01b006201349f5801f001e00744fa852d1dce09a45fd40318002006a00fc01d001a1b1a00dc00d00364fac6358675003e007404b803103ce117cb1c82a50502067c337802924020272018c01f2e3a006c9f58c6b0cea007c33782a5050200c4adb809d00c2480204ec0ad1ed101866358061003d00c600d93eb18d60a941408675003e00c40148061a4de4972018c66f0139007e026801ba7d6006c14f95b7003619d43378c6b247a106c515826907ce1924111822500c240ea00dd3eb052a0944635923d0152198c339807f27a600c400f801b045e43aa054cc6b247a09440548c6b247a00a414a801d1cb2022410740a9852e013c00f84a5249900c6523801f806200143378a0d0152192400f91d504b246e200fd4290cea007a054d1d301f250a204fc20704a21f4a03cd63928160a3a039c17d0fee1f8c976812080cb0014032807325ca0012039c005023200949624037904200e4002803701d10196015839a806f01cc01c80a923a6027ca598097006e036415e917900ca09cc03c891c80cb0af403240d9807212aa032c0a923a645e42f19091006e027ca5987950c9201940a3810311be207c99383912371028e3ca80c9054901e62f1807904e608e440f88df104a1f8c0518f01075646e2039c039000a03640ba839b212201cc02740d98072001406c80e9a122169c25540d98072001405491d3013e52cc01b80d9239e03a48dc875501da11e48e540eda96612ac14094db06c20ba402740e981b2473c01b80a923a6027ca5991790bc652dc1f683a70fc61d1c3a782731022475495b84ab05be5a849ea40d9806e02a48e9809f29664744027847b23720bc44058811101a21d43f188e10802472c0a4814f065d027e06c879f013d03668e98261237101ce0be91b8807350d4002c005202600e49e8901e807300e406c8fbb006e17f48c2858d000a404c810804f04fa243c4058811101a21d43f188e100e640747f480e91fee24747ab827320364b7480a85a507c240641fb8401202d03a62fe918500e63fa4027902101b23eec2c68281000e23943a8817d202e269417440d9800a4fac8094073800a53548094039800a59e48094005800a407c32d8005203e01ccb4e825101b20b7c01c90212036127c6de40d980e6001407b901e80e700e4810901b093e001480f82d90a821d1c0398fbb03ea21bc45e85190306001a039c00503e6407a01cc005203e0b6401c854d203500e601c84a1009d00e601c901b000a196c80f403980720014039901e8073001480f82eb00fe40742c28fbb1f0e21cc3f28039000e1bd47fb400587d600141308006800b404c0278005203612840748dbc800b404c002934d204100160349013000a406424d804e800b01fc809858b009e0364b6d88731026001400340e985ea001a06cc0290a9a12dc266820302b2246a067cc0d182618c45ef40c1844e457205bd6890389029e534833f0601021e14a820c8067021c2a68032810f02dc6878cff0066132c68b85cb0e3e01b401280df0c36029c043845f03ca342a053c0330996345c03480c1019e242c67f85cb004a029c073871f00da02dc68794850d3e1dc40828006819f02dc6878cff0da2029c38f806d0066009406f861b0ffe22ac42c87ed085603b40d284b30926126c06740c180d202dc6878cff1a2e1b442e580a719b600cc01280df1a323edc3d294430271029e67f8033004a) (ReplayFast.packedGroup 6 0x79c02d801f004231ec18b803d298a000c07b80310d8e328405283512d8e018c0eb9247185a0a44029405b807a007c0108c7b062e328401885c5298a000c36380a500da5b1c830854d02a63b8445980d0807b006400f802118f60c5c65080310f5a02940018d41168e071cb0b8c37052206340419302804300c4052801f000603dc1e3807b2d8e018c1368c8900da19440128097005602cc0174019804a007a00ad2390469002eb5a96c6800715343de80f300b60054005877106da1dbca0887350e66006403f803d0d9212b42cf802129fe078ca7580fb1e32078409f81730005008600587710f7a1dbc00c9411002a008403c403d80161dc400c87bd0ede504400a8079020200860468271011e022c46d401983ce0054015400b8016005603c801906da265c3088619007a191410f8ccf002900660548079007a191410f805b2d8e4f4430c86110136079c3de82110ee6111400c80210232061c498875b017e0244032836e815302a402d94170136079c03c80f304d20a041d4824481531ef4a0b807904e228e426380a88137070ca0b80790f7a026c13881e3147202a60a0803c813701e4148826903861dc403f941100b603cc13c80df00ce29ea03cc0a300f25c7c01440798f7a01e439c941101521db203cc02901361ef403c81e703861dc43ba805b2d8e50b416b80672065026e0f381c301e6013402d96c7177a018c18e4065929e0e3c6634059823e0162028c06b00c90126024809b00a102ae1e7822504ad01060208149029e04c420981568153166c104864502b9029e1288028810b35042e58084814308fc4b3409d8f92308204cc357063d025612880a2800300042084093800207aa048c001040901be000806e811300040cb4087800204ea042c00101b9014e0008052810700040ed40818002057a03dc0010e4101e6000844a80ef00042b840758002369a038c00120f1019e000908a80c7000489740618002423202fc00116b90176000840480b3000403d4051800201da025c00100e901260008ba0807b000436f403b80023612018c001193d00b60008d9480570004398402980021c12013cc27127a01f2011c0010435007e000837a80072844522830107ce28ac0708181000500760c5811280273fcc3a8800f8e7626ba006c0eb00be00ec23a8126800b02ac23a8050800300342658005001a0d6c0078013006200740008d3b003e032a009c005001e00cc19a93bb017900360068005001e00cc19a800101be186c05480132d2a0f4c42f885d120a23e401684c7010a00340028335001e00cc00080df0152004c30d969507a6217c482885d11f200b4263802b001a001419a800f0066000406f80a90026186cb4a83d310be241442e88f9005a117c43187ed0046009c01486a500b100b66c08d83074a05bc0344013801a00140078033066a000406f80a90026117c0168d3a80270014007800101be186c00e800d00660cd423384c700d2047c00983d3007a217c4828029005702ec05c85cb2a0d00a6002800f0066000406f861b066a0074233801307a6218c3f684c7004e00a40dc8d5c8053001400780330002037c30d833507a6218c3f68230804f08c46b14013898e1ddc3d880bb1a7e358c6bb8ca10e061664666400d800a003c01980130f6e1ec4b4a80bb1b0203cc22f806901be358c00e8d3f098e00340368d77125611ba009c005001e00cc33a83350cde00ac22f8025003a037c263861b07a6217c451802900d200f400683eb24f20fccb3c94b11256004c2b28a2d0952124427d8aed144d003600e80250cea117c006808303361534013403d898e00140078033013203ba014c005001e00cc19a802b004a037c30d83d310c61fb422f821d074a00a48b7402b800a003c0198335001a00ac0ea9395009233b401e834d193a0e1c10e404985e60fea015c005001e00cc19a802b069a4eec01ec005001e00cc05e8d8119961b4c1e08d3a805700ac0188d81193a0aec46c4031800a003c1508032805700ac06f8005001e00cc19a82fd043a039c1d280812d02012a015c21d01be00140078033066a039c457839d25220452014c03d004708c46b2401f80b622ba002c675000a0074635801f08ce1ba4092838d063e0224011802925ba003433782952cce149c04a834480531124006866f0c921dcc02e8d2114d228ac1528e1104a221d422d88df2076160495a4023800a007400f8467071a038c002801d18d6007c23386e901120494006866f25ba19d414a96670a4e073200fc01d024a079c2a68553003e01a41b7815501aa291a00fc4cb257254a2002c675003e0494002845f003e00740318c6b005619dc0248143006200a414a806100ce008c29690a100b61332033c00d014d018600e801f001a2292014c66f14560034534802918d60a9446080a104e60f9c16f891c80930324002808908be00cc661833d198900c600f831e80571144002401f800a007c31c8066803f001400f802a805b00cc06f93bb017a01b4018402b800a117c031800f0689007e22a800d0cde236c0158270800b0034305866f04e2007c19a800500c6012460281cd018a003c1ad803312ba304200fc4670996007400f8c6b2c720da423381e70f8a19d400680252572131c0f089df269e2c5c041853d2b6e10fc1b7401facf20c1c002c67508ce0074016800500c2))) (q (ReplayFast.packedGroup 6 0x15941f9400d800a0c1c348859f001a000c1b1400d800a00aca6a801505b20b34138400b801a002c01c400d802a08941119001123a417a005c0150332089c8f2891d22f50016410802300160012004c09f0012005471b400580460064002801300520f5400f801d00420bd40d38041001900760028021003e0bd400c831b0019004e00280210032008c148801d1ce2007c17b82f50025007e00a822c803b001401b400d802a0032002c019000a0d5c014400f802a00b4113802e800b008c00a801905fa00140078c6900d1003e08d84631df65332002c0150032070cade82df04be2034470881110e20bf418d834f1fe600c40078005000210547c09429045212945438f8f18d227ac7f740198066006401483070d22008c00a89df1efa077c0e98135026e4b9c0318787007a011c121401980660c1c16f8023002a007c1668fe9050e00d44ed80151fd20064a1480ab008609c45208213159600ec00e81b2807714aca7f863c806b01ec000401f802a166400f4031806208640604031802a193a011c03100560a740518251006a008400a803b00fe008c0d3819d000208744de8970807700c4015829d006a00de0108015027a0bd4006c00d044e189a01ac03106ae00aa018c031002a014c015869f269e077c4bf803480670054010803b009e0bd47c94031802a074c015402d9f7e40f478b8ffa803301dc00ac821002a054c0228019009e00c401082f5005a3bb2018c105008a00a4015801905be25bc0358153002a00dc02280a7165a2044027803f00320b940398eec802b0e14022802b02a600cc05394350032089410b83430042005408284c9006206840268019008a00b60158105005900c61398031095501160a9831e80770bb40324031850200be9118049214900b64b780288033054c0288335044a208446685a700ae00bc1768021010600ac01480810142190c00a81111001005600095b680271c6c46c400da19608647f0400580264daa000c01f098e000401980290056001400f8025000600540e1802d16be08f413880fb000200a400a801f00060094002802d1542070c015803316be08f4138809702d20b3c77d849100320cd4b63800d00da194482a807500d1003600680d6805b5b1c1168153002b000401980290056001400f802500065b1c00a8b5f154207c477d823d02d6006401683a51b52369466b8daf067a5a62016cb99172a25b4b4c8b9a803302141d28060802b5b1c033802e8003007c0128003002a0214b8f80710002051200ac01f285a007c00a971f00410056002801f000600646668c11007635dc00a829118b1005631583390266224c0fe86db1086082c477926900f9001600f802500065b1c2e58005002a5c7c010834700ba01a436391e702a6418446c806d00b1005600f82010f5a00142e5801f00065b1c00a81c72c2e00c4b8f8291005a316a018c5cb003e5b1c00c8031005a000c60940318132001200ac0050b96007cb638019002a5c7c001802d02110056002801f00065c7c148803101fe00542638044802b18ac0108347002900c6002801f2e3e00842e596c7006100b60188020800b007c01280df2d8e007c0158005005a00cc3d885cb004a000c0e48079074a0d2440b816d03f62184477894d0096047404380f480970d24375402d80661ec42e58025000602241a483d3102e217c43181fb120a1fb4025823100be022c016405f8066021c02f802e80970d24001808b0095001601987b10b96007c0128003000a0224036834907a6012c42f8905011702d403440058066007c0028335004a341453780de800b007cb63806d098e00cc014802b0b960094001834901163b8c537812d023a08f477d8169059e123c072800523b9022e263800310be241411a8045016a031a03cc5cb00f1018e031805281070cd418f4079ad8e00ba03bc1bf2499018eaf5805a809b1acc6de4049923a461a013c35b0041006612880a30017002c0f780208017002c37880a72d8e002400c87572e3e119a00cc019004e0cd40048fe8804f002c378800904a200a401396eb285a1332013c25100520a0c01388db06ae06f401090e100c6007a013c25100520a0c0ef809f04a20b2c01e805b0842014a00cc283131a06d40d5825102a6002402d81e906621e2497380288017094401496b504a200a401381530092002c004825100324dac132804d13650126013802506a20124005809f00ee0332024c153004f00241288095004e5c540248079042a04641c284670eae47ec12685b70ae60b747c4801a80930274013d6c7001257547f496c7013e0024128811907ca5cc417280490c02009a03cc03d137d002e128800b00510196177821c8033027c004800b1fe500260048019013e398a031c0030509010614391308033094414080a280130944020802906ae094402080090052018c1ae8019024612b4109406384a201041a8802880b70bfc17c80208083029c004804104a201340ec803d13be074c02d842105fd00261288029014600f414482870011006e181919b0041002602983d707aa002400d802080b75c54b4f805a807b0134153854d007a01340b2806311b500f60268165007a014c6108787049e0e0a031c0a301b6119a02dc6c700a728341838020807b1ce43df800305b21dac02681bb28b100c61d5802e804301a400f802118f6) (q (ReplayFast.packedGroup 3 0x3cb3c80128023001c010806f04e2001400a8305004206c4209834d004a00ac049925d050e236c7c4801108cd0056003802100de09c4087801303620d3402a401380420014182400fa7d200c2006d6790609001e00290e1000e01fc113903280170b7c00a88232b7a00240fc93e9101600c440f806f001d000e16c8003020d001e0028015000e0bd41718fd0800b0014348800b0019001600294d50016008400a81a70459003600296c3002e5062005c00527d60014006802906ae00a40f382d9014609cc16f94d5002a3fa40cc8249001500360068357063e0036015800d038609c411e834d00560a0c00281511506) (ReplayFast.packedGroup 2 0x2070c002800300350006000800500b500060088029000e00841ac80072d8e002400080050042002c006800e801700a4010834b014609cc002800d060a002c09781b100a9002e0108001001500460038027000e004400096c704a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35384 : (runProg 6 (evenMask 217) (s35384,get4 s35384 0) p35384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h74 h76 h82 h84 h88 h94 h100 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z6790,(R u1 Z3 1)⟩,⟨(R u20 Z926 20),(R (R Z4480 u38 38) u102 102),(R Z7722 u94 94),(R u20 Z926 20)⟩,⟨Z1773,(R Z5380 u100 100),Z1773,Z1773⟩,⟨Z2768,Z6025,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3660,Z6934,(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),Z4718,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z5537,Z2107,Z2107⟩,⟨(R u49 Z2926 49),(R Z6168 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3858,(R (R Z7126 u74 74) u94 94),(R u104 Z394 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4888 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2352,(R (R Z5710 u100 100) u106 106),Z2352,Z2352⟩,⟨(R Z3096 u44 44),Z6462,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z690,Z4267,(R Z7441 u94 94),Z690⟩,⟨(R Z1496 u94 94),(R (R Z5160 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3242 63),Z6626,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,Z6828,(R u65 Z28 65)⟩,⟨(R u20 Z980 20),Z4539,Z7765,(R u20 Z980 20)⟩,⟨Z1821,Z5411,Z1821,Z1821⟩,⟨(R Z2803 u102 102),Z6064,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3708,Z6992,(R Z271 u38 38)⟩,⟨(R u88 Z1224 88),Z4767,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2154,(R (R Z5557 u38 38) u102 102),Z2154,Z2154⟩,⟨Z2972,Z6280,Z2972,Z2972⟩⟩,⟨⟨(R Z480 u12 12),Z3882,(R Z7167 u74 74),(R Z480 u12 12)⟩,⟨Z1375,(R (R Z5079 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2390,(R Z5735 u106 106),Z2390,Z2390⟩,⟨(R u108 Z3116 108),(R Z6510 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4302,(R Z7587 u94 94),(R u15 Z731 15)⟩,⟨Z1514,Z5190,Z1514,Z1514⟩,⟨(R Z2593 u82 82),(R Z5849 u106 106),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3263 127),Z6699,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z6848,(R u65 Z62 65)⟩,⟨Z1057,(R (R (R Z4594 u38 38) u102 102) u106 106),Z7841,Z1057⟩,⟨(R Z1919 u102 102),Z5452,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6106 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3756,(R (R Z7057 u74 74) u94 94),Z300⟩,⟨(R Z1256 u17 17),Z4822,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u108 Z2225 108),Z5607,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3009,Z6326,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),Z4036,Z7331,(R u79 Z555 79)⟩,⟨(R u20 Z1403 20),(R Z5108 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2454,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2454,Z2454⟩,⟨(R u127 Z3165 127),Z6539,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4384 u100 100),(R Z7639 u94 94),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5333 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2654 20),(R Z5959 u74 74),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u127 Z3295 127),Z6722,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z6882,(R u65 Z127 65)⟩,⟨(R u18 Z1094 18),Z4632,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 Z2065 104),Z5509,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2891 104),(R Z6135 u74 74),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z354,Z3813,(R Z7106 u74 74),Z354⟩,⟨(R u18 Z1290 18),Z4858,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2328,Z5661,Z2328,Z2328⟩,⟨(R u127 Z3050 127),Z6412,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4156 u38 38) u102 102),Z7371,(R u79 Z645 79)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R (R Z5792 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3214,Z6571,Z3214,Z3214⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4434 u38 38) u102 102),Z7682,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z5994,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3376,(R Z6745 u74 74),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3473,Z6809,(R u1 Z9 1)⟩,⟨Z962,Z4498,(R Z7730 u94 94),Z962⟩,⟨Z1787,(R (R Z5384 u38 38) u102 102),Z1787,Z1787⟩,⟨(R Z2778 u38 38),(R Z6030 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3666,Z6942,(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),Z4726,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),(R (R (R Z5542 u38 38) u100 100) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6246,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3862,(R Z7133 u74 74),Z406⟩,⟨Z1341,Z4896,Z1341,Z1341⟩,⟨Z2360,(R Z5716 u100 100),Z2360,Z2360⟩,⟨Z3101,Z6482,Z3101,Z3101⟩⟩,⟨⟨Z706,(R Z4275 u100 100),Z7451,Z706⟩,⟨Z1502,(R (R Z5164 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z6662,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R Z6833 u94 94),(R u65 Z32 65)⟩,⟨(R u20 Z990 20),(R (R (R Z4554 u38 38) u100 100) u102 102),Z7783,(R u20 Z990 20)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5419,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),Z6078,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z276,Z3719,Z7006,Z276⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4790 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2158 u44 44),(R Z5569 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2984,Z6287,Z2984,Z2984⟩⟩,⟨⟨Z484,Z3886,Z7294,Z484⟩,⟨Z1383,Z5086,Z1383,Z1383⟩,⟨(R Z2398 u102 102),Z5747,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3127 63),(R Z6520 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4316,Z7596,(R u15 Z741 15)⟩,⟨Z1518,Z5315,Z1518,Z1518⟩,⟨(R u49 Z2610 49),Z5862,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),Z6704,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z6855,Z88⟩,⟨Z1071,(R (R Z4602 u38 38) u102 102),Z1071,Z1071⟩,⟨Z1977,Z5463,Z1977,Z1977⟩,⟨Z2859,(R Z6112 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R Z7064 u74 74),(R u15 Z320 15)⟩,⟨Z1264,Z4834,Z1264,Z1264⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3015 u106 106),Z6339,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4126,Z7340,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u20 Z1412 20),Z5116,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2478 u40 40),(R (R Z5771 u100 100) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3182,Z6548,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z761 15),Z4402,Z7643,(R u15 Z761 15)⟩,⟨Z1622,Z5339,Z1622,Z1622⟩,⟨(R u20 Z2666 20),Z5968,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨(R u127 Z3300 127),Z6729,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z6889 u74 74),Z139⟩,⟨(R u88 Z1105 88),(R Z4660 u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5514 u106 106),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u88 Z2898 88),(R Z6147 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3826,(R Z7110 u74 74),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),(R Z4864 u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2338,(R Z5671 u100 100),Z2338,Z2338⟩,⟨(R u127 Z3061 127),Z6440,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4170,Z7392,(R u79 Z656 79)⟩,⟨Z1456,Z5143,Z1456,Z1456⟩,⟨(R u113 Z2529 113),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3224,Z6588,Z3224,Z3224⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4452,(R Z7688 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5363 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z5999,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3394,Z6767,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z6818 u94 94),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4510,Z7737,(R Z966 u84 84)⟩,⟨Z1808,(R (R Z5388 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2788,Z6042,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z238 65),Z3683,Z6972,(R u65 Z238 65)⟩,⟨(R u88 Z1210 88),(R Z4758 u100 100),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2135,(R Z5548 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6255,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z7139 u74 74),(R u1 Z426 1)⟩,⟨Z1357,Z4902,Z1357,Z1357⟩,⟨(R Z2369 u38 38),(R (R Z5720 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3108,Z6491,Z3108,Z3108⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4280 u38 38) u102 102),Z7484,(R (R Z720 u74 74) u94 94)⟩,⟨Z1506,(R Z5174 u106 106),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5822 u106 106),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3253 127),Z6667,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3540,(R Z6838 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1037,(R Z4568 u100 100),Z7795,Z1037⟩,⟨(R Z1892 u38 38),Z5423,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),Z6088,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z287,Z3737,Z7023,Z287⟩,⟨Z1235,Z4799,Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z5587,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2990,Z6298,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z529 15),Z3986,Z7303,(R u15 Z529 15)⟩,⟨Z1392,Z5094,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5752,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),(R Z6524 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4340,Z7619,(R u79 Z745 79)⟩,⟨Z1525,(R Z5320 u106 106),Z1525,Z1525⟩,⟨(R u113 Z2624 113),Z5869,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3271 63),Z6710,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,Z6862,(R u1 Z101 1)⟩,⟨Z1076,(R (R Z4610 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u104 Z2004 104),(R (R Z5475 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2881 u24 24),(R Z6123 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7070 u74 74),(R u79 Z335 79)⟩,⟨Z1274,Z4845,Z1274,Z1274⟩,⟨Z2300,(R Z5636 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3024 63),Z6344,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4136,(R Z7344 u94 94),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1426 76),Z5125,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5779 u100 100),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3195,Z6558,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z768 15),Z4418,Z7649,(R u15 Z768 15)⟩,⟨(R Z1630 u24 24),(R (R Z5343 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,Z5983,Z2684,Z2684⟩,⟨Z3320,(R Z6735 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3639,(R Z6898 u74 74),(R u76 Z172 76)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4692,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5523 u38 38) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 Z2902 104),(R Z6156 u74 74),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z380,Z3830,(R Z7116 u74 74),Z380⟩,⟨(R u18 Z1303 18),(R (R Z4870 u38 38) u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2342,(R (R Z5678 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3071,(R Z6450 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4180,Z7415,(R u79 Z660 79)⟩,⟨Z1471,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3228 u94 94),Z6595,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u20 (R u18 Z876 18) 20),Z4460,(R Z7696 u94 94),(R u20 (R u18 Z876 18) 20)⟩,⟨(R Z1737 u38 38),Z5369,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z6014,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3412,Z6776,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,Z6823,(R u65 Z24 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R (R Z4520 u38 38) u102 102),Z7755,(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z1813 u100 100),(R Z5399 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2797,(R Z6058 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z250,Z3699,(R Z6986 u94 94),Z250⟩,⟨(R u88 Z1217 88),Z4763,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2144,(R (R Z5553 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6270,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R Z7149 u74 74),(R u65 Z450 65)⟩,⟨Z1366,Z5075,Z1366,Z1366⟩,⟨(R Z2374 u38 38),(R (R Z5724 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3112,(R Z6498 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z726 15),Z4290,(R Z7567 u94 94),(R u15 Z726 15)⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R Z5843 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),Z6692,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,Z6844,(R u1 Z42 1)⟩,⟨(R Z1046 u17 17),(R Z4578 u100 100),Z7815,(R Z1046 u17 17)⟩,⟨Z1897,(R (R Z5434 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6094,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3742,Z7034,(R Z296 u102 102)⟩,⟨Z1247,Z4815,Z1247,Z1247⟩,⟨(R u108 Z2218 108),(R (R Z5599 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2998,Z6310,Z2998,Z2998⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4006,Z7324,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1396 20),Z5103,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),(R Z6532 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4372,(R Z7633 u94 94),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5329,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z5915,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3291 127),Z6716,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z6873,(R u65 Z116 65)⟩,⟨Z1084,(R (R Z4618 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u104 Z2010 104),(R (R Z5479 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6128 u74 74) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R (R Z7096 u74 74) u94 94),(R u79 Z344 79)⟩,⟨Z1285,Z4853,Z1285,Z1285⟩,⟨Z2319,(R Z5653 u100 100),Z2319,Z2319⟩,⟨(R u63 Z3036 63),(R Z6406 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4146,(R Z7352 u94 94),(R u15 Z621 15)⟩,⟨Z1433,(R Z5131 u106 106),Z1433,Z1433⟩,⟨(R u49 Z2511 49),(R Z5788 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,Z6563,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z787 79),Z4424,Z7658,(R u79 Z787 79)⟩,⟨(R Z1655 u94 94),Z5351,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5988 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3326,(R Z6739 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3645,Z6920,(R u1 Z200 1)⟩,⟨Z1145,Z4710,Z1145,Z1145⟩,⟨Z2095,(R Z5532 u100 100),Z2095,Z2095⟩,⟨Z2912,(R Z6162 u74 74),Z2912,Z2912⟩⟩,⟨⟨Z390,Z3847,(R (R Z7120 u74 74) u94 94),Z390⟩,⟨Z1307,(R (R Z4875 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨(R Z3092 u44 44),Z6455,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z682,Z4260,Z7424,Z682⟩,⟨Z1492,(R Z5156 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),Z6618,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4470,(R Z7709 u94 94),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5373 u38 38) u100 100) u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2745 113),Z6019,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3420,(R Z6782 u94 94),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z6791,(R u1 Z4 1)⟩,⟨Z934,(R Z4486 u106 106),(R Z7727 u94 94),Z934⟩,⟨Z1774,(R Z5381 u100 100),Z1774,Z1774⟩,⟨Z2775,Z6026,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3661,(R Z6935 u94 94),(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),Z4720,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z5538,Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z6234,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3859,(R (R Z7127 u74 74) u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1338 u74 74) u82 82),Z4892,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2354,(R Z5713 u100 100),Z2354,Z2354⟩,⟨(R Z3097 u44 44),Z6472,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z691,Z4268,(R Z7442 u94 94),Z691⟩,⟨(R Z1497 u94 94),(R (R Z5161 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3244 63),Z6627,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R Z6829 u94 94),(R u65 Z29 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4542,Z7766,(R u20 (R u18 Z984 18) 20)⟩,⟨Z1822,Z5413,Z1822,Z1822⟩,⟨(R Z2804 u102 102),Z6067,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3710,Z6997,(R Z272 u38 38)⟩,⟨(R u88 Z1228 88),Z4785,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2155,(R (R Z5558 u38 38) u102 102),Z2155,Z2155⟩,⟨Z2977,Z6282,Z2977,Z2977⟩⟩,⟨⟨(R Z481 u12 12),Z3883,(R Z7169 u74 74),(R Z481 u12 12)⟩,⟨Z1376,(R Z5081 u106 106),Z1376,Z1376⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5736 u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u108 Z3117 108),(R Z6511 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4306,Z7588,(R u15 Z732 15)⟩,⟨Z1515,Z5191,Z1515,Z1515⟩,⟨Z2594,(R Z5851 u106 106),Z2594,Z2594⟩,⟨Z3264,Z6700,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,Z6850,(R u65 Z65 65)⟩,⟨Z1063,(R (R (R Z4596 u38 38) u102 102) u106 106),Z7849,Z1063⟩,⟨(R Z1920 u102 102),(R (R Z5455 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6107 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R Z7058 u74 74),(R u15 Z308 15)⟩,⟨(R Z1259 u17 17),Z4823,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2241,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2241,Z2241⟩,⟨(R Z3012 u106 106),Z6334,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4038,(R Z7332 u94 94),(R u79 Z556 79)⟩,⟨(R u20 Z1405 20),Z5110,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5768 u100 100) u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3166 127),Z6540,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4386 u38 38) u102 102),(R Z7640 u94 94),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5334,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2656 20),(R Z5960 u74 74),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨(R u127 Z3297 127),Z6723,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z6883,(R u65 Z128 65)⟩,⟨(R u18 Z1095 18),Z4636,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 Z2066 104),Z5510,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2892 88),(R Z6136 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z364,Z3814,(R (R Z7107 u74 74) u94 94),Z364⟩,⟨(R u18 Z1293 18),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2329,Z5662,Z2329,Z2329⟩,⟨(R u127 Z3051 127),Z6426,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4158,Z7375,(R u79 Z646 79)⟩,⟨Z1452,(R Z5138 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3215,Z6577,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4436 u38 38) u102 102),Z7684,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5359,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z5995,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3378,(R Z6746 u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z6814,(R u1 Z12 1)⟩,⟨Z963,Z4500,(R Z7731 u94 94),Z963⟩,⟨Z1788,(R (R Z5385 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2779 u38 38),(R Z6031 u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z6943,(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),Z4754,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2131 u106 106),(R (R Z5544 u100 100) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),Z6248,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R Z7134 u74 74),(R u1 Z408 1)⟩,⟨Z1343,Z4899,Z1343,Z1343⟩,⟨Z2361,(R (R Z5717 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u108 Z3105 108),Z6483,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z712,(R Z4276 u100 100),Z7458,Z712⟩,⟨Z1503,Z5166,Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z5817 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),Z6663,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R Z6835 u94 94),(R u65 Z34 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R (R Z4556 u38 38) u100 100) u102 102),Z7791,(R (R u20 Z995 20) u24 24)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5420,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6079,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z281,Z3722,Z7007,Z281⟩,⟨(R u88 Z1232 88),Z4795,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2159 u44 44),(R Z5571 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,Z6290,Z2986,Z2986⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z3939 u38 38) u102 102),(R Z7296 u94 94),(R Z485 u12 12)⟩,⟨Z1388,Z5087,Z1388,Z1388⟩,⟨(R (R Z2399 u102 102) u106 106),Z5748,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3128 63),(R Z6521 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4320,Z7602,(R u79 Z742 79)⟩,⟨Z1519,Z5316,Z1519,Z1519⟩,⟨(R u113 Z2621 113),Z5863,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3268 63),Z6706,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z6859,(R u1 Z90 1)⟩,⟨Z1072,(R (R Z4604 u38 38) u102 102),Z1072,Z1072⟩,⟨Z1989,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1989,Z1989⟩,⟨Z2860,(R Z6118 u74 74),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7065 u74 74),(R u79 Z328 79)⟩,⟨Z1265,Z4836,Z1265,Z1265⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5621 u38 38) u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3016 u106 106),Z6340,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4128,Z7341,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1421,(R Z5117 u100 100),Z1421,Z1421⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5772 u100 100) u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3190,Z6554,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z762 15),Z4406,Z7644,(R u15 Z762 15)⟩,⟨(R Z1627 u24 24),Z5340,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2667 20),Z5970,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3316,Z6730,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z6890 u74 74) u94 94),Z141⟩,⟨(R u88 Z1106 88),Z4674,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5517,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6148 u74 74),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3827,(R Z7112 u74 74),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,(R Z4866 u100 100),Z1298,Z1298⟩,⟨Z2339,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3062 127),Z6442,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4174,Z7395,(R u79 Z657 79)⟩,⟨Z1464,Z5144,Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3225 u94 94),Z6590,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4454,(R Z7691 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,(R (R Z5364 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6006,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3395,(R Z6768 u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z6819,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4512,Z7739,(R Z967 u84 84)⟩,⟨Z1809,(R (R Z5389 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2790,Z6050,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z6978,(R u65 Z239 65)⟩,⟨(R u88 Z1211 88),(R (R Z4759 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2141,(R Z5550 u100 100),Z2141,Z2141⟩,⟨(R u113 Z2952 113),Z6256,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R Z7142 u74 74),(R u65 Z446 65)⟩,⟨Z1362,Z4903,Z1362,Z1362⟩,⟨(R Z2370 u38 38),(R (R Z5721 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u108 Z3109 108),(R Z6494 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z721 u94 94),Z4282,Z7485,(R Z721 u94 94)⟩,⟨Z1507,(R Z5175 u106 106),Z1507,Z1507⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5824,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3254 127),Z6672,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z6839,(R u1 Z39 1)⟩,⟨Z1038,(R Z4572 u100 100),Z7805,Z1038⟩,⟨(R Z1893 u38 38),(R Z5424 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6090,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,Z3738,Z7024,Z290⟩,⟨Z1236,Z4802,Z1236,Z1236⟩,⟨(R Z2212 u44 44),(R (R Z5589 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,Z6302,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z531 15),Z3994,Z7304,(R u15 Z531 15)⟩,⟨Z1393,(R Z5095 u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6526 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4356,Z7622,(R u79 Z746 79)⟩,⟨Z1526,Z5323,Z1526,Z1526⟩,⟨(R u113 Z2632 113),Z5871,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3272 63),Z6711,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3601,Z6870,(R u1 Z103 1)⟩,⟨(R u18 Z1081 18),(R (R Z4612 u38 38) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2006 104),(R (R Z5476 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6124 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R (R Z7071 u74 74) u94 94),(R u79 Z340 79)⟩,⟨Z1277,(R (R Z4850 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2303,Z5639,Z2303,Z2303⟩,⟨(R u63 Z3025 63),Z6346,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4138,(R Z7349 u94 94),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1427,Z5127,Z1427,Z1427⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5783 u100 100),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3196,Z6559,Z3196,Z3196⟩⟩,⟨⟨(R Z784 u12 12),Z4419,Z7650,(R Z784 u12 12)⟩,⟨(R Z1631 u24 24),(R Z5345 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2694 u100 100),(R Z5985 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3321,(R Z6736 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3641,(R Z6899 u74 74),(R u76 Z178 76)⟩,⟨Z1129,Z4694,Z1129,Z1129⟩,⟨Z2083,(R Z5525 u106 106),Z2083,Z2083⟩,⟨(R u88 Z2903 88),(R Z6158 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3831,(R Z7117 u74 74),(R u88 Z382 88)⟩,⟨Z1304,(R (R Z4872 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2343,(R (R Z5679 u38 38) u102 102),Z2343,Z2343⟩,⟨Z3073,(R Z6451 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z669,Z4182,Z7417,Z669⟩,⟨Z1473,(R (R Z5150 u100 100) u106 106),Z1473,Z1473⟩,⟨(R u113 Z2534 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3229 u94 94),Z6599,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),Z4462,(R Z7702 u94 94),(R u20 (R u18 Z877 18) 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5370,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2739 113),Z6015,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3415,Z6777,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,Z6825,(R u65 Z25 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4526 u106 106),Z7756,(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z1814 u100 100),(R Z5402 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2800 u102 102),(R Z6059 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z261,Z3703,(R Z6988 u94 94),Z261⟩,⟨(R u88 Z1218 88),Z4764,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,(R (R Z5554 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6271,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7159 u74 74),(R u65 Z452 65)⟩,⟨Z1369,Z5076,Z1369,Z1369⟩,⟨Z2377,Z5728,Z2377,Z2377⟩,⟨(R u108 Z3113 108),(R Z6499 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4294,Z7577,(R u15 Z727 15)⟩,⟨Z1511,Z5185,Z1511,Z1511⟩,⟨(R u113 Z2572 113),(R Z5846 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),Z6695,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3559,Z6845,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1048 u17 17),(R Z4586 u100 100),Z7837,(R Z1048 u17 17)⟩,⟨Z1911,Z5441,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6095,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3745,Z7035,(R Z297 u102 102)⟩,⟨Z1248,(R Z4816 u100 100),Z1248,Z1248⟩,⟨(R u108 Z2219 108),(R Z5601 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3002,Z6311,Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4007,Z7328,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1398,Z5104,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z6534,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4374,(R Z7634 u94 94),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5330 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z5955,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3292 127),Z6719,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z6878,(R u65 Z117 65)⟩,⟨Z1085,(R (R Z4620 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u104 Z2013 104),(R (R Z5480 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2886,(R Z6130 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3774,(R Z7097 u74 74),(R u79 Z346 79)⟩,⟨Z1286,Z4854,Z1286,Z1286⟩,⟨Z2321,(R (R Z5654 u38 38) u102 102),Z2321,Z2321⟩,⟨(R u63 Z3037 63),(R Z6408 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4150 u100 100),Z7356,(R u15 Z622 15)⟩,⟨(R u76 Z1436 76),Z5134,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2515 49),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,Z6566,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z788 79),Z4426,Z7674,(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5352,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z5990,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3352,(R Z6740 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3651,(R Z6921 u94 94),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z4712,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R (R Z5533 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u49 Z2917 49),(R Z6163 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3848,(R (R Z7122 u74 74) u94 94),(R u88 Z391 88)⟩,⟨(R u18 Z1308 18),Z4882,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2348,Z5706,Z2348,Z2348⟩,⟨Z3093,Z6456,Z3093,Z3093⟩⟩,⟨⟨Z683,Z4262,Z7431,Z683⟩,⟨Z1493,(R (R Z5157 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),Z6619,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z917,(R Z4474 u100 100),(R Z7711 u94 94),Z917⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5374 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2750,Z6022,Z2750,Z2750⟩,⟨Z3452,Z6783,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R Z6807 u94 94),(R u1 Z5 1)⟩,⟨Z935,Z4492,(R Z7728 u94 94),Z935⟩,⟨Z1783,(R (R Z5382 u38 38) u102 102),Z1783,Z1783⟩,⟨(R Z2776 u38 38),Z6027,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3663,Z6936,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),Z4722,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,Z5539,Z2109,Z2109⟩,⟨(R u49 Z2929 49),Z6242,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3860,(R Z7128 u74 74),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z4893,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2355,(R Z5714 u100 100),Z2355,Z2355⟩,⟨Z3099,Z6479,Z3099,Z3099⟩⟩,⟨⟨Z694,Z4270,Z7444,Z694⟩,⟨Z1499,(R (R Z5162 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3247 63),Z6659,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z6830 u94 94),(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4546,Z7767,(R u20 (R u18 Z985 18) 20)⟩,⟨Z1828,Z5414,Z1828,Z1828⟩,⟨(R Z2805 u102 102),Z6070,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3716,Z6998,(R Z273 u38 38)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4786,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2156,(R Z5567 u106 106),Z2156,Z2156⟩,⟨Z2978,Z6283,Z2978,Z2978⟩⟩,⟨⟨(R Z482 u12 12),Z3884,(R Z7170 u74 74),(R Z482 u12 12)⟩,⟨Z1381,Z5083,Z1381,Z1381⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5737 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3119,(R Z6518 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z735 15),Z4310,Z7591,(R u15 Z735 15)⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z5852 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),Z6702,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z6852,(R u65 Z68 65)⟩,⟨Z1065,(R (R Z4598 u38 38) u102 102),Z7850,Z1065⟩,⟨(R Z1922 u102 102),(R Z5457 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6108 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,(R Z7060 u74 74),(R u15 Z309 15)⟩,⟨(R Z1260 u17 17),Z4825,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u108 Z2274 108),(R Z5613 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3013,Z6335,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z557 79),Z4042,Z7333,(R u79 Z557 79)⟩,⟨Z1407,Z5111,Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5769 u100 100) u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3175,Z6546,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4388 u38 38) u102 102),(R Z7641 u94 94),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5336,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,Z5966,Z2664,Z2664⟩,⟨(R u127 Z3298 127),Z6727,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R Z6885 u74 74),(R u65 Z129 65)⟩,⟨Z1096,Z4640,Z1096,Z1096⟩,⟨(R u104 Z2076 104),(R Z5511 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6139 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3817,(R Z7108 u74 74),(R Z374 u24 24)⟩,⟨Z1294,(R (R Z4861 u100 100) u106 106),Z1294,Z1294⟩,⟨Z2330,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3056 127),Z6434,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4162 u106 106),Z7385,(R u79 Z647 79)⟩,⟨Z1453,(R (R Z5139 u38 38) u102 102),Z1453,Z1453⟩,⟨(R u113 Z2527 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3217,Z6579,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z793 79),Z4440,Z7685,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5361,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),Z5996,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3380,(R Z6747 u74 74),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3491,Z6815,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z964 u84 84),Z4502,Z7733,(R Z964 u84 84)⟩,⟨Z1789,(R (R Z5386 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2781,(R Z6032 u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3670,Z6944,(R u65 Z233 65)⟩,⟨Z1167,Z4756,Z1167,Z1167⟩,⟨(R Z2133 u106 106),(R Z5546 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6250 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R Z7135 u74 74),(R u1 Z414 1)⟩,⟨Z1344,Z4900,Z1344,Z1344⟩,⟨Z2364,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2364,Z2364⟩,⟨Z3106,Z6486,Z3106,Z3106⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4278 u38 38) u102 102),Z7459,(R (R Z718 u74 74) u94 94)⟩,⟨Z1504,(R Z5172 u106 106),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5818 u106 106),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3251 127),Z6664,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z6836 u94 94),Z35⟩,⟨Z1023,(R (R Z4562 u100 100) u106 106),Z7793,Z1023⟩,⟨Z1871,(R Z5421 u100 100),Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6086,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z284,Z3733,Z7010,Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4797,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,Z5577,Z2189,Z2189⟩,⟨Z2988,Z6291,Z2988,Z2988⟩⟩,⟨⟨Z512,Z3978,Z7297,Z512⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨(R (R Z2400 u102 102) u106 106),Z5749,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3137 63),(R Z6522 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4334 u38 38) u102 102),Z7604,(R u79 Z743 79)⟩,⟨Z1520,(R Z5317 u100 100),Z1520,Z1520⟩,⟨(R u113 Z2622 113),Z5866,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),Z6707,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z6860,(R u1 Z91 1)⟩,⟨Z1074,(R (R Z4606 u38 38) u102 102),Z1074,Z1074⟩,⟨(R Z2001 u40 40),(R Z5469 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2870,(R Z6119 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7066 u74 74),(R u79 Z331 79)⟩,⟨Z1267,Z4838,Z1267,Z1267⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z5623 u38 38) u102 102),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R Z3017 u106 106),Z6342,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z608 76),Z4132,Z7342,(R u76 Z608 76)⟩,⟨(R u76 Z1423 76),(R (R Z5118 u38 38) u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z5773 u100 100) u106 106),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3191,Z6555,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z766 15),Z4408,Z7646,(R u15 Z766 15)⟩,⟨(R Z1628 u24 24),Z5341,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2668,Z5978,Z2668,Z2668⟩,⟨Z3317,(R Z6732 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3635,(R Z6891 u74 74),(R u20 Z160 20)⟩,⟨Z1112,Z4676,Z1112,Z1112⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5521,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6154 u74 74),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,(R Z7114 u74 74),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1299 18),(R (R Z4868 u38 38) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2340,(R (R Z5676 u38 38) u102 102),Z2340,Z2340⟩,⟨(R u127 Z3063 127),Z6446,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4176,Z7396,(R u79 Z658 79)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨(R u113 Z2531 113),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3226 u94 94),Z6591,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4456,(R Z7693 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1735 u38 38),Z5365,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2732 113),Z6007,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3397,Z6769,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z6820,(R u65 Z22 65)⟩,⟨Z969,(R Z4514 u100 100),Z7740,Z969⟩,⟨Z1810,(R Z5390 u106 106),Z1810,Z1810⟩,⟨Z2792,Z6051,Z2792,Z2792⟩⟩,⟨⟨Z244,Z3686,Z6979,Z244⟩,⟨(R u88 Z1212 88),(R Z4761 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2142,(R (R Z5551 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u113 Z2953 113),Z6258,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7144 u74 74),(R u65 Z447 65)⟩,⟨Z1363,Z5073,Z1363,Z1363⟩,⟨Z2371,(R (R Z5722 u38 38) u102 102),Z2371,Z2371⟩,⟨Z3110,(R Z6495 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4286 u106 106),Z7486,(R (R Z722 u74 74) u94 94)⟩,⟨Z1508,(R Z5176 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2568 113),Z5836,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3255 127),Z6690,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z6840,(R u1 Z40 1)⟩,⟨(R Z1044 u17 17),(R Z4574 u100 100),Z7812,(R Z1044 u17 17)⟩,⟨(R Z1894 u38 38),Z5427,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6091,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z294,Z3739,Z7031,Z294⟩,⟨Z1239,Z4812,Z1239,Z1239⟩,⟨(R Z2214 u44 44),Z5594,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2992,(R Z6306 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3998,Z7305,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),(R Z6530 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4360,Z7629,(R u79 Z747 79)⟩,⟨Z1553,Z5327,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z5872,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3273 63),(R Z6713 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,Z6871,(R u1 Z104 1)⟩,⟨(R u18 Z1082 18),(R (R Z4614 u38 38) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2007 104),(R (R Z5477 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6126 u74 74) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R Z7079 u74 74),(R u79 Z341 79)⟩,⟨Z1282,Z4851,Z1282,Z1282⟩,⟨Z2304,Z5648,Z2304,Z2304⟩,⟨(R u63 Z3030 63),Z6347,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4140,(R Z7350 u94 94),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1430 76),(R Z5128 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),(R Z5784 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,Z6560,Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4420,Z7651,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u88 Z1649 88),Z5348,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),(R Z5986 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3324,(R (R Z6737 u74 74) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3642,Z6917,(R (R Z190 u84 84) u100 100)⟩,⟨Z1141,Z4696,Z1141,Z1141⟩,⟨Z2084,Z5528,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6159 u74 74),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3832,(R (R Z7118 u74 74) u94 94),(R u104 Z383 104)⟩,⟨(R u18 Z1305 18),(R (R Z4873 u38 38) u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2344,(R Z5689 u106 106),Z2344,Z2344⟩,⟨Z3082,(R Z6452 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z671,Z4186,Z7419,Z671⟩,⟨Z1490,(R Z5152 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),Z6607,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z4466,(R Z7704 u94 94),(R u20 (R u18 Z878 18) 20)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5371,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2743 113),Z6016,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3417,Z6778,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,Z6826,(R u65 Z26 65)⟩,⟨(R u20 Z978 20),Z4530,Z7758,(R u20 Z978 20)⟩,⟨(R Z1815 u100 100),Z5404,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2801,Z6062,Z2801,Z2801⟩⟩,⟨⟨Z268,Z3704,(R Z6989 u94 94),Z268⟩,⟨(R u88 Z1222 88),Z4765,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2146,(R (R Z5555 u38 38) u102 102),Z2146,Z2146⟩,⟨Z2961,Z6278,Z2961,Z2961⟩⟩,⟨⟨(R Z455 u74 74),Z3880,(R Z7160 u74 74),(R Z455 u74 74)⟩,⟨Z1370,Z5077,Z1370,Z1370⟩,⟨Z2378,(R Z5732 u106 106),Z2378,Z2378⟩,⟨(R u108 Z3114 108),(R Z6502 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4298,(R Z7584 u94 94),(R u15 Z728 15)⟩,⟨Z1512,Z5188,Z1512,Z1512⟩,⟨(R u113 Z2573 113),(R Z5847 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),Z6696,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,Z6846,(R u1 Z44 1)⟩,⟨Z1051,(R Z4588 u100 100),Z7839,Z1051⟩,⟨Z1912,(R (R Z5445 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6098,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3746,(R Z7055 u74 74),(R Z298 u102 102)⟩,⟨Z1251,(R (R Z4817 u38 38) u102 102),Z1251,Z1251⟩,⟨(R u108 Z2223 108),Z5604,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3004,Z6312,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4014 u38 38) u102 102),Z7329,(R u79 Z550 79)⟩,⟨(R u20 Z1399 20),(R Z5105 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),Z6535,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4376,(R Z7635 u94 94),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5331 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z5956,Z2645,Z2645⟩,⟨(R u127 Z3293 127),(R Z6720 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z6880,(R u65 Z118 65)⟩,⟨Z1086,(R Z4624 u106 106),Z1086,Z1086⟩,⟨Z2029,Z5484,Z2029,Z2029⟩,⟨(R u104 Z2888 104),(R Z6131 u74 74),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z349,Z3793,(R Z7098 u74 74),Z349⟩,⟨Z1287,Z4855,Z1287,Z1287⟩,⟨Z2326,(R Z5656 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z6410,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4152 u100 100),Z7359,(R u15 Z632 15)⟩,⟨(R u76 Z1439 76),Z5135,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2518 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,Z6567,Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4430 u100 100),Z7675,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5353 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),Z5991,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3372,(R Z6742 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3654,Z6924,(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),Z4714,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R Z5535 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z6164 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3849,(R (R Z7124 u74 74) u94 94),(R u104 Z392 104)⟩,⟨Z1318,(R Z4883 u106 106),Z1318,Z1318⟩,⟨Z2349,Z5707,Z2349,Z2349⟩,⟨(R Z3094 u44 44),Z6459,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z688,Z4264,Z7432,Z688⟩,⟨(R Z1494 u94 94),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),Z6620,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u20 Z922 20),(R Z4476 u100 100),(R Z7719 u94 94),(R u20 Z922 20)⟩,⟨Z1765,(R (R Z5375 u100 100) u106 106),Z1765,Z1765⟩,⟨Z2753,Z6023,Z2753,Z2753⟩,⟨Z3455,Z6784,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z6808,(R u1 Z8 1)⟩,⟨Z961,Z4494,(R Z7729 u94 94),Z961⟩,⟨Z1786,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1786,Z1786⟩,⟨(R Z2777 u38 38),Z6028,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3665,Z6937,(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),Z4724,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2122,Z5541,Z2122,Z2122⟩,⟨(R u49 Z2930 49),Z6243,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3861,(R Z7131 u74 74),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z4894,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2358,(R Z5715 u100 100),Z2358,Z2358⟩,⟨(R u108 Z3100 108),Z6480,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z695,(R Z4274 u100 100),Z7450,Z695⟩,⟨Z1501,(R (R Z5163 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5815 u38 38) u102 102),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3248 127),Z6660,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R Z6831 u94 94),(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4550,Z7770,(R u20 (R u18 Z986 18) 20)⟩,⟨Z1834,Z5417,Z1834,Z1834⟩,⟨Z2806,Z6071,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3718,Z6999,Z275⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4788,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2157 u44 44),(R Z5568 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2981,Z6286,Z2981,Z2981⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z7171 u74 74),(R Z483 u12 12)⟩,⟨Z1382,Z5084,Z1382,Z1382⟩,⟨(R Z2397 u106 106),Z5743,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3124,(R Z6519 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z739 15),Z4312,Z7594,(R u15 Z739 15)⟩,⟨Z1517,Z5313,Z1517,Z1517⟩,⟨(R u49 Z2598 49),Z5860,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),Z6703,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3579,Z6854,(R (R Z87 u74 74) u82 82)⟩,⟨Z1070,(R (R Z4600 u38 38) u102 102),Z7852,Z1070⟩,⟨Z1923,Z5460,Z1923,Z1923⟩,⟨Z2855,(R Z6110 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3760,(R Z7062 u74 74),(R u15 Z317 15)⟩,⟨Z1262,Z4827,Z1262,Z1262⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5615 u100 100),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3014 u106 106),Z6338,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z599 76),Z4046,Z7339,(R u76 Z599 76)⟩,⟨(R u20 Z1409 20),Z5114,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2477 u44 44),(R (R Z5770 u100 100) u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3177,Z6547,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),Z4400,(R Z7642 u94 94),(R u15 Z760 15)⟩,⟨Z1606,Z5337,Z1606,Z1606⟩,⟨(R u20 Z2665 20),Z5967,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨(R u127 Z3299 127),Z6728,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z6886 u74 74),(R u65 Z130 65)⟩,⟨(R Z1100 u24 24),(R Z4654 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5512 u38 38) u102 102),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6140 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3823,(R Z7109 u74 74),(R Z375 u40 40)⟩,⟨(R u18 Z1296 18),(R Z4862 u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2331,(R Z5668 u100 100),Z2331,Z2331⟩,⟨(R u127 Z3057 127),Z6438,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4164 u106 106),Z7387,(R u79 Z648 79)⟩,⟨Z1455,(R Z5141 u106 106),Z1455,Z1455⟩,⟨(R u113 Z2528 113),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3220,Z6587,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z794 79),Z4450,Z7686,(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z5998,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3392,Z6764,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6817,(R u65 Z19 65)⟩,⟨(R Z965 u84 84),Z4506,Z7735,(R Z965 u84 84)⟩,⟨Z1791,(R (R Z5387 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2783,Z6038,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R Z6971 u94 94),(R u65 Z237 65)⟩,⟨Z1181,Z4757,Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z5547 u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),Z6254,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R Z7136 u74 74),(R u1 Z415 1)⟩,⟨Z1355,Z4901,Z1355,Z1355⟩,⟨Z2367,(R (R Z5719 u38 38) u102 102),Z2367,Z2367⟩,⟨(R u108 Z3107 108),Z6487,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4279 u38 38) u102 102),Z7476,(R Z719 u74 74)⟩,⟨Z1505,(R Z5173 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2549 49),(R Z5819 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3252 127),Z6666,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R Z6837 u94 94),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4564 u100 100) u106 106),Z7794,Z1025⟩,⟨Z1885,(R (R Z5422 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2821 63),Z6087,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z285,Z3735,Z7013,Z285⟩,⟨(R u88 (R Z1234 u84 84) 88),Z4798,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2203,Z5583,Z2203,Z2203⟩,⟨Z2989,Z6292,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z524 15),Z3980,Z7299,(R u15 Z524 15)⟩,⟨Z1390,(R (R Z5093 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2401,Z5750,Z2401,Z2401⟩,⟨(R u63 Z3139 63),(R Z6523 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4336 u38 38) u102 102),Z7606,(R u79 Z744 79)⟩,⟨Z1522,(R (R Z5318 u38 38) u102 102),Z1522,Z1522⟩,⟨(R u113 Z2623 113),Z5868,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3270 63),Z6708,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z6861,(R u1 Z92 1)⟩,⟨Z1075,(R (R Z4608 u38 38) u102 102),Z1075,Z1075⟩,⟨(R Z2002 u40 40),(R (R (R Z5474 u38 38) u102 102) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6120 u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R Z7067 u74 74),(R u79 Z334 79)⟩,⟨Z1268,(R (R Z4840 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2295,(R Z5634 u106 106),Z2295,Z2295⟩,⟨Z3018,Z6343,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4134,(R Z7343 u94 94),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1424,(R Z5120 u106 106),Z1424,Z1424⟩,⟨(R u104 Z2494 104),(R Z5775 u100 100),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3194,Z6556,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z767 15),Z4410,Z7648,(R u15 Z767 15)⟩,⟨Z1629,(R Z5342 u100 100),Z1629,Z1629⟩,⟨Z2678,Z5982,Z2678,Z2678⟩,⟨Z3318,(R Z6733 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3637,(R Z6895 u74 74),(R Z163 u12 12)⟩,⟨(R u88 Z1118 88),Z4680,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5522 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6155 u74 74),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,(R Z7115 u74 74),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1302 18),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2341,(R (R Z5677 u38 38) u102 102),Z2341,Z2341⟩,⟨Z3068,Z6448,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),Z4178,Z7413,(R u79 Z659 79)⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3227 u94 94),Z6592,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z4458,(R Z7694 u94 94),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1736,(R Z5366 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2733 113),Z6008,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3399,Z6775,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z6821,(R u65 Z23 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R (R Z4518 u38 38) u102 102),Z7745,(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z1812 u100 100),Z5393,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2794,Z6054,Z2794,Z2794⟩⟩,⟨⟨Z247,Z3697,Z6980,Z247⟩,⟨(R u88 Z1216 88),Z4762,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2143,(R (R (R Z5552 u38 38) u102 102) u106 106),Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6262,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R Z7146 u74 74),(R u65 Z449 65)⟩,⟨Z1364,Z5074,Z1364,Z1364⟩,⟨(R Z2372 u38 38),(R (R Z5723 u38 38) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3111 108),(R Z6496 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4288 u106 106),Z7487,(R (R Z723 u74 74) u94 94)⟩,⟨Z1509,(R Z5177 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2569 113),(R Z5839 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),Z6691,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3553,Z6842,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1045 u17 17),(R Z4576 u100 100),Z7814,(R Z1045 u17 17)⟩,⟨(R Z1896 u38 38),Z5430,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6092,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3741,Z7032,(R Z295 u102 102)⟩,⟨Z1242,Z4813,Z1242,Z1242⟩,⟨(R u108 Z2217 108),(R Z5598 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2995,(R Z6307 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4002,(R Z7321 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1395,Z5102,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),(R Z6531 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4370,Z7631,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5328,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z5882 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3274 63),Z6715,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,Z6872,(R u65 Z115 65)⟩,⟨(R u18 Z1083 18),(R (R Z4616 u38 38) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2009 104),(R (R Z5478 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6127 u74 74) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R Z7080 u74 74),(R u79 Z343 79)⟩,⟨Z1283,(R Z4852 u106 106),Z1283,Z1283⟩,⟨Z2318,Z5652,Z2318,Z2318⟩,⟨(R u63 Z3031 63),Z6402,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,Z4142,(R Z7351 u94 94),Z618⟩,⟨(R u76 Z1432 76),(R (R Z5129 u38 38) u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2510 49),(R Z5785 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,Z6562,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),Z4422,Z7657,(R u79 Z786 79)⟩,⟨(R u88 Z1650 88),Z5350,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5987 u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3325,(R Z6738 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3644,Z6919,Z194⟩,⟨Z1142,Z4708,Z1142,Z1142⟩,⟨Z2086,Z5531,Z2086,Z2086⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6160 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3842,(R (R Z7119 u74 74) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1306 18),(R (R Z4874 u38 38) u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2345,(R Z5692 u106 106),Z2345,Z2345⟩,⟨Z3086,Z6454,Z3086,Z3086⟩⟩,⟨⟨Z676,Z4258,(R Z7423 u94 94),Z676⟩,⟨Z1491,(R Z5153 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z4468,(R Z7706 u94 94),(R u20 (R u18 Z879 18) 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5372,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6018,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3418,Z6781,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z6827,(R u65 Z27 65)⟩,⟨(R u20 Z979 20),Z4538,Z7763,(R u20 Z979 20)⟩,⟨Z1817,Z5408,Z1817,Z1817⟩,⟨(R Z2802 u102 102),Z6063,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3706,(R Z6990 u94 94),(R Z270 u38 38)⟩,⟨(R u88 Z1223 88),Z4766,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2153,(R (R Z5556 u38 38) u102 102),Z2153,Z2153⟩,⟨Z2965,Z6279,Z2965,Z2965⟩⟩,⟨⟨Z478,Z3881,(R Z7162 u74 74),Z478⟩,⟨Z1371,(R Z5078 u100 100),Z1371,Z1371⟩,⟨Z2384,(R Z5734 u106 106),Z2384,Z2384⟩,⟨Z3115,(R Z6503 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z730 15),Z4300,(R Z7585 u94 94),(R u15 Z730 15)⟩,⟨Z1513,Z5189,Z1513,Z1513⟩,⟨(R u113 Z2575 113),(R Z5848 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),Z6697,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3572,Z6847,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1053,(R (R Z4592 u38 38) u102 102),Z7840,Z1053⟩,⟨(R Z1918 u102 102),(R Z5447 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z6099,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3749,(R Z7056 u74 74),(R Z299 u102 102)⟩,⟨Z1254,(R Z4819 u106 106),Z1254,Z1254⟩,⟨(R u108 Z2224 108),Z5606,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3006,Z6318,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4016 u38 38) u102 102),Z7330,(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5106 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z6538,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4378,(R Z7637 u94 94),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5332,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z5958 u74 74),Z2647,Z2647⟩,⟨(R u127 Z3294 127),Z6721,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z6881,(R u65 Z126 65)⟩,⟨(R u18 Z1093 18),Z4628,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 Z2064 104),(R Z5493 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2889 88),(R Z6132 u74 74),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,Z3810,(R Z7104 u74 74),Z353⟩,⟨Z1288,Z4857,Z1288,Z1288⟩,⟨Z2327,Z5659,Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6411,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4154 u38 38) u102 102),Z7361,(R u15 Z634 15)⟩,⟨(R Z1442 u84 84),Z5136,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5791 u38 38) u102 102),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3211,Z6568,Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4432 u100 100),Z7677,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5354 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z5992,Z2700,Z2700⟩,⟨Z3375,(R Z6744 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3658,Z6929,(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),Z4716,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,Z5536,Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z6166 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3854,(R (R Z7125 u74 74) u94 94),(R u88 Z393 88)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4887 u106 106),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2351,(R (R (R Z5708 u38 38) u100 100) u102 102),Z2351,Z2351⟩,⟨(R Z3095 u44 44),Z6460,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z689,Z4266,(R Z7440 u94 94),Z689⟩,⟨(R Z1495 u94 94),(R (R Z5159 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,(R (R Z5811 u38 38) u102 102),Z2541,Z2541⟩,⟨(R u63 Z3241 63),Z6623,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u20 Z925 20),(R (R Z4478 u38 38) u102 102),(R Z7720 u94 94),(R u20 Z925 20)⟩,⟨Z1770,(R Z5378 u100 100),Z1770,Z1770⟩,⟨Z2762,Z6024,Z2762,Z2762⟩,⟨Z3456,Z6789,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35384 ok35384)
