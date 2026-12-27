import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 1062926485121990668) (lf 57349)) (node (lf 1351843) (lf 9298023790048298139676) (lf 9002983993249698086980) (lf 1351843)) (node (lf 1071978770998018190) (lf 963883575726997582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 105015977771068) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 3195245) (lf 1098959680724336660) (lf 10403029131)) (node (lf 16040452263) (lf 131954818023468) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 105015977410568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 1098993770618060882) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46731190509573) (lf 1008919572671741987) (lf 9003074047650059616292) (lf 46731190509573)) (node (lf 33539064487963) (lf 8265105215404137693238) (lf 33539064487963) (lf 33539064487963)) (node (lf 138553499295900) (lf 1004406080929234964) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513900345000124) (lf 97860293378056) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186389) (lf 1008916277358231568) (lf 882808885621522488) (lf 103914386186389)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1004421475300212774) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 7231862344203410636812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3490127) (lf 747678905762365460) (lf 1335431)) (node (lf 10847144912192639614982) (lf 138548935098396) (lf 8707836095766389784658) (lf 10847144912192639614982)) (node (lf 50033618214931) (lf 9298239990318203011150) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 972885278027612228) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887652990688889487364) (lf 3342709) (lf 801730897383931940) (lf 9887652990688889487364)) (node (lf 11289920815357227327522) (lf 123151745450028) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14564384969) (lf 120952655151112) (lf 14564384969) (lf 14564384969)) (node (lf 140754200461528) (lf 129749620686943) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838659603) (lf 8264843985735028801552) (lf 9002857875967457067046) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1135017069743407162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942040) (lf 1062930883168428052) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105567) (lf 129749620293640) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 9150512881256066826256) (lf 1062958370958917688) (lf 8117414157133615939724)) (node (lf 12027736546106338197510) (lf 117661166649428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1004411579963850794) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 7231889365801174908940) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 945837291111645204) (lf 10000375941)) (node (lf 102816082649227) (lf 9150593952646429409308) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 9150593984532266614870) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 990900776048754758) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 3359103) (lf 90166933258276) (lf 9731956871)) (node (lf 16443138197) (lf 8265006131814288850990) (lf 16443138197) (lf 16443138197)) (node (lf 121510733373595) (lf 1004393985764278284) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 972854491231649800) (lf 16846119099) (lf 16846119099))) (node (node (lf 14496743572) (lf 1116971880478507024) (lf 1062942977796014122) (lf 14496743572)) (node (lf 16980091067) (lf 9298276008120105762874) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 1004410480049553444) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1098986069003108360) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 9150593946049359642640) (lf 1099008059235991608) (lf 1319055)) (node (lf 118760746303684) (lf 1135030264822464608) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 1004411580500721714) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 1062926485121597452) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8707745989688981749780) (lf 13355835527)) (node (lf 59927477723173) (lf 1008908577555300396) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762974726248130400518164) (lf 122609640030271) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 111063493050442) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170764) (lf 11678277678) (lf 8117459195324550135844) (lf 87970662170764)) (node (lf 93696104730988573316399126) (lf 9150422830154240180278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555767837) (lf 1004423672578670604) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 90163711868936) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 8855274904083629555728) (lf 972875381952938034) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 927847081992372288) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 122606553202724) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 6272559594774731063308) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346513) (lf 8264961085922410414108) (lf 972880880585080892) (lf 4362346513)) (node (lf 129207314768011) (lf 16912449620) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554573168874) (lf 122609103093816) (lf 138554573168874) (lf 138554573168874)) (node (lf 3211577) (lf 8117459182130410602508) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548869) (lf 3293509) (lf 6272631656766815633428) (lf 548869)) (node (lf 1351717) (lf 981894680399265820) (lf 1062957271447568452) (lf 1351717)) (node (lf 7583948817) (lf 1117005965339295822) (lf 7583948817) (lf 7583948817)) (node (lf 7584211053) (lf 1062972120223285308) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 3342701) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 1581231) (lf 688172) (lf 1581231) (lf 1581231)) (node (lf 9076798001593970114710) (lf 107758515421192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 118754235899992) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243039678052057092) (lf 1008926174237950042) (lf 846767993437749286) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 9298167919530025418806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 891794096455729172) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 972875381952888840) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730843) (lf 113259361976336) (lf 972880879511109688) (lf 121508719730843)) (node (lf 11953940565910645915652) (lf 14362935382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1062972118746890278) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 7969732107153134878732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 9002758786880050085908) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 9150512887853136592924) (lf 1062964968028962898) (lf 12282290311)) (node (lf 102158438020455122562727954) (lf 1008926169741606996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 107764958167108) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 3424633) (lf 7453286336677250744356) (lf 702640716170477700)) (node (lf 12282388627) (lf 1117010363385823276) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 14966128648) (lf 16711950553) (lf 16711950553)) (node (lf 8389615707) (lf 134155384815720) (lf 8389615707) (lf 8389615707))) (node (node (lf 1499287) (lf 783705503087034384) (lf 8707755006783841157158) (lf 1499287)) (node (lf 68723839311931) (lf 136351925076026) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564909216) (lf 1099000914557960212) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056415) (lf 909830483788398600) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 1008885487811330064) (lf 115455700910136) (lf 270359)) (node (lf 113812943986823) (lf 136352864600148) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266891) (lf 1004423674591936554) (lf 8255266891) (lf 8255266891)) (node (lf 3227941) (lf 765688909446594572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3293529) (lf 1062930883168108564) (lf 13221666949)) (node (lf 837765199679471754) (lf 9298275991627431346204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 9298167939321234718810) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 122608834904134) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 3473791) (lf 7305757420083579682852) (lf 11745222791)) (node (lf 16443023509) (lf 1117002670428586030) (lf 16443023509) (lf 16443023509)) (node (lf 8191345281055680184474) (lf 1004406080392364044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1098955282677071880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378251) (lf 8264925050528321617936) (lf 846770195413827626) (lf 1946378251)) (node (lf 139101174472861) (lf 963880284305670208) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 909832139095752740) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1062964968028782600) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 9298275985030361579536) (lf 8707746011679214305340) (lf 1269903)) (node (lf 14497161412) (lf 13825114190) (lf 14497161412) (lf 14497161412)) (node (lf 68726792429613) (lf 105015306682418) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440943) (lf 7453331359479384997900) (lf 3440943) (lf 3440943)))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 8707773011286746021908) (lf 891803995751956615)) (node (lf 11068532865973856059428) (lf 12885426220) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 103367511432038939215151174) (lf 122604941836296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 1062960569982378058) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 1638595) (lf 8117513238520078680100) (lf 5570453523)) (node (lf 135801968320663) (lf 1080973873946427446) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839366271999406669852) (lf 1062926485121916940) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 909817289648668680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237069837) (lf 105562780467216) (lf 8117414167024857743410) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 9150512907644345892928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 1098983323445657636) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 102265050841116) (lf 8707854098070271393852) (lf 10805813393)) (node (lf 1053962173196812426) (lf 136353804124246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211051) (lf 122610311200824) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 8117477196528920117260) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 7231862348601457147924) (lf 155659)) (node (lf 1315106069256880132) (lf 1135017067730141212) (lf 8707809067571555745862) (lf 1315106069256880132)) (node (lf 184725470298128) (lf 9298122896727891165262) (lf 184725470298128) (lf 184725470298128)) (node (lf 8657969257) (lf 891820484734795844) (lf 8657969257) (lf 8657969257))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7231889378995314442276) (lf 7453250302387237781643)) (node (lf 1581201) (lf 16107044908) (lf 1581201) (lf 1581201)) (node (lf 66526963769431) (lf 122608834625544) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 1099000919121363032) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220755) (lf 6862891436130552741904) (lf 7231970444888118886438) (lf 1220755)) (node (lf 138001394393259) (lf 864793388674187322) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 945837291984273428) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 103358120001544) (lf 1007727) (lf 1007727))) (node (node (lf 121508719763613) (lf 123154966773776) (lf 1098981670956531768) (lf 121508719763613)) (node (lf 109964384813188) (lf 16644636792) (lf 109964384813188) (lf 109964384813188)) (node (lf 1108016365720617126) (lf 860285396771553322) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277077) (lf 9002749775282748817420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 9002776801278559600660) (lf 2483101701)) (node (lf 1360036) (lf 1116978477548601372) (lf 9003002018643323879512) (lf 1360036)) (node (lf 981902380672499858) (lf 1080987063388209236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 1062972120760156228) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771370446980) (lf 3219847) (lf 8707664933691781955620) (lf 85771370446980)) (node (lf 133603213631667) (lf 1117015860944044076) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 134153237331976) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 666609712007053320) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 109960826814480) (lf 1062940778773151782) (lf 12282159239)) (node (lf 35738221912093) (lf 8265105217603160948794) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 860285396368900132) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 103361072824328) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 8265105194513416765456) (lf 118754235842616) (lf 221207)) (node (lf 118211393151111) (lf 1117010368754810966) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1062972119015325738) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 8707664920497642422284) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 7453331363877431509012) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 1116988373152940076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 9298240000213807661152) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549875) (lf 1098987173548294214) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 1008885487810928656) (lf 846766896878944292) (lf 1187857)) (node (lf 134152365310100) (lf 8855401021365870575662) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810525) (lf 891789698409218060) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 882786895388639240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 819734302656217104) (lf 8707755008982864412714) (lf 10537361555)) (node (lf 516155) (lf 1135017070146060352) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 945846088077295652) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 120953259130888) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 981870486713892892) (lf 891816087292264508) (lf 1564823)) (node (lf 12175328519692063694914) (lf 131955220676686) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314407980) (lf 1098983324385181746) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162419) (lf 846753702739410956) (lf 3162419) (lf 3162419)))) (node (node (node (lf 145136138895364) (lf 3309923) (lf 945837292588253204) (lf 145136138895364)) (node (lf 11142112669538808283150) (lf 1116998268757737516) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748167) (lf 90166329114632) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 972892974609006674) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 13825761358) (lf 972867686445547556) (lf 14161191059)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709890977949) (lf 860277698713649172) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653501) (lf 90166933094408) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 8265006115321614434320) (lf 9002893911361545863218) (lf 51131384569877)) (node (lf 565315) (lf 1116998268757901376) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 105014500982822) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 666609717644263436) (lf 3293443) (lf 3293443))) (node (node (lf 1581217) (lf 9150422815860589019164) (lf 9003074060844199149628) (lf 1581217)) (node (lf 100949364644899552838074382) (lf 136354072559706) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 882808887433527356) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 8707809035685718540300) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 8117306064141126238228) (lf 1204357)) (node (lf 1368103) (lf 119857237147676) (lf 1098987168515031110) (lf 1368103)) (node (lf 63227757764691) (lf 8855446074954330406990) (lf 63227757764691) (lf 63227757764691)) (node (lf 140753663541484) (lf 1004413780731969604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 24740957921293) (lf 3195253) (lf 8117333094534983532580) (lf 24740957921293)) (node (lf 1466419) (lf 1008919572671741996) (lf 1466419) (lf 1466419)) (node (lf 1549304248956297300) (lf 115455096930312) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1153058410315284696) (lf 1062972122370768988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220741) (lf 7600761199080276983824) (lf 7969840207837843128358) (lf 1220741)) (node (lf 7010609527555859234970) (lf 13423296570) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321697) (lf 990873288258060308) (lf 6510321697) (lf 6510321697)) (node (lf 115457138689183988937637950) (lf 115454224302088) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730829) (lf 927820693713305616) (lf 107759119401016) (lf 121508719730829)) (node (lf 1630279) (lf 1008919579651211342) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 882810541734133802) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391773) (lf 8707610877302113878028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 846758097833099284) (lf 4630618117)) (node (lf 58827831894059) (lf 8265123215508996046876) (lf 1098999263142936668) (lf 58827831894059)) (node (lf 51133264076883) (lf 8265123247394833252438) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 909835982755938374) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 3441021) (lf 891802890870915108) (lf 3154239499)) (node (lf 12685041813) (lf 6863008546213539004462) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 1004384090159480844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 846753699786227720) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942549) (lf 963849490866208784) (lf 882798990016839722) (lf 14563942549)) (node (lf 12953559227) (lf 9150593969139103825978) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 846766896274964516) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 945863679390810120) (lf 2105473) (lf 2105473))) (node (node (lf 516111) (lf 8265123208911926280208) (lf 1062970465587003448) (lf 516111)) (node (lf 8486466154191170060422) (lf 1117012567778066522) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 882810542271004722) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 891789696731381772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 7748515297854340235284) (lf 2617368583)) (node (lf 33538124898317) (lf 864793387331960876) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045637) (lf 105015306608690) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863588) (lf 1004418179181199434) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2214731785) (lf 10940022812) (lf 8117450188125295378468) (lf 2214731785)) (node (lf 65424633258023) (lf 9150666020136072118318) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 945832893937762316) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 1062930883167813640) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 7084387473004291375120) (lf 8707854088174666743850) (lf 12550627475)) (node (lf 1564859) (lf 123158187999296) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 990882084351082532) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 134148204068872) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 900815593455075356) (lf 8117513251714218213436) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 14630469716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 107764957872184) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 8117450174931155845132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885787659) (lf 3228009) (lf 990873288862040084) (lf 2885787659)) (node (lf 11745452199) (lf 13422460972) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 105015306240008) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 115455701016658) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 16107462768) (lf 8707854084876131860516) (lf 14161240211)) (node (lf 171531867463734) (lf 8265069186607118663734) (lf 171531867463734) (lf 171531867463734)) (node (lf 123160135155868) (lf 1004393986301149204) (lf 123160135155868) (lf 123160135155868)) (node (lf 139104664395965) (lf 846767993437601800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280076) (lf 13422952464) (lf 9002956961756329164850) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 8855446067257749012544) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 6272631652368769122316) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 864776895999770652) (lf 8707809066472044118084) (lf 303139)) (node (lf 131405532684431) (lf 138553498501216) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 1004413780195098684) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 9002983962463372509196) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1098955282677825548) (lf 90117)) (node (lf 1368227) (lf 13423050780) (lf 990899677141106756) (lf 1368227)) (node (lf 8781650092016033906830) (lf 981897974504915022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 103361073111100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 3244397) (lf 9003074038853966594068) (lf 11476770955)) (node (lf 96218744414351) (lf 136352864600108) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 103360468844552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122665) (lf 1098993765584724050) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1243008891726479364) (lf 1008919572671742019) (lf 6936741474914936373286) (lf 1243008891726479364)) (node (lf 67624059232307) (lf 9298140897932261146678) (lf 67624059232307) (lf 67624059232307)) (node (lf 1826911) (lf 882810540257738772) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 846774590507466760) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230805) (lf 1080973871396290576) (lf 891816085010481208) (lf 121506572230805)) (node (lf 1459221260487139394) (lf 9298276011418640646208) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986798631) (lf 1004423674323501094) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3178833) (lf 6936723450620822208532) (lf 1204363)) (node (lf 12282355879) (lf 7896134290838605381660) (lf 9002984000946279481426) (lf 12282355879)) (node (lf 63228026183699) (lf 9298276019115222040654) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 1004421477313478724) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 6936777502612443775012) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 136347495596076) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711885015) (lf 122610311200776) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 129757338239080) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 8855139796094808195088) (lf 7748515307749944885286) (lf 5838921751)) (node (lf 1548349) (lf 12482936890) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764448) (lf 1062972117538930708) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105535) (lf 134148203675656) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 9298086833846011674640) (lf 972888576092618808) (lf 8117414155484147122316)) (node (lf 12027736550504384708614) (lf 119860189937748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 909832139498405930) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 7305676342096147333132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 972858889278521364) (lf 11074117765)) (node (lf 129205167055019) (lf 9298167905236374257692) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 9298167937122211463254) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681444) (lf 1004423676470984774) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 3383707) (lf 1062939679261130788) (lf 13892722831)) (node (lf 12684927125) (lf 13423198254) (lf 12684927125) (lf 12684927125)) (node (lf 138003407855819) (lf 1004396184787566604) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 990868890009567240) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14496825494) (lf 1134986279256424464) (lf 7231970447087142141994) (lf 14496825494)) (node (lf 139100906021021) (lf 13423345728) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 891817740586237988) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 1098987168514752520) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 9298167898639304491024) (lf 7969876248729490063420) (lf 1564833)) (node (lf 13490503876) (lf 1117024662405972080) (lf 13490503876) (lf 13490503876)) (node (lf 62129722712109) (lf 1004413779524010034) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506477) (lf 1098955282677432332) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 59926403915789) (lf 1116994970222805036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 129755190755423) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 111057654505546) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 837769590745808950) (lf 8707755005684329529380) (lf 1204243)) (node (lf 100617327796375) (lf 13423263798) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 76972793782284) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 846766893925957640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 9150422809263519252496) (lf 990889780730855474) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 7896134310629814681664) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 1062954526426628132) (lf 7315693605) (lf 7315693605)) (node (lf 9482761497348356702400) (lf 666609714423037964) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830161) (lf 8855256896282189807644) (lf 8707836083671761879100) (lf 6509830161)) (node (lf 1053962173398212802) (lf 119861129461846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 115455096930360) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277113) (lf 891789699013197836) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 6567779561946705330196) (lf 90119)) (node (lf 1315075282931302404) (lf 1008916278163537948) (lf 1098986069003403332) (lf 1315075282931302404)) (node (lf 7584096273) (lf 8043744299713359953998) (lf 7584096273) (lf 7584096273)) (node (lf 7584211049) (lf 1098983325056270396) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476885643) (lf 3285391) (lf 6567806592340562624548) (lf 11476885643)) (node (lf 1433745) (lf 14362001452) (lf 1433745) (lf 1433745)) (node (lf 1777753) (lf 122608700391432) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 122610042863704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046450943836164) (lf 1080987063388209187) (lf 972868784883171366) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 9298276005921082507318) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1004411578487455764) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 97863514603528) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 9664364560) (lf 990895278289027128) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 14631370842) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1098983323579875366) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 8117306059743079727116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3293521) (lf 765693304271880212) (lf 1089541)) (node (lf 15503646887) (lf 981870486714220572) (lf 1098993765584797778) (lf 15503646887)) (node (lf 102158438020456222074355730) (lf 1080983764853276756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 107759119622212) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 3449251) (lf 7969795170742057713700) (lf 702640716170477700)) (node (lf 16308953267) (lf 1008926169741606956) (lf 16308953267) (lf 16308953267)) (node (lf 16711885001) (lf 129755190755336) (lf 16711885001) (lf 16711885001)) (node (lf 8389615675) (lf 1099008064269221996) (lf 8389615675) (lf 8389615675))) (node (node (lf 1761431) (lf 819734300642869264) (lf 9002956955159259398182) (lf 1761431)) (node (lf 33539064438813) (lf 138550948364346) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 1004393987374891044) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 945859281344233480) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 1080943082922999824) (lf 1062964968028782648) (lf 270351)) (node (lf 127008023060679) (lf 138551887888468) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 105014769811498) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 8707628891700623392780) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 1098959680723943444) (lf 13221798021)) (node (lf 1053944579064422562) (lf 819750793317302316) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 9298239996915272777818) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 1062958376529264710) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706439) (lf 3506559) (lf 7748479277853414228004) (lf 13892706439)) (node (lf 103366039732372) (lf 1135017068938100782) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029675162) (lf 882810539720867852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 738671705165299720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 9297942718657935556624) (lf 8707709972986590625834) (lf 3959660571)) (node (lf 16980091037) (lf 1008916280579457088) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 909817291058266148) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1098993765584617480) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 109961632120860) (lf 9002893916859104002108) (lf 1564827)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 122607492726834) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457327) (lf 7748479264659274694668) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188959098322862084) (lf 3162467) (lf 9002920916466635718676) (lf 1188959098322862084)) (node (lf 11068532865973856059404) (lf 105558753935404) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038939215151126) (lf 81370235961352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1062972121162809418) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 123158725419104) (lf 945846088681275428) (lf 10134659219)) (node (lf 855784546461073558) (lf 1135017069474971702) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839492374438441861148) (lf 1062972117002059788) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 945846087204503560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129505521677) (lf 7600923328666862616592) (lf 846774593460338738) (lf 51129505521677)) (node (lf 12953559201) (lf 9298086860234290741312) (lf 12953559201) (lf 12953559201)) (node (lf 16443613413) (lf 1098968476817285156) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 837755298235498524) (lf 9003002003250161090620) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 138552827412566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 129757338239032) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 9002920912068589207564) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 7305649324896429572116) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 113260167282716) (lf 8707854103567829532742) (lf 10773348923200854310916)) (node (lf 1513271053890732048) (lf 8265123242996786741326) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 13577380161132323242088) (lf 1004411581708681284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3482023) (lf 7305676355290286866468) (lf 1155085)) (node (lf 1974465) (lf 16643981356) (lf 1974465) (lf 1974465)) (node (lf 66526963769429) (lf 111063492804616) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 120953259155548) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312403) (lf 7084252365015470014480) (lf 7305757421183091310630) (lf 10537312403)) (node (lf 102816351084699) (lf 8265006138411358617658) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 107756703383560) (lf 1007711) (lf 1007711))) (node (node (lf 103914386137229) (lf 131951059927056) (lf 945863679390810168) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 16913072252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 122606955462698) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 747674507715854348) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 6936777493816350752788) (lf 4630585349)) (node (lf 1400875) (lf 1134992876326518812) (lf 1062968266563846232) (lf 1400875)) (node (lf 1089988771729391762) (lf 1117015860944044116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 1098986074036666436) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798148) (lf 3375485) (lf 9002812838871671652388) (lf 85771571798148)) (node (lf 133603213598867) (lf 1135030259721961516) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278171) (lf 134148203995144) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 738667307118723080) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 9664036880) (lf 1098969576328986662) (lf 14429642887)) (node (lf 68723839311917) (lf 9150566947541339553850) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 1062952873400696840) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 8855401004873196158992) (lf 1062968266563715128) (lf 221199)) (node (lf 8486466157489772093634) (lf 1135024767264325718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 1098983323848310826) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 9002812825677532119052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 846758100785922068) (lf 1543577607)) (node (lf 33538124898341) (lf 109963377033260) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610181) (lf 9298276029010826690656) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980582645) (lf 1098987168514957382) (lf 16980582645) (lf 16980582645))) (node (node (lf 9346855575561) (lf 1008885487811190800) (lf 8707709969688055742500) (lf 9346855575561)) (node (lf 134153036398740) (lf 8855446057362144362542) (lf 134153036398740) (lf 134153036398740)) (node (lf 53332555817045) (lf 1004411577950584844) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 945837291111350280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 7896026197850478526480) (lf 8707809052178392956970) (lf 10537361547)) (node (lf 516151) (lf 113262583201856) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1004418176631062564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 1062970465587003400) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 1008892084880769052) (lf 8707755018878469062716) (lf 1826967)) (node (lf 12175256455500754599946) (lf 136353267253326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 1099000916571226162) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277107) (lf 8707709956493916209164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 145136608681990) (lf 3342691) (lf 8707809040083765051412) (lf 145136608681990)) (node (lf 11142328850567594852390) (lf 1135012667535654956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415315) (lf 122606552645640) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 1004421478253002834) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 688163) (lf 8707836070477622345764) (lf 12013723795)) (node (lf 66524816023607) (lf 123157516910646) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 738671709124853780) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 1062939679260966920) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569869) (lf 8855301925681393827856) (lf 9002902918560800620594) (lf 51131384569869)) (node (lf 581699) (lf 1135012667535818816) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 122606687027238) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 8707529812508821061644) (lf 3318163) (lf 3318163))) (node (node (lf 1843361) (lf 9297996768450533867548) (lf 7969939303522319876164) (lf 1843361)) (node (lf 131405532717255) (lf 138553095848026) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1004410481660166204) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 9002956940865608237068) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 738671709728833556) (lf 1335429)) (node (lf 30239724199943) (lf 123155772080156) (lf 8707809069770579001418) (lf 30239724199943)) (node (lf 47834460741651) (lf 9150593980134220103758) (lf 47834460741651) (lf 47834460741651)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771))) (node (node (lf 24740957888517) (lf 3228021) (lf 765702103586127908) (lf 24740957888517)) (node (lf 32439284424723) (lf 1080977167783411756) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709622509769) (lf 122609640030216) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200477940) (lf 1098999263142862940) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537312389) (lf 702640712344371216) (lf 8117414160427787976742) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 981894682412531770) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 1004423673115541524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 118753161838600) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 7896134284241535614992) (lf 1062957271447273528) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 1080977173689270350) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361843598311524) (lf 882798991828877354) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440925) (lf 9002758782482003574796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 882786895388934164) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8855419025868775440412) (lf 1099008059235991656) (lf 90068884478223274941366282)) (node (lf 48933972369477) (lf 9150566962934502342742) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867123) (lf 1004413780866187334) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723147) (lf 3473789) (lf 909817289648832548) (lf 5301723147)) (node (lf 16443220147) (lf 7084369475098456277038) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439179) (lf 860277698176778252) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 882782497342062600) (lf 16846315707) (lf 16846315707))) (node (node (lf 10738647188) (lf 981863889644126224) (lf 891806189405798442) (lf 10738647188)) (node (lf 106115557187741) (lf 9298167921729048674362) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 1004406082002976804) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 972885277557686280) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8855419019271705673744) (lf 1098999263142838328) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1135026966287581274) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 882803389875388466) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 945832893065134092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764917767) (lf 3293533) (lf 7969876226739257507860) (lf 4764917767)) (node (lf 59927477723179) (lf 109963645501484) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995510293) (lf 12818571320) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 972888576562495562) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 100060054863916) (lf 882795693897973796) (lf 10035172900632860393480)) (node (lf 93696104730989123407855654) (lf 9298239972726016966702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 1004418175020449804) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 1098959680723648520) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 900822189719633936) (lf 1062942977796407338) (lf 14698111123)) (node (lf 1564855) (lf 131954281152576) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004423674189283364) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 1099008059235991560) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830097) (lf 8264925057125391384604) (lf 945859282820808764) (lf 2214830097)) (node (lf 129207314800843) (lf 15033172052) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 122608700391480) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 882782499758440460) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3309929) (lf 8707854076080038838292) (lf 5033271307)) (node (lf 11745452175) (lf 117661166649388) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415255) (lf 122607492284424) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 122609640210514) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 16644333688) (lf 9003001990056021557284) (lf 14161436819)) (node (lf 171531867521081) (lf 1008906378532257846) (lf 171531867521081) (lf 171531867521081)) (node (lf 1135030266232520860) (lf 1004396185324437524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104127525053) (lf 93462246801416) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663780156267462668) (lf 927851484065415184) (lf 9002983983354093436978) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 9150593972437638709312) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1004411579695415334) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 6567779557548658819084) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 8265006121918684200988) (lf 9002956971651933814852) (lf 319523)) (node (lf 1071978770998051014) (lf 136355548954736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 1004418178241675324) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 990868890815528972) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 9003074034455920082956) (lf 155653)) (node (lf 1400995) (lf 927851484870721564) (lf 8707854102468317904964) (lf 1400995)) (node (lf 7584096335) (lf 1008919572671791182) (lf 7584096335) (lf 7584096335)) (node (lf 1974385) (lf 122608163815484) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3260781) (lf 6936723459416915230756) (lf 13624254603)) (node (lf 131403384971407) (lf 138551887888428) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 122608163454984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 1099000918718709842) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981046450943836164) (lf 123156241842260) (lf 9002776811174164250662) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 8855446061760190873654) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 882786897200971796) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 891810587452260360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186381) (lf 1117002668415320080) (lf 909830483788398648) (lf 103914386186381)) (node (lf 1459212463387459588) (lf 13826064462) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 105014501376038) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 7453223273088327909388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3211601) (lf 7231871355800711905300) (lf 1335435)) (node (lf 11745419399) (lf 8265069172313467502620) (lf 990907373722501202) (lf 11745419399)) (node (lf 102158438020456222141603906) (lf 981902372551442516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 990899676537126980) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 3375481) (lf 7231925407792333471780) (lf 86321394720907)) (node (lf 11289920815357025861650) (lf 138546787287084) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136904298930377) (lf 12818645000) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615731) (lf 134153237332072) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237139) (lf 9150287701274697891856) (lf 8707745999584586399782) (lf 1237139)) (node (lf 35738222026797) (lf 123157785346106) (lf 35738222026797) (lf 35738222026797)) (node (lf 9445746397716005191840) (lf 1098983322371915796) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056439) (lf 882808885621522440) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 963849490866536464) (lf 972892974139195448) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 123158724870228) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 1004413778987139114) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 7969759128750899150860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 990873288056438804) (lf 13221601413)) (node (lf 129204361715851) (lf 9150666010240467468316) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995624981) (lf 9150666042126304673878) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681428) (lf 108864469794886) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222795) (lf 3408255) (lf 1098968476816965668) (lf 11745222795)) (node (lf 16443220133) (lf 981894681607225390) (lf 16443220133) (lf 16443220133)) (node (lf 138003407790235) (lf 1004400582834143244) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 76972793364488) (lf 2072701) (lf 2072701))) (node (node (lf 14496825492) (lf 900815592649768976) (lf 7969840210036866383914) (lf 14496825492)) (node (lf 12953559197) (lf 927851487286640704) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 891802892548751396) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1098989367538040840) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 9150666003643397701648) (lf 8117450201319434911804) (lf 1826977)) (node (lf 118760746303684) (lf 1135039060915486832) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722662957) (lf 945860937054306354) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359023) (lf 7231970430594467725324) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8707754996888236507156) (lf 13355901063)) (node (lf 59927477723149) (lf 1135009369000722476) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587207) (lf 105012755791880) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 122609103339594) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 1638435) (lf 8117477209723059650596) (lf 3422724115)) (node (lf 135801968418983) (lf 927851486615552054) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 76972794044428) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 882795691481792520) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 9297996761853464100880) (lf 1098976173398360114) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 8265069192104676802624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 1062939679261450276) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 6936642381429482881036) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 7084387479601361141788) (lf 9002983988851651575868) (lf 6510092321)) (node (lf 981897982089117834) (lf 123159664394326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168868) (lf 122609640030264) (lf 138554573168868) (lf 138554573168868)) (node (lf 3309881) (lf 8707754992490189996044) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 738671706507608084) (lf 155655)) (node (lf 1315106069726666786) (lf 1080973872201596956) (lf 9003074065242245660740) (lf 1315106069726666786)) (node (lf 184725470445646) (lf 8265105228598277226574) (lf 184725470445646) (lf 184725470445646)) (node (lf 7584194665) (lf 1099000917242314812) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624369291) (lf 3375473) (lf 765702100364902436) (lf 13624369291)) (node (lf 1974447) (lf 14630469676) (lf 1974447) (lf 1974447)) (node (lf 53332287348821) (lf 108864469516296) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 1062968266563772504) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243039678521843716) (lf 1080987063388209219) (lf 990883183661088806) (lf 1243039678521843716)) (node (lf 138001394393267) (lf 900825491073138746) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 909808494965243924) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 1062947375842476040) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638221) (lf 117657408552976) (lf 103361072824376) (lf 103914654638221)) (node (lf 125907571875973) (lf 15034024032) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 1098969576328912934) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 738667311682322444) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3342673) (lf 6936741465019331723284) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1008892084881096732) (lf 9003074072938827055186) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 1117012562409111636) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 122608700686404) (lf 16577880275) (lf 16577880275))) (node (node (lf 79174300680324) (lf 3539321) (lf 8117369123332002562084) (lf 79174300680324)) (node (lf 12550824083) (lf 1117012562409111596) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570696) (lf 129749620613128) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255266907) (lf 1099008059235991647) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159251) (lf 837748699420786704) (lf 8707836071577133973542) (lf 12282159251)) (node (lf 68723570860077) (lf 8043708259921224646714) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 860280998322323492) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 972880879511109640) (lf 2023663) (lf 2023663))) (node (node (lf 516129) (lf 1116971880478834704) (lf 1098993765584617528) (lf 516129)) (node (lf 118210990497927) (lf 981902379933450326) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 122606955855914) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 9002776796880513089548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882795696851353733) (lf 3359067) (lf 7231970434992514236436) (lf 882795696851353733)) (node (lf 1053937981793255562) (lf 109962840096812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076869) (lf 9298276025712291807322) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 1062958370959122502) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 3539327) (lf 7969840206738331500580) (lf 13892968591)) (node (lf 134153036513444) (lf 11677630510) (lf 134153036513444) (lf 134153036513444)) (node (lf 9224371956933029609626) (lf 882782499154460684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 81367618715656) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 900819990696345616) (lf 9002857878166480322602) (lf 6107144219)) (node (lf 1135012671898730652) (lf 1080973874617516096) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 1004413778584485924) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 1062968266563715080) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 10469343260) (lf 7969885255928744820796) (lf 1826971)) (node (lf 58829979639883) (lf 119860592590926) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630956) (lf 1062954527366152242) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506479) (lf 7969840193544191967244) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1188959098322862084) (lf 3195235) (lf 7969939277134040809492) (lf 1188959098322862084)) (node (lf 11068532865973856010252) (lf 1008911876090232876) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 103367511432038939215052822) (lf 122605478772744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1098989367538212938) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 123158725681248) (lf 8707809048879858073636) (lf 10403094675)) (node (lf 1107989974220161190) (lf 113261912113206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441811996) (lf 1098955282677751820) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719037) (lf 972867685371379720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 864770298930003984) (lf 8707709977384637136946) (lf 33537050976269)) (node (lf 17248559293) (lf 981890277923520576) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 1099000915631702052) (lf 15906676933) (lf 15906676933)) (node (lf 3252619) (lf 7748299120674179547148) (lf 3252619) (lf 3252619))) (node (node (lf 15100813469) (lf 8264979100320919928860) (lf 1062952873401057340) (lf 15100813469)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 134155384815672) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 8117513225325939146764) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 7453223277486374420500) (lf 1106053)) (node (lf 1351813) (lf 10469670940) (lf 9003002008747719229510) (lf 1351813)) (node (lf 1728595) (lf 9150566958536455831630) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 909834889686761540) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740152582155) (lf 3539313) (lf 7748398213060121411620) (lf 24740152582155)) (node (lf 1974417) (lf 16912449580) (lf 1974417) (lf 1974417)) (node (lf 12691900407449987498068) (lf 111057050353672) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554777) (lf 122610311299164) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312389) (lf 900805697044971536) (lf 7453331373773036159014) (lf 10537312389)) (node (lf 138001260109995) (lf 9150449853951027707962) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 972858889748545556) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 108856349229064) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 136349106503696) (lf 972885277557686328) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 113263120121934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044900) (lf 860290894329774122) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 6936723446222775697420) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 7748434233061047418900) (lf 1409392645)) (node (lf 32438747504683) (lf 8043744272225569259548) (lf 9003074076237361938520) (lf 32438747504683)) (node (lf 1089990970752647314) (lf 1135030259721961556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 1098986069003329604) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 3391869) (lf 846766893926121508) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1135039055815114796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 134155384815624) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 765688905285599240) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 927820693310373904) (lf 9002812842170206535722) (lf 14429905047)) (node (lf 68723839311901) (lf 9298140900131284402234) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 122606552809508) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1098981670956531720) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 9150548910053085855760) (lf 1098997064119550008) (lf 778267)) (node (lf 7896134315035445444742) (lf 1008926176720978010) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 1099000916034355242) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 846753699786588172) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3195229) (lf 8707709960891962720276) (lf 2617319431)) (node (lf 24741897609229) (lf 12214255660) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 9298276037806919712880) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 1099000917913403462) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143082815497) (lf 1134986279256350736) (lf 9002857874867945439268) (lf 18143082815497)) (node (lf 1499191) (lf 9150593962542034059310) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 909804096918732812) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 990873288056143880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 8264961079325340647440) (lf 8707836073776157229098) (lf 12550643867)) (node (lf 516143) (lf 12885590080) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 972867685841567780) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1098999263142838280) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 1116978477548273692) (lf 909830485801779260) (lf 1564815)) (node (lf 12175328513094792527882) (lf 138552290541646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 105015977410616) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309875) (lf 9002857861673805905932) (lf 3309875) (lf 3309875)))) (node (node (node (lf 145136608681988) (lf 3178857) (lf 9002956945263654748180) (lf 145136608681988)) (node (lf 11142328850567594852366) (lf 1638444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 122606686879752) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1335380) (lf 9002983975657512042532) (lf 14161207443)) (node (lf 171528109367350) (lf 927841584434233398) (lf 171528109367350) (lf 171528109367350)) (node (lf 139103322218653) (lf 1004392886789505044) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 1098968476816801800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85835946946058649289785356) (lf 9150449830861283524624) (lf 9002920932959310135346) (lf 85835946946058649289785356)) (node (lf 614467) (lf 8043744292016778559552) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 860290894061338662) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 9002677717688710758412) (lf 3326211) (lf 3326211))) (node (node (lf 15100813457) (lf 900825489059872796) (lf 8117513256112264724548) (lf 15100813457)) (node (lf 113813078204559) (lf 131956428636256) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 891817742196850748) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 972854492306014220) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 8707601874500905631764) (lf 1138823)) (node (lf 56628540203047) (lf 131951865233436) (lf 1098989367538286666) (lf 56628540203047)) (node (lf 50033483997203) (lf 9298167932724164952142) (lf 50033483997203) (lf 50033483997203)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 8707628904894762926116) (lf 80999653353768227677749252)) (node (lf 63225878437907) (lf 117653516222508) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101272279) (lf 118753631862792) (lf 15101272279) (lf 15101272279)) (node (lf 136905708437720) (lf 1099000919389798492) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 7895909104260166680592) (lf 846767996390572070) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1008916280176803898) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 81370840555540) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 120952453529608) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 8043708236831480463376) (lf 1098986069003108408) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 1117005970708299854) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098150) (lf 1004410480452206634) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473693) (lf 765688906225369100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 891794094777892884) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 9298140883638609985564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610195) (lf 9298140915524447191126) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867109) (lf 1004418178912763974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 3506557) (lf 972867685371543588) (lf 5301985295)) (node (lf 12013838485) (lf 102266258800686) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139091) (lf 738667311078342668) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 891789696731021320) (lf 16846250203) (lf 16846250203))) (node (node (lf 118757994446996) (lf 1008885487811002384) (lf 972870983906426922) (lf 118757994446996)) (node (lf 139101174472891) (lf 9150666026733141884986) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 882810541331480612) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 107759119400968) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 9298140877041540218896) (lf 129749620686904) (lf 1319067)) (node (lf 119310502125765) (lf 1080987069293920352) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 1004410480989077554) (lf 15772246187) (lf 15772246187)) (node (lf 3375405) (lf 972854491232010252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8117450179329202356244) (lf 4765048839)) (node (lf 59926403964941) (lf 12482723884) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045589) (lf 107764958093380) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147507) (lf 990902975072010314) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956877) (lf 123151745122339) (lf 8707745998485074772004) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 9298276001523035996206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 972854491702034444) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 765702099425329160) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 837748701165731856) (lf 1098971775352242218) (lf 12550627467)) (node (lf 1564847) (lf 136352327729216) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 105014367158308) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 6051198665889813790732) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346525) (lf 8855220867485170778140) (lf 9002956967253887303740) (lf 4362346525)) (node (lf 120410416439435) (lf 16107044948) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 108858027065400) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 8707745985290935238668) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3342697) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 16040452267) (lf 119860189937708) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 12818251784) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 1062964968028889170) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 16643981379) (lf 1062939679261524004) (lf 1220629)) (node (lf 1531963) (lf 1116992771199762486) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 1004400583371014164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 846770192460890120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736230924) (lf 109960827142160) (lf 1098976173398753330) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1004413778718703654) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 738667308461096972) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 8855301932278463594524) (lf 8117540277710028996676) (lf 352291)) (node (lf 999912930287337614) (lf 138554572243056) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 990896933999181884) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 8707854071681992327180) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 6125057704176870785044) (lf 286725)) (node (lf 1466531) (lf 109961632448540) (lf 9003002007648207601732) (lf 1466531)) (node (lf 6510206993) (lf 1080977167783460942) (lf 6510206993) (lf 6510206993)) (node (lf 62129856946281) (lf 1062954528037240892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3309933) (lf 8707610890496253411364) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 13825065004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 107764957872136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 990910671653404760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039678521843730) (lf 123158389325908) (lf 9002812839971183280166) (lf 1243039678521843730)) (node (lf 94905178124558541550665754) (lf 9150593966940080570422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1004410478975811604) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 945853783786012680) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230797) (lf 1135017066924834832) (lf 945859281344233528) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 1638484) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 122606687420454) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 7748371178268217606156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3244369) (lf 7748380189865518874644) (lf 1597579)) (node (lf 15503581351) (lf 8855364982673246896156) (lf 9003002015344788996178) (lf 15503581351)) (node (lf 102158438002440724053245970) (lf 1008923970718318676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 1004423676336767044) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 3408249) (lf 7305712384087305895972) (lf 86321394720901)) (node (lf 12550856883) (lf 1008923970718318636) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 6980100104) (lf 15101272265) (lf 15101272265)) (node (lf 8389615723) (lf 134148204068959) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237127) (lf 9297861653864642740240) (lf 9002893904764476096550) (lf 1237127)) (node (lf 35738222026781) (lf 131953878499386) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 1098959680724262932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 891816085010481160) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 981863889644453904) (lf 990907372917112888) (lf 270363)) (node (lf 127007486189767) (lf 131954818023508) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960523) (lf 1004418177033715754) (lf 7449960523) (lf 7449960523)) (node (lf 3195173) (lf 8117333081340843999244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 81370840236052) (lf 11074183301)) (node (lf 129205167022219) (lf 9298239962830412316700) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 8855446081551400173658) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 108858631249990) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706443) (lf 3441023) (lf 7231970443788607258660) (lf 13892706443)) (node (lf 16443220117) (lf 1008916279371497518) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675210) (lf 122604942196748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 1062926485121237000) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 95667175669776) (lf 8117414162626811232298) (lf 1269787)) (node (lf 16980123837) (lf 109964048367680) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1004411579561197604) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 115455700910088) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 882808888037507132) (lf 1269911)) (node (lf 14497161414) (lf 1135043458961997944) (lf 14497161414) (lf 14497161414)) (node (lf 68727060930605) (lf 1004423675128807474) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408175) (lf 7305757406889440149516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 9002902902068126203924) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 109964048203820) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 47834326425623) (lf 76972189384712) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 1062960575552520266) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 1638563) (lf 8707773020082839044132) (lf 5570207763)) (node (lf 135801968418967) (lf 1008916279908368438) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839492374438441861204) (lf 122604942589964) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067049149) (lf 891802890870751240) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15944730714125) (lf 900825488254566416) (lf 7969840214434912895026) (lf 15944730714125)) (node (lf 11806492703664705601568) (lf 8855365002464456196160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 1062972118612672548) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 900822190524940316) (lf 990895279094595644) (lf 1319069)) (node (lf 1053955576127045770) (lf 131955757547606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 118753631862840) (lf 1957999) (lf 1957999)) (node (lf 3326265) (lf 9002902897670079692812) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 6936714443421567451156) (lf 548871)) (node (lf 10773348923200854310916) (lf 1117002669220626460) (lf 9002920943954426413126) (lf 10773348923200854310916)) (node (lf 184724396556304) (lf 9150548944137946316878) (lf 184724396556304) (lf 184724396556304)) (node (lf 8657969261) (lf 891820491177246788) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624500363) (lf 3441009) (lf 6936741473815424745508) (lf 13624500363)) (node (lf 16174669969) (lf 15033172012) (lf 16174669969) (lf 16174669969)) (node (lf 66526426882133) (lf 108858027065352) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 1098997064119607384) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 702640709660016656) (lf 1062940778772758566) (lf 10537312403)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 1004413777510744084) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 1098976173398310920) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 119856431841296) (lf 1062952873400696888) (lf 121506840682637)) (node (lf 125357748953282) (lf 16107765872) (lf 125357748953282) (lf 125357748953282)) (node (lf 15503777959) (lf 1099000915765919782) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 8707601870102859120652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 8707628896098669903892) (lf 1409359877)) (node (lf 1368229) (lf 1080949679992766492) (lf 990910672257384536) (lf 1368229)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 1062957271447494724) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798154) (lf 3187075) (lf 801730900605157412) (lf 85771571798154)) (node (lf 16308986035) (lf 1080987063388209196) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 129757338238984) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 1099008066416705644) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 864770297587662864) (lf 8707854085975643488294) (lf 14429642899)) (node (lf 68723570860061) (lf 8043744288718243676218) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1004396186398179364) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 990895278289027080) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 1134986279256752144) (lf 990910671452045368) (lf 778273)) (node (lf 127008023109831) (lf 1008923977697722454) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1062954526829281322) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 6936777489418304241676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7305757411287486660628) (lf 1105927)) (node (lf 1053944578863022218) (lf 1008901980485435436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672078421) (lf 9150666047623862812768) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114419) (lf 1062972120894373958) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 8117414159328276348964) (lf 7600842263877932630150)) (node (lf 134153036513428) (lf 136351119769646) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956382669815962) (lf 1004410478438940684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 846758097832804360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 100065222246416) (lf 8707746001783609655338) (lf 6107389979)) (node (lf 532543) (lf 1117002671636545600) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 945860936114782244) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 1098997064119549960) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 85767544471580) (lf 8117459208518689669180) (lf 1237135)) (node (lf 50033081278475) (lf 123159127523406) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 1062972119552196658) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 8117414146134136815628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188959098322862084) (lf 3228003) (lf 8117513229723985657876) (lf 1188959098322862084)) (node (lf 1433647) (lf 1080969471201902636) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 105014366601224) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880279) (lf 1099000918181838922) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 13825064995) (lf 9002956954059747770404) (lf 12013707411)) (node (lf 1107989974220161174) (lf 12214501430) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218715) (lf 1099000914021089292) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 990882084149297160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 7896071233846752313360) (lf 8707746006181656166450) (lf 51129237020685)) (node (lf 1153027620231151776) (lf 1008911876090396736) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676901) (lf 1004400584578973734) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 8117234002149041668108) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 8855274910680699322396) (lf 1098981670956892220) (lf 1319057)) (node (lf 5302214727) (lf 131956025983066) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 882810542942093372) (lf 7449960527) (lf 7449960527)) (node (lf 3522875) (lf 945832894541742092) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 7748371182666264117268) (lf 1138821)) (node (lf 1876133) (lf 117658213859356) (lf 1062958370959196230) (lf 1876133)) (node (lf 50033618231379) (lf 9298140911126400680014) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952557) (lf 909834883244310596) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957888523) (lf 3178869) (lf 7969759141945038684196) (lf 24740957888523)) (node (lf 131954281660560) (lf 113255335444524) (lf 131954281660560) (lf 131954281660560)) (node (lf 1549304248956297302) (lf 122609103093768) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283609) (lf 1062970465587028060) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1286293) (lf 85771570872336) (lf 7748479278952925855782) (lf 1286293)) (node (lf 138001260109979) (lf 9298023806540972556346) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321753) (lf 1004421474092253204) (lf 6510321753) (lf 6510321753)) (node (lf 974943) (lf 111055640920072) (lf 974943) (lf 974943))) (node (node (lf 121508719730837) (lf 138548129792016) (lf 990899676335603768) (lf 121508719730837)) (node (lf 125357547602052) (lf 981897981886939214) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 1004406082405629994) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 8117315066942334484492) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 9002812830075578630164) (lf 2483134469)) (node (lf 25841543503883) (lf 8855401011470265925660) (lf 1062970465587101788) (lf 25841543503883)) (node (lf 8929206034056095482002) (lf 1135043453861691476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1099000917779185732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 3416479) (lf 882795691481956388) (lf 5301739535)) (node (lf 12685041829) (lf 1135043453861691436) (lf 12685041829) (lf 12685041829)) (node (lf 104576584825608357357961242) (lf 666609717040283660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 76969572139016) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563860629) (lf 79170474704912) (lf 846770192461004842) (lf 14563860629)) (node (lf 68723570745373) (lf 8855446063959214129210) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 860290893927120932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 891820483057057800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 9298122862643030704144) (lf 120953259130936) (lf 188431)) (node (lf 8486430125394151096454) (lf 1080983770759037018) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 860290894866645042) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 882782497342423052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 9002857866071852417044) (lf 4764803079)) (node (lf 59926403964965) (lf 1008906378532012076) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327403610133) (lf 122605479125012) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 945866978798223434) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140957193) (lf 1134986279256612880) (lf 7748515306650433257508) (lf 1140957193)) (node (lf 31339772796967) (lf 9298167915131978907694) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004413776973873164) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 81370839941128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 9297978747454954586128) (lf 990885383489945642) (lf 14698127515)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 990896932388569124) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 129749620686856) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 1134992876326191132) (lf 8707773033276978577468) (lf 1826959)) (node (lf 12175328519691862294538) (lf 14362001492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 122608163455032) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 7748515293456293724172) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1138699) (lf 3211625) (lf 9002983966861419020308) (lf 1138699)) (node (lf 11142328850567594819598) (lf 113263120072748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 105014769303560) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 15033720928) (lf 990882084955062308) (lf 12013756563)) (node (lf 1405189058732695606) (lf 7896134305132256542774) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138553499295962) (lf 860278798225293332) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104664527037) (lf 91263223513096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 9298023783451228373008) (lf 8707809056576439468082) (lf 85837127663781805736280084)) (node (lf 680003) (lf 9298140903429819285568) (lf 680003) (lf 680003)) (node (lf 1099008066820014244) (lf 882796792805621798) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 105563585773596) (lf 945863680867319876) (lf 15101075617)) (node (lf 131405532717199) (lf 136354475212896) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 909832140706365500) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 8707836057283482812428) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 9002749779680795328532) (lf 1204359)) (node (lf 10847144907794593103878) (lf 136349911810076) (lf 8117540285406610391122) (lf 10847144907794593103878)) (node (lf 63228026216531) (lf 9150666037728258162766) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 9002776810074652622884) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 119852807913516) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136903762043081) (lf 122610042732552) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200477912) (lf 129755190755432) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3691175955) (lf 8043483056850111528976) (lf 8707709970787567370278) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 1117002671233892410) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 122605479460884) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105583) (lf 6979780616) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 8265069165716397735952) (lf 972886377069330488) (lf 8117414157133615939732)) (node (lf 12027664488512300269574) (lf 1135020369217814606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098148) (lf 891817740988891178) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490077) (lf 6936741460621285212172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 909808493555810324) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8855446047466539712540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369429) (lf 8855446079352376918102) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 1004421477447696454) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 3539325) (lf 990882084149461028) (lf 9731956875)) (node (lf 16443138213) (lf 8855274920576303972398) (lf 16443138213) (lf 16443138213)) (node (lf 138003542139083) (lf 1004392886252634124) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 945832893064773640) (lf 16846250171) (lf 16846250171))) (node (node (lf 118757994446996) (lf 1080943082922672144) (lf 990885382684344362) (lf 118757994446996)) (node (lf 12685107357) (lf 9298239979323086733370) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 882795693293994020) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 1062957271447273480) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 8855446040869469945872) (lf 134148204068920) (lf 1319063)) (node (lf 118760746303684) (lf 1117015866312949856) (lf 118760746303684) (lf 118760746303684)) (node (lf 9224444023324234301610) (lf 891817741525762098) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 76972793724940) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 882786897804951572) (lf 11208351879)) (node (lf 33538124849165) (lf 102260219002924) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 122609103093823) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 1004423676739420234) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 136347495268387) (lf 9002893903664964468772) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 8043618185729653817398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1004421473555382284) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 801730896981164040) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 8264979093723850162192) (lf 9003074050948594499626) (lf 14698111115)) (node (lf 1581121) (lf 138551351017536) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 90166933577764) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 6124985642184786214924) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830173) (lf 100066027552796) (lf 8117540273311982485564) (lf 6509830173)) (node (lf 129206509461643) (lf 16643981396) (lf 129206509461643) (lf 129206509461643)) (node (lf 131957302051044) (lf 122608834625592) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178809) (lf 9002893890470824935436) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597722763) (lf 3178861) (lf 1062930883168501780) (lf 9597722763)) (node (lf 11745419407) (lf 123158724870188) (lf 11745419407) (lf 11745419407)) (node (lf 135804116066455) (lf 14965735432) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295513) (lf 1062972121699680338) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46731190509587) (lf 16644595832) (lf 1098968476817358884) (lf 46731190509587)) (node (lf 33539064487979) (lf 8043744286519220420662) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 122605479067668) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131196) (lf 1062942977795899400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86322065875085) (lf 981894679593959440) (lf 9003074055346641010738) (lf 86322065875085)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 6936714439023520940044) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 9150449837458353291292) (lf 8707836088069808390212) (lf 417827)) (node (lf 1071978770998050958) (lf 138555109113976) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 1004423675799896124) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 9003001976861882023948) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280c04c8a74a653270404c8a40a64f156c1c453258e4a1c6c34f53238e7a1b52990c12b09090e2e01c838aa63f06f498ec1c702794c6e1ac86270c560c6a98cc1fd00fa08f21c5c5610715202642e8808a62f06f40e381428f2721743c952af90161e563f887948d87150c2a286c28f330c9c0ee814f06a2217c43088c3116e1fa43cc92af02ee0a6407e82ce87ff143406183fea62b0d5c3b081f706dd4c4e3b08526a62317b41aa80b504e94c3e3a08364a61b0dc42b083868427157c0188212a61701e496753098abe1b2c2e953078ac616940fe8079258a08ec93887a4a60b02cc3a78736a6070dec289851107754bfe3b092fe8fa322bc3e85301951e171c5fc52ff8a1a07dc29452fd83de051606180e0828305040df8144a5f703ec21b42dd86a60b7297cc033070e01b603692f78ed6200a966c34f25994bd60198386a5e70dec03080cd07754bc604283e4a5df14442f2802902a20762976c40b080a2622975c7f30f8b230c3e252e990c24b9e45b8798a5cb07c4971c12b028502ce35986b10aa502be057801701654b8604283e6a5bf16e41f383e3004a1ae42a952dd8d6a13cc38152658a26033493252db810a0fa296cc7fb10cb219c43252cd83ca0da2963c04101d600a295cc12903e2050a957c6af029e0c1a94fc3590d7e45862f987368727143c1ac86c10e6d069602483928347068c0de81a4910714dc96385d29033117c072810a8423157410847bb8b0a01741d1477b841e1dce037876d8f4e1dae458877a842707e4130821281db46c410b80ed04611d9e02b807081db3c6c10b90bd22c215543b9856d236603b410787a90eda220c3c387a50ece1eec3b591a30b4607e495791b5103244f403e823d05fa4a7c36286c90d9646bc8c492b9259a3ef295cc04503321404059834d03ea1d842ea529f8b4618342e648199e36085c85e91610aaa1dcc2b691b301da083c3d4876d11061e1c3d2876710321dac8d185a306ea4abc8da85410a764a0c7de807b25a2028c1eb85d3235e059425786c509fd03b62a0853b04ae4a7c076913c8ee73c6c10b90bd03f245842aa82111e3646548b0876b23460dd42aa87ad0ee620241c352ad83f21e9410846a18d6e1cda34ec6a10e3a1a728b0c03300624ae48ca50438ea21bf23b5d1611e36155429f853b208646542ba856d217a46cc1f392ad1f7a01143b592d583f208423b5c60d0a7e14ec8b083e707da1e9c3b5882525a94b5e0ca80b0a5ab1044965c0d101594ab61f68263041e4a963d3876b104a4a92955d2bb0f514a9e94285caa0874abc8da904307020f245c352a581ae4a763068410a087117c22c8447208646bc8d280f1254945862aa92d5232a4a7478d80851f7a00b4047913d254e155440487730f5a45848d9856f041e42f28b0c8050eda220c400876710d64b548ca8371010a3ef4047913d254e4abc8da92ad0b4a4b2c9559160a5ab3c6c0428fbd005a023c89e92a700ee15542ba90bd25a7083c3d4876d0f0e4b3a968c6c90ba54b3e01692cd81ae0282965c5550ba61b2c15b9188a54b14fc29e844725494b2629b92c790fe22bc43552c583f200dc1318212a587168c2e752c18d9614b295fc3870ba64af640292bb9146220a95cc57521794ade3068598a55f4abc2b990bd0ae2465401f81f90aaa084295ac1ef02854ace404877325631eb410752af8f5a1dcc4048573217a15c48ca803f06e215541c352ad8b820e042bb52ab8b8207fc2aa86390c3e15dc29b857f045e442a954c677026a0bba953c25d04aa46cc2b790bca54b469425d8434a54720644578800a54318342e7529f84ae098c89e80831f794a761b8838700663c6a94dc565007a117c1c545518aa214f41cb52998cee04d424252978f561e464458790a52b01141c952938d6a132a947c0830151175628685288ba30df4947452d8baa14b42e852918b46174a947c5bd011e0f9a946c6470a66166a945d039058a412a944c2c5056e40da943c6bf06354a162988598a503001c0029280a507020c076c279049903ae07680eb03b149de23f8678a4e715fc93b859b0f6349cc3d8526f8afa49bc93552658c020ffa383c5130c02100a1c8c37907211c16382871b0e0d0026004800324c94a0630f82a2a4ff04a409d527d8a260ffa3dcd25703b11dde3bb87b8902b217440a5261a4c21eea93dc8af103149e61bc8396901b1d9c4065277800e00042bf821ea4eb2034939c8af10e9497e1bc925ea4e322bc3dd526f902a166c3b9887aa4db203c40d4835825607623f3c7770fcd1dbe3b78834a4d7002400092698afa0e82933c22f1f2921de3b588768fa71dbc3e9480f8ed6203a932c5a307a90e561bc8394a4c72064930c8af10fd1ece45887b2a4bf15c41cb481f8ee6207a92ec8af0f61496e2bf859a8bcb04bc09980288bc3179429d85e0a4b304c40968028a4af049c0928028a4ab1ad40ab84ca837306e40d986ab06121b5c3f488c311650d9e1a783668507080c1418248934b26b44d484911349494e0f392518252050a927c15302ae0fa2926c1c103920682925c459088246b2107c1f9041d0ac61018545056208b2924c7230e36055418e5247a31a18348c75245971a102c4bc524380be018c0ec5241808a0e5a91fd23f248200b40188f5ca48348fc76580371d6148fe017803500763aca91ec1e506c9) (ReplayFast.packedGroup 6 0xd3c98748af84c64c1a455c37125e9228e12e930a91270dcc934421183f20842433c37d25bd206601e881890bb0b0c9444851840a4a0a14fc1ff053d082e0fc820a86d30d3c1b4427586aa09d211ec1fd047908fe0fe823e847707f411d43d986ea0f621cec37307390e8e1b983a285bf0d4c16f422183f6088210fc1fb043d09de1aa827684e30d5413843d586ea0f52170c35305c10b6e1a982da84e70d54139420d83f20832152c1ff05490a860ff82a08fff0d3c91e4365869e0d921b1c34f06c50d861a78360870f0dc41c3438386e20e0a213c377084d0e7e1b9839e87430dcc1d0442586ee1092215c377085512e628384b88ffb1ffc3fe47ef8ffe1fba3eec7ff0fb91f3e3ff87ce8377219c0dd479f90ce1e7a410c86710411fc643388508f1b219c3c640138fe2004a3d7c7f10f5d1e2e3f8878a8f071fc43c147d78fe21f5a3b8c85d0ee1216e42e885a90932174424482b90ba20aa3c4c85d0f11224644988908f97224c3e547c191261f0241cc8ab107120f6455883c913b22dc45a484f916e213a41bc8b7106d1fae45b87ea8f7f22dc3df486f918621ba426c8c310991fa646187e88fb3230c3ec488b9116227242cc88b10b1211e44588468fc7222c3f148579146215a413c8a3104d2076451881c8f0f228c3c348439162210a412c8b110491f8645887e090d722bc4354765915e1d92417c8af105d1c664648718918b233438c48c1918a1c62439c8cb0e3121c6463871890df230438c453790de14da436c86d0a6d21ae43585368f4721cc29b477590e214da0ddc7a30375004e3ba80128ee31dc400947698ed2004a3b2c76500254e7e0249278860b0d44182430786a20c1a184c351061112de28384b688d31424234446b8a1211aa237c50908dd11b6284846c87e3142c1f843d386ea0f4a1ebc37507ad0f461ba83d088530ddc214451b8a0a146a9c7c205271d4e261bc9388a70b143c9c2506d83ca41b286bc35921ad4a4e28792928a531434294533d86ae4cf29abc50d26ad49061bc9240a6a70de49a953218a224c829b0c20526c14d061ac9340a69f0dfc9a752cd8e9a4b3298cc5ab26314bc61be92f0a5f718d497d52db86fa4b6a94dc37125354b162b192c4a5c30df497047bb86e61eea2a8c0450aa106961bc81a4a52b0de494a528786b24a1a92ac4f324a90a1e1ae82868807144c2014249840a0922126c2050499092e102824aa73b0df492044c78a1e131a1c7c379071d0fae1be83ea87cb0df41f243e386fa0f8a1fec51307f90fee28983fa8803144c20042ed86b60bb2178c35b05e110be1bf842e86430d64190431b86b20c6a18cc359063108b6101822c849f08141274283810e0a0a21bc37f086d10c61bf843087730dec1dc44898a221222243c511090d1216288848485d70d6c17542ef86b60bba15ac20705690946102825087770dec1dd43b786f60eda1d9c37b07650ed61bd83b487cf0df41f343e986fa0fa221ac37f08691206288848089071444241436f86ae0dba292c50d0a49133e28784ce8997143c26544c98a1e1322266c50f0999493e1be924e8a47143429145218a1a1482293c50d0a4d4e0e1bd9382a6970dfc9a55331840a4cc294cc51125314aa61ad92a8a737012492f5399887a3baa9cbc4df26c520fe433883e8fb722ac3ed539580be07629c9c64727230e24404889ea24f039458a5025a04a449a9c7c27b010e09329c6c793113d4e2e2c6869aa71315b41cb53878bae17642a9538582be4a4a9c1c0670b1e0eea9c0c2070d6e1ac415a537f81920314014438986e20e22891c35b0cda04a4177506d8a0a1d3428d505ba0b610f422b845320b1416e836844b088e416a836d06d08be47ca813c6b509e61c02219c37f08654096812902708be448a812c44b088e40929bec33109c24d8a9bdc1dd064e4de60a58176a6ef112c8fa537588be112c8fb53738e8a124c270936b03be21a40bb87a18ffe1e829b1c1e526c54cfe0a786af082e12da86cc1ef0275435e35b831aa0234cfc86b9011088a43629b8c5110a1a12b29b7c5f50be6154a9b6c35b02520baa454c8ab11514dae28281df09c2146a76acf311d8a05b476b4171a6d63b540b881731d613b5676a816d1d854dae7678eb902de3cba9b4c27904954d9e8319201087e47ea9b2d07d240e1124913512b8e3a1c9437e4b1586e200f408492af071110ce31a843293e32c544ff89f1064a2752893d0292256112489351dda0ae477422491ca886703ec2194fcb9f963d942248fc4a6c714143a6851b25b20d9a9b0c37d0b7a154a58acb1514e20c9c531535f80824a3a9aec50d094e07cc3a98524863b0d6418e535b837a4d660e3813aa6af129c0f98524a6ab07140e9813aa6a7012c1cb5351a68e079c0e3819ea69f03c421a534d856a00a4120815d063d4d2e2878511085d4d262c685890e6d0a8e0ff82a2a68f079c09d4b1586560cc458a53459552105c556534386fe03c421953418d6e0c7299fd33f202e110480c533f88b6112487451618ea2458299ec75506dd4cee1bf8432a67315f402b859b266f01c499ac87b0f0321743c0462186ae07c41a3836e8b0702d413b42d98b06188416c853704421ddc439431f86b20c7a999c3590d6e0c7a998c5bd011e093a997c55b0b354cb62ff85fb0aa50e161b883848a531d74294532b92f2)) (q (ReplayFast.packedGroup 6 0x490252cc32f14b152763d5888b0c8533de67b82309b1718a432c4d8586b20d6c6bac0fb0c6a0ad22e6d2bb0b9935c6a4780a099ef35c41ac87230e620d5c6c2949d19ee0b241618d8b0d3635d43439498a93b03f4a4a549b86b20d74a435499822e27c2a4bc35906ba4fca084c109271a191aa4ac1d1038604eaa49d4090145524603c80a2a91f1e1c3d4548da4fa0eeaa45c60d0b3d522606b8074a90f020c124548582124a5c10854838a62165aa40c57d00ae0e8aa3fc209046151f694b92d4a8f715f499754798c3251de1ae8357052d51d62389342a8e7187c32354718c524d3a5cdc3510d5621ba3ecc7d90fe5260e4c18b9b173210244c04b9b881610144bd498393062e6c2038bbca56700fc9598382a80718cca0146d78d561b5aa37c75d276951b60fa85288f1f1d943c78108a8d7071c2675469825604f2a33c0310ace517e038941f8eda4b521c2c055006601c497b8384a7a3058436084caa67f1cfc99f53a9817e030401453a782961aac18348b583ee22d2987c1f50ba90b7e332812305bd4c0619793d0a58f020c10292c6a38310145064c09a74e146a5f8c66305bd2ca69808bf4959f2b3c8de868924752b3e342868b238123fe2e386da91fb198434840f581f203d40ec48fb82aa0cfc0cd47b986b205540ec470b89e2149a2e2c0cb0bee507a2e1c155063d11be25383948613302420389ac828b4bd4385814528b10b661118286828b519c0f4870b28d2144c061828b05220514a2f80a7014a23f447f8acf16ba23ec5498b910bda0794a17924d261e2ca42e185c5046a0c9418493a917e21fdc3f9925502ae20f43e287e9082a09cc13a8059036606dc18282d908de100439a87b888df0e641d2846f17d150be12685f9285d51a697a8bf728ce10145e954678e162fea4d0c9a1189e27142038c1e934326842058409183526864e084051341519630080cd08014f3e1928235279d518e14b86af83d60d2499e4309846a0c94357814f27520c243f5c7eb0fe95186041940ca87f50fc1c3530f81260a445fd8b29159e2d749878a92a81b16cc126530f8bda0c9411a826b0f7a1f043e287f904ea06ac9d6470b852a1c2a926c3432819409e0f293a88e172654a2f8293051a1d440f1840728c217042eb8615159e2f4c5ae8a93016a4c3c594824b046a1c2c192809327521fcc3e287e904ea1c44184814f17e20d2c27986b50a2649546ca90270346493439b8629268611f4200530f8d6e0d0c9875461a8be101c3a892d117a5517e97a8bf6a61f05549999457261e0932385c235064a09ac3de87c10f8a1fe413a870b06cd51765df8985080e2e72a2cd4591329516e0aa9340a8b32fdc2058bfaa8af07249c7831ea89f1abca27545580aa0882a29c6a90dad1fb63f68176a8a304b4175533f8a364cfc36a41b9846a06e2a27c23526221f1c184544d846a4c42a25c155033d51260af84cca88f048c3329306a88b1c6c38f84cd039249f245fc8bf02f11fb63cf87ec8f8f1fac3e353d182961aac9e88178a88704ac95f544190ee21b29fed3fd07ad50fe2cd943d90ee200a0a2c1e9028950ee7e780d71e5d50e60f693f4a86f030c2fb83a5080150d60229388a80b0d64a025433874a0feaa18d33f0a3550be2de927ca85b162c1dc542b8eba4f9aa14c75d2741509e1d483fca84b129c97f54238ea64e829e9c24d049216f49e95421852a1782a0fc3a9080150761d283bea8370a4c2f054198e4e1862a0bc75327cd50564278860a8270d9c0bc94118f3e1fea9f0d3e10711503e09584888c5f18bc33c52ef814e4bba9fbc14b27ed05460a8815300514fde19793f6a81b0554999540b8e3a1c9438154098f162222a03c66f0e6d501635d831d280718bc39b54018b364ffe43b87a6a7fb207c3ba53fb8d7e0c7a9fcc14b064e05e29e0c33527814fde3558308a7eb1d7429353f38b66092a9f8c571072920d62888834a7df1d041b386d727db22743fa53cb822a4f2a9f5c23506114fa624e92e2a5eb1d4c97a53e783e6149a9f2c04507214f8e96a93e18f5e202a9efc1cf02754f7636084cea7b7140426653d98cca048c23653d782520bba9eac04101550ace35d815905660c829e9c16109994f4636b88bf8f4222fa9e7c14f0d5e0c229e6cfa504c645529e5c10f00514f260e081cf02794f1e09482f0a78b0e9c2a953c38ada0e3a9d5d3ab06cd4f063a08366a5eb07b427a85268f1b1e343cf92f501b54efe0ab84cca77b163c1dc53bb839203829dcc14d09ba1aa425c53b7a556174a9dac1f50a4d4da644687c50fd24da413a41b98d561b5c0dc88b30f8a09d29d9c1610d8213329d8c3a508021cb424353af83ba4eb63a58366a7571e343fd53a98e9a0d9a9d3d2e902f14e960a58178a747021405848958ffa22529d0c1f3094e17529b4c1b3061112de0a686a9082e12da9b3c76f100d4d360e78142a67f2274430532790121dd2989c087261f023c93e530b8ee21dd2983c1bb10e54be62fb8400a5eb06cc0bc52df8aca4e4a968c5f70c314afe1d28486a5131cfc271851aa5073b2c2258ef4a4d31efc134523d840e4d323ccc4d70f3145861b892be85b307ec16c48cd86e24be23bdc0310ef5232e82d93669193157c96848c78a0e4cfa461c033264d1ace3599160916f080c9b4439786fa0e5a2c1c3550b0522d628693129163) (q (ReplayFast.packedGroup 6 0xda2532c33514c904164058795020933c629d854b0cb132ee258842898df14cc151425186b20d6c6c294fb1d4a543469e8cbb1a9e09446b482c10c5633c415a8e51089200640118d2d015231dc068950518dd34b6678803d02ca226e0858791100e0e22128d4fb1b0a54347528cbb1a7a0944a6b8cf106b20d6c15a801901c6008c6a784471136201c94d489b807a1e440858165016109466c28d4f088e18741b8854b04a234b444d8d631a6235743248897105e10a425792db1a9216ac69b4d319136358c6c28d3119e2152c6a784470c3a0dc46ab86491abb1b14a624d57912e01041288d2d0e56072c69b85ab1a920214a5a92d7099534de63b81fb10d615fc6ae489b8a96094469685a51b0a353c223861d1aae33c415c8d370d96096c324889b25764c226abcd851a9e111c30e9511113e1924362835906ae1b2c3648d372946355aa88c8092535543e34d868713e154360e881c32a170af409d4ea59d4a15642b28e289d4b53eca85855b1d4a156c15f8d5caa1734f415f8e32aa13006401180ac8b9f16942e75507803a02b2728c0e31ca1541602a806caa07015403554c58a7a5312128c35906ba0942a80c05500e153fe22394fd8d0e191aa7dc20929f331dca7bc219046153d6131820e9193169446454f389620f5aa78c031041e53be3d287ad0f4e20343c088771125537e02b94de9d3f173c74f8888a9db15f495b52918146137494854a78f5a1e04a5354eb8afa015c30694e980de539e99a8598a9cb1a2c2cd54df87de0e82936c789259d00261f7800924da49aa632cc65006600b46654c65990e00e463254798e6a1c8ca3c54dd8afa1662a5dd26d07a9224e02b857d112552de314933a9d031b3ca594e5181ce0d641ad8d85056a18ac7404d3181ca039c6988d851a9d33de03c807b1b32368c70a406d806601b41c44c7799ee08bc63b4e0f902a1dd26c8c0331b21350e2a185e298fb092ca5b824898f31e043b34c7798f231dc63e855d0ab634f263ece290ad2357263bcc7919ee350c63b8dc51c5131de67b8c791a8631dc391873118fa19ec34d865329ca00fc96a87a710ee538c2cf4c8d8a86176a63eccf718f2350ca6e8e0f007e4b543d688091156350c31c94bb191a31f46584e0f98f2537c3d3887719ee52ec63c8e0f0afa3942a72ccf7297631e4707857d29be1e9c43b859929c718142f054dfa9be4b52a6eccf718f2350c63b94dd10fa1ebc96a820d007e00ec7198d03292e0b1c6cc82531bdd537667b8c7929765374707857d0b3233dc63c8d4318ee38cc2b5860529c2194437a86f71bde177ca5d8e0f06e607e4395835903960d6c1ae85430b6216cc1168e15099a3664027801f00fa094c21a82b5190e083470d8db900621e940748764a9c315ac32c854b0bb5537e0188c86a9bb33dc63c8dc51a85536e29c85430bbd535e1ac835b29ab03bc15a4d439a7a535ca5d8d4329aa202c3c1876718dd53662d892e0a9af00cc63754d5915631baa69c659298b152c2f154c18ad61bd432c53e380664ce2722c4bb085d32c601f8e4525a931f6658868718f94f8601d945e9d57015ca2f4e518b361a1c6ec4e458f4e21dca3d4dcda7c24b526e2c03f1ca24b526d7cdb325a932962248b1498ef31dc7148d5d194a00fc9f188aa84a3020c1284caba982083a649c079014131de6d78dcd190e32ac7228c931b4600fc6e28c769c8b0f2c7228e669d3f1ebc1074e458e560d6439a835b06ba39142a185bf045a00741244e67807e39861078e518f5a20241c34e4586b20d7412b824b18ed37366378dafa97636bc7078d43007e0e1c4058dc98f5e08426e2c257041e1eb4404930c9b5f52ec39a87231b5e358c30c83c30c1a2e3a6dfcd91070d36ce0198daa9b5f15f402b803104221e943d687a7101a1e0443b8893912601bc20485989b57015ca604da386b20d746cfc5bd011e09426c8c80b0f0601c263cccf729760d641ad835d298a14e42aa853b0a7a15d42b8856d045a013c00e801f04a20ad463c8d911ca23a946e88d691d5636cc1b9857d03fe00c42d28257041e1e94406886b0746188c231933b1d0136461ac835b056a0d741288d9f1b7e34c46e48d911b9a0dcc2be81f90062169412b820f0f4a203443583a30c3a37126cfc35906ba094439a81d51b3e368c6ae8e9f1b5600c42d2840125aa0f9c3d28e6124f60fbc03e83d49b470dcc30f81ff06b20d74128857d1cce20344358e45112636bc1f685a307ce368a733c7a510ea1664725860d1ac5392e01882109c8b15f41b98e669b3f0d641ae82511c8a350c7258d9f0c1a00c42d28257042253463d492bb0b9d399e406886b112616ac2d283ed07ce399a63cccb1195632346528c6f18ee31e42d283730afa07e412b861f10d61e9410654cfa7fe1662a66c5a510d5532e00a8394a99316ac1ea54c7803249e2a62c1d1038649e4024813aa9431564a5054c38ede204aa00c55d28020842a60c76d00e152fe3b6820ea97b203c3b454a18c3e52826e2c46326763712a5dc35b06ba52e62c78067045952de2a1801d045952d62d892daa967158c10792ab252152c600e80aaa95f173c44487af041952b63d287ad0f5249ec3c492bb07aa028420485cea95750440bb439d8afa0e72a54c4bb25b5529e06b806ea94b01f42d583d6a94706641a654a18d0a115c323549f8ae2) (ReplayFast.packedGroup 6 0x5516a5e8ea32a9636b4aa287892a9b1eb4962554b8a1e144caa4c08f0b7a0faaaa2c037297a3a8c1318c9301ae32a2082c105297a3a8a082d545020a54f47164105806a039c1bb8449020a0e2aaa3c6f909f555160b78e9502ca550e286850f09f1550636284faaa7f4ef473d553d8a1e144c1f283e3002e14ec93c55278a22143ca93553b85921bf2a9cd38d0c9154de17782f1055608ac2a955338e521c849cf8197273615b437f48439086200a5e5d533052a14444c685110a2654dc2038bcaaa6f14342888be4aa6714342888be52a6614442898405179554d622f84491d5254b473d477d8f0e1df2a99c51117cd54c602a88ccaa5f1d2c1b154bfa97e01d2a86c5110a1e186c30e8cdb01e210da9dec5110a1e54a2893d127006631a2893cce70ab6331ca8683891016200c3d7887725aa4ef465f868719de0b2415f8cb9224e3312a86cce70ab654bc65c85110a1e543465f82c9022233bc218844719b554be22f844919de336ca96c6292695543696a87ad0f025432a95c19b09f154a60788430aa4f0dfc97d55258df654460cb84faa9e753cc669550d8a22144c634876700e2334c02a94f3a7063302a5ec50f0a2652b62d883e2a913143428786fb09ed4ef62ad85110a2651ec669938324b633029ddc73f0db54b2651984d514554ac63608161063d4a9603393bca53b0d049a051c1a3822812941c7570d3d1a863a886a0a43b50f42cc5219837a4eea907c2fd049d46fe03d94f2a2bb095477f513380f6168ca5650898f124ac2803c72d0c31109e213800d07453fae13181669ebf4b249504eb1882a13447584f45894a14a2758c4c709622f626c2c5b30bc523962d985de8f2709e4a06465f8ce6154a32ec55d041d10762d883e6871b16f41f441678aae53b49ff820e812b011402580490056005c00a85390aaa14ec2b8856d071a2e1c20e8445087e112c0b380951eb64a0c7648263258a1ea495d865d0a6a4a8232ed2c50f4e21dc3d492bb0f4a20bc13180e72a3e3d141f484af0856118c1dc94ed1e85025600a801700561074222843f0896059c04a9005089615547c8853b0cba083c3d388770a72544432e820f0f4a20343d687810f4e21dc4498fe70772118c3d492bb105e039c21584af07d2547c7f5465d81ce095c1308fad1faa093c17e830b0cbe3eca04ac015002e00ac20e8445087e112c0b380e70a760ddc32e910114ea0974132909f21aa093c126830b04de09e4859908903fe15fc02a821f0f6e1e043b8809500d5197600a801700561074225853b0aaa19743c9820f0f5a1e04a44479381ce00ac00b825f04aa47c48af824f05fa0c2c8bf865f8c463614152465d802a005c015841d088a10fc22581670aaa14e4131820f0f5a1e0432f87670056098c10787a925761eb441580152a3e483c1db80d70cb9197e015855504c6083c3d6882b01ae14ec00b83e70cbb0fb494e41678a76155429c923b21fe400c0b38f58897301ec0504167802a4b143d2882f24ba07e4073802b002e0ddc0b3913300aa1d9403c807b22ba48741f484af097209bc10f85330b0a10ac90c8463077112e600b824c82cf005496287ab0fc61eb43c987a5105e07e4073802b06ee239411682d5237e0bd408182f903ba1d1c0b6816706ce1fdc3fd88a90fe21a3438786610cba197c215886b0b4612e2472c26f04f222bc8ae441d883a41fc80d8ed71ee2098c96287ad0f021e247b8881f81ae4b3c005806e883b107476c8ecb1db63ac413192c50f521e9c95d88772a49107629d85550a723d7c20e881f11ca407c835826307ce083c1f692a491cb14ec2aa861d11ca40541f483e7095e543412e8265297a40248079007049e09342bf805505fa0c2c137900b043e03a43da87d3054954361f6861d0a72549ca92887f2a1a221aa93c3ed10ea21eca86c80d105e1e24a8c90130772118ca86842aaa4b1554306852d0c7e167a969c4f702ae1402834c4f70a02055c26748e584c6083c3d6878911ca002c96748e584c6529c107481fa1064074834861d1c960fa41f387a50f5a12bc1f6880d105e1e04a8c90650772118c21580d7001a01ba20ec41d2106407440f8531203a392c3d388772106166c3439048903f392c3d2927b03f2187403d837710d615f483283b707da0f5220ed2d3203e187420e927b103e21fc2d1837711ca1dd42bf90072a3e52f612e900904f2093220ec5a300f60ddca8d83d707da105c20e83b7202615f402b83a311ca52f2969c07b04c64b4a7afc53b0aaa14e47b98f5d1eea08443d287ad0f521e0495d8f5f1b563da27afd25d1ebe20bc30e83b908c6547c7b583e9095e548e2159521801a01c2a8fc5a325413d7e12b8f61049a09bc13c8f5f2a3b15fc02a821eaa3701ec2d183d4aa3315f402b83a0a9bf15f4a6f55178d6e1bfaa8ac57f28a9544e2be859aaa2314cc95b550d80224b3aa82c7250e3a53ee32b86fea9af0234047831ea94700dc0188eba9b0b361496a47b38f661e9aa3ec4bb269d504e2b4803f25a94b5e3a38ea586ca34dc3484e518ace187c96a82a31b0b1f443d24d6983ba504a085d47d0215352637b8d489abb03a46ae4d638ad200fc1074d5d8c4610a26abc0e50205353e00882a49a9315ac69ec5b10bc534de3fe88ac966b2cd459d84d713e51f5e15287d70f4534c63a38691115a1ff41b44d2d8e8e)))) (q (q (ReplayFast.packedGroup 6 0x14d420f839b1c7e110401c81050ab60e24400882f096210a40068d810ab60e2440587830d0e01c463f4e3f820a386471b8e3f0d0e376a73dc5110a2615fc2be8e659af24e0c7094e3f9c6e4ef470f844309623606390872f0d36350e2878c2c9a3f14442898d81270638fa654c4b1185212446124bef8a22144c6c793831ca92a7e2588c2c8737107c1cd802d19450e6e74e93bd1cee187408285591cbe01ec5f78a9f2a22389c22385110a1e144c5eb8bd917920e2421083cd073620025f7d3bd1cee041439987210a22143c74c86190c1a2fbc5f3841717b92a7e0fc81ff1ab6274615e8dc691e71444289857f0afa360c9c18e42883f04144e8939b1a3e2a7c20f8e26873749ec1ba839b07a9107e01c81050ab654b473b807b06ea1444287851319522f5c5ec8bc911e60e2420f8421079a20041cdc76510d6013c1cd8d42995332a4a968e770a22143c5468417151532a61648d5b04c6095412f8e991b5237fc2b58e8a953f347c03d952d0e5239942ad80391cf62a7c1c3880b100a1e2c6548e7f0ad6361c05182c91aa6095412f8da71bf63a2e37b8d849b0f143428784db09c22fb254fd52d0126361c54f8e7e9cf711047584e65aa5a024c394850d038a07342878e1f09623ac45f684df09c22fcc50c81a10dee38c454682c904c63502724c5b30bb9347ea9680931cb2397c70c84411a3e39ac54fc50d038a07342878bd917b6135426b8be1153e285268fd52d1cb2397c70c84411a3e2a22654c81d0f0e32a2716c399078d2a7e37b81a0934f12c40eb850d038a143c2898c031852101c07089a693a354b404981d7038a07342878d1b1a1e067468984b113a22a7c63680e101ae247a54fcd0f1a3654b468984b101261ca404c8eb103ae14340e2850f09c203844dc49d1896214342878a9f13a213845554e058aba372e01b820e9b5b12c46ae4d8780720e24400880b100a49ec3c58ca9a57632a26a1c5792606390a68fc26305923532654c07b0b4646fc1eb8ca904c60b246a94ca980f64a42438c68d115221c2615d49f0a1a07140e6850f273654aa603c05d0b0a0e825e5c045271238124cdc5110a1e10c49a5801f0a8a4c0a30dc5110a1e144c4cd841713390f3e12e9490820b186c6a18e2d0ac2170439987210a22143c30c8dad18560f3c0828e7b277a10c468f80e3162904165e584211952186c6a18e2d0ac2041473285a306ea144428980331156200493d83d507de39249c18d8703f601543b243cf9b5a186c6a18e2d0ac20414732850d0a26002c1e78c05180e102c4668ca89b5b186c6a18e2d0ac2041473285a3179654d468f93bd1cf6105c654803311562004405927b0f060f5c00580709a87186c2e08d431b9636b4702c7290e42143428784f709f2066437f4dad8e66186c2e087210c3236b473d8bcb1c0a105c0eb850d038a144c7458c051862102407089a89d171ccc30d85c10e4218646d68e7b1796381420b81d7038a3a2c202840701c226aa745c1d7038a144c603840b01c22662702cdad1cf6350c754861b0b82041473287210e5e143c2898c2b087a3a2c34d9371077a39241f78bcc9857144c2878c030a1a30a439987210c3230aa6e5cdad1cf6350c754861b0b82041473287290e42143c74a86fd088612c43648c2e9b5b143c28884312696358629e94c69a87358474593550ae232a430d8049072a0ef47248d430ac600c47554d6183a6071424581429a870b246b04ce78a72350a30dcdad19ce3a8c288850f1c0a39ec1bf92fb277a10c49a5952d1b96347c00c80e30c3614f4754938d1d2a117493c8e2d2a73159458a538d8a1a143ca1a954509ee13e471686c502ca1594324938d103138166d68ce71d46143428795551d5218747028e95286a13dc27c8e2d0d8a05940ca8565088e347c01e953902193816aaa8ea9020a399425884431c0930ae2028c2aaaab3a8ca9f8e95020a39942588e05088a110468f939b1c593816286850f0a2630a46018407080a269c14a8c2a9b5b3a8c0828e650a1e3814a9f8e951b5a38b4a968e7b096211045ec4dadaa7e3a542b58093020a39940eb81c50a1e144ca968e7b096228ac68f8049072a36b421c8e8b077a32a40708e492a9f035c1f7899c9457024c0e281cd0a1e03f40b7819d09621114515553f8a1a143c37a84f69c0b3a8c754953f1d2a553c9de8e7b2a2238b422395551ac2159c01b8e05071154462b6939e9c0b00dc2b393bd1cf61874286850f1016201c3d7888b041e192412f86c52a223812aaad3bd1cf61874286850f008e4e2471680390aca111c1c4880711161924aa9c6c52aa3045c27d554f812614340e281cd0a1e13e4a44819aaa8b1444287845f089638b473d9389003210c2a9fcea326aa5514a9f81051cca3aa471684590e523ac2aa2c1051d5215b402493bd1cf60e542218dad9cca12c4286850f0a2630a4601851707de3a2c1de8e489193097446441058a22143c0828e7b0a2636b41f58023086136b60828e7b0a964d2a082c50f0a2604149788ce6820b552c6d681051a3e52f4751954504ba553c74a955105923aa43648443154955460828d1f297a553caa287290e4254eaaa7c1051a3e52f4aa2850d0a1e553caa880471d46552c6d6825d0b4a1ca439086c50dfe15cc1cb8e2d007215848b05545aa8a3582aa8c50d0a1e13daaa7c19709f1) (ReplayFast.packedGroup 6 0x26821f8c87729d90e6e016803718e600b41618caf04ca32121c2c06d00b654441cd841f020a5444259851907e20b2415e8387045e2004403880324ba222c43b83851bda374c6c78cb505ae54521c2c1052a2212cc9de85ef0b521a1c2238d73070a31fa2f7c105265e14cc2bf8647088e35fa1f8c50d0a1e549428c83f1277a354c0829511096634ec12c8d2f0bde0e1c6b68807088e187444586470d0e34d22f7c5b30e52073437a856b0582177418e828d04950fc6a9f83f08b4f15fc2cc43f184be1464082951109661434287838707e2549470643f1900e222c082951109664ef42d38dfb07e2375a2d3c50d0a1e549228cd511277a14342878e1906ea01ec28c8d4104be54946f945199c3e082415e822f1b7a14646bc8c8b03fe03a43ea80550ee112ce2ae85a6873701b4a8881050966107c1cd85a78ab615646a084b5859238da20fc039005a322a1cdc05b00da12cc25a880b0f1654fc1cd84d1020a1ca4390850d0a2207140e6872f0a1e107c161831d15162a3c5468a5d0d360dbc2d38a9314d212443cc906c883f54fca8893bd083d16a674286871bc9169e051949100ee01ec6d285b3049d146670f8d411b7a03a4311822f1bb60a8c16b8d78896b12cca888093020a075c39081c50e5e0e1c6a082c91c6e1a6c6ed8c8b01c21a1c06b894089674ef401b81050aba398401b81050aba07e41cd95111c32387c73d8dbd06ea01ec07486231c0a1e943e8876510d60a942d085ab05fa367445b8d7900aa322a213c57f0afa108e69593831a8d0e6e16095272a2204141cd82bd083f14342898d411ada354c6a6855b0072111c03d8389152e2a84405878b080e02821cdc2c12a2204142ae8037041e1eac44587ad1012549c390872f0d360e1c1cd43f18c3a53fa1cdc55d0a22143c71b8e1f1bb6187434393450c8d02ee0f2874d06d24b64836406d9a1e02ec03640d58a1a143c61586f909ed02ee1f78c6d0126075c0e2851301ae03844c4406d9a1e016c08281d3038a342c03680bb1a0e0354691856d07360f361de813c87371444289816ba9960ed206ac5130a224e0c67c8c6d00aa00b44cd8d1303f601ec1ba81690aae168c06a8875256d03563b2842310d501b668581c5039a024caa1806d033502ee0828c6d0072156c28985111a164e0c67c80551b7d01b62898511270633e40fd807b06ea04140b4850d0a1e266c68984f729121be46918d290aae168c30e93fc80b7024c0828511038a0734289841f00da346c687819d1a52156405d8d07007211641c4880b0f06035402d8d0b270633e4a808c6c80b734a468d8d0708b2156401c8389100249ec03d8093038a07340ce848b00b60fbc1e9405b82d211642ac80390712201c4458801101a0dd462b85110a06143c25884b51a260dfc97d8cfd03fe187ca39867d0d0621ac2d383cd10e620fc0b5846908d6016c1d0416b8a1a14442898c0d09ae288a0b4c5110a2615fc2be8cf92706342a06acd291a36341c22c81050e421434397850f1a2e1a6434280d5185902ee69481050e42143439780bb1a2e1a64342844f1a86035661984d7146102ee05d8d130962024c0eb81c50a1e035463680e102d5035604981d7038a143c28983bd1a1631b4070954e81770de403d83750a22143c97d8cfd269610c40ff854501c6007c9818c6d1a1600b41f780570ed2203ca8c406d883e024c0eb850d038a143c289839b00da4ef405d80d502d2119c1de80e107e238f464d83ef01ae26644cf84d313390fc620f839b00da02ec06a816908ce0fc4221842688cf1c84397869b26e1109e04981d7038a0ef472a80e1196a0fbc06b861a87e3107c1cd80bb096203546c04169a77a1c84397850f0d3205a41f884b1087230b21f8c50d1d0a113c28b8c3282d3143c7488e7308862a7a06ac39b083e01b405d93bd01aa05a20b5c0d712fd05a628685110a1e05a47488e85087232a20b4c093020a1a147398443134d035633d93bd012604140eb850d0a2207142878513095a0ef407080d51d0a32d472a84b12a9d035628785130d0e37946ef844309620fbc60140bb820a39bc06a80bb0d0e378206ac7210e5e1a6a05dce6f277a3964221809303ae14340e2851318660384184406d8736107c08293bd1c7e0dc42ad803900da02ec72c8e6f088218741c4880101a621ac0fc81ff1a9a0af46e140d38a22144c2bf857d1afa4e0c71d40bb807204142ad8371277a144428980d31d0a02ec22c88c310161e0c3b38e3d27060e146bf40d3807211048df92a3071102ee9de8c9a80db0e6c20f8e3f020a4ef429880bb1cb23a1403d85a70b52326c9de80d708b2034c01c855b0712202c3c580d5100621dc6308503013e05a4997806d0cfa1a0c029930681a7156c02880d2817714d41cd841f1c7e00e4082855b08820e24400882f1d1639bc64b80bb085200346c840d381a601b206ac03902d6035404f40bb8072156c22083891002203428885130176546471d9383070a35f205dcc5f0882140c05d850d17b502ee2f784b30d5a00e42ad84410712201c445880b0f162004417880d0a6a1354320867d0d0621cc41080bb07e214642338426817702ec74a45198a3206ea213c5350a62109a74ac03909ae101c04f4e8b8736107c71f8039020a156c2208389100220bc29a84b1085200347458cb510161e0c01c80709d17)) (q (ReplayFast.packedGroup 6 0x4c0c21b8d0b1a260fbc2588b2c81a7004c65c80a3852a02ba02dc0430ade1ca40e685b30106093c051831d057e016a051c5b30106093ca068341067e1774147928e80b716cc3948721038a07340cf8701251e0a542ee40078ade1ca439081cd0586001c2d982bd05920c74380824b051a1772003c00703ae016c16181cd0e520c7c08287210e5e0b2415e869b0e0250d46618cc919de33140698cc680b750d467040078586041428783710ab6449c02d94b5000e001401982c9057a028c72f8da911e637fc74e8dc70b56187c17f87d68147156c1cd93bd0b5211041c18801105e028c343861d197637821cdccb50717156c22c8383100e200c44588772519075e16181cd0e520c7c08287210e5e36747138df305920af471b869b0e0236f46ed80d38d9a0bfc3438b4080b70b0c082850f0d06449c4008807100652d4417888b10ee0b2415e805b11e637a474e8687265d016e2ad805b277a028c2d484590d0e187432486cd1bad028e7378e851ba612c42208d5c80b7156c997947b0a6615fc5f784592725004e00994bd002604141cd80a301a6552c67d85572a7a341c01c805a81a7028c009954b19f60e6c68d80d31a5223244438789114631b2069c1050736028c049873303ae1c840e2952d1a26186463680e10c1a035c06940a38736028c009838b020a552c69785a504ba155c95088870f12228c639438b820a0e6c009953d083e4ef4aa5838b0a6e190430d8da68c83552c30e82c90c3636d229bd3bd1c3e18743118e37058236f21c5d3bd0aae552c1c58d9d1cf6387c0fe825d0b4a0ddc7af438baa96186c1c58d930d0e14da30dc0390aae016e1c385a504ba01e401c805a8717155c1c58537859236d21c5d3bd1b4e0dc4286850f088e0e2c403888b0c821b1436584fb032e365a20fd53d020a155caa5861b083e36a46ce8371277a369c220838b100e200c44588770f0e187429b4787820a1e1c99745378d92190225ad43d070d107ea9e8105277a107c25a81052a7a4ef420f87870aae1e6429b82c91d0a188c15e8dd28f0f04142bf857d05922fba29bc03906e2169412e81fd0a6e21ac441878710025244272838a8f330b2474e441f8b4a07f42ab879906e2107c4798e77088e1874993838a8f33169412e81fd0aae387c73d87991c4d186ea9e81050aae552c9de82c90c36367470f8e7b1c4e38dc0fe825d0b4a1e661bb86c90c3a220a30dd54b0c3636d43438d928c37169412e80390843155c1c384211009107e1b8845911924af41c5439b814604146918d67083e15641cd441f820a004c69180a31ace4ef473f954b1b6212cc287851307c61684a9e8e310072107c4008386883f0ddc0fe886b0c460af46e7439b85923aba051c013020a0e6c051841e89671444289857f0afa12ca20fd54b083e00dc657861b294e1972210d2bb2541028e009839b0842028a356cc4b09ae3142210c1050b4a552c20f855d254200dc2ae87988147004c1cd954b006e107c6d881050842550c6d480a30aba1ccc39086190c1a1ab4296879991121ebca7a46ad8a1a143c26e84e3188d028e01b855d0a1e144c10787ad0f521e2495d80a300ee0fac2d092a08843059401b954d0f12143c28983e500ee028a20fc26304aa36c21cdd4bd00250e1612f8e0481a7144428787d480db0fbc603405b8a1a143c210401380b601b41c2839b083e004c06985a30d5a04142ab93bd0e661c8441086c50ba6221c3c484b90c32035c3cc482180b601b41c2839b0026107c08285570d5a034c03d850d0a1e13ec0b280a30f162224a8f40d38d5a107c0698d4c8f47155c95b40d3820a034c2ab865d0f4e21dc95b40138026325c02d806d070a0e6c20f85a300f620840098c8b0d5a04142ab850d0a1e0e1c210c80b100a1e2c95d80a30ba60594aa0401380b601b41c2839b10421ab420f93bd020a26241ba807b0b46266470f82c9020a39ec2ab87210a221cbc2878e370c3a376c34d868715522ab446f8421045e1e8c00980551af12666082839b00b601b41c2841f0b4601ec35685570a1a143c455916110161b143c580a302ca13ea4c4c5571c3222ac4058783045e54046be4821808e15d493c47d5935626ec20b89b28f33155c2868511192e326c03d85a30c1a547c43f888724f61e24a8d83d70972101c6188417187d1ab60168c97006e00b401c841f012631cc645802b020a1ccc0eb87210a1a071439785130aea0e5430c8c7f01c2002464883bd193e1a7c34589a0883f107c73546838ab60e1a20fc07b06ea107a30dc5110a26015c02a84b39c9e4e0c6c4441fa77a39fc08285110a2637ac20f82c90582359c6e781f9006e381407486230f4a1d943e882a305ae36249c18e4f00ae32ba20fcdeb277a39fc082850d0a1e3abc2ac861d0d0e107c6b38e050f56222caa98642883f1ca4390850d0a1e0b0c37f955087370e1402d806d020a1ca439081c5039a1cbc259839b1c12097c6b382c91d5e37ac34d836f0d0e0af418e949887374ef473f81050736024c39987210a1a143c19181970c363abc30e84fb0d8a186420f8d670ab237ac10886872939186e0cb850d0a1e551a2f7c0551b2114665188099135912ce1c28093020a1ccc0eb87210a1a0714289860d0c322f445fa840701c2264a20fc10503ae1c8428681c50e5e144c164869b058603847068dd70d0e) (q (ReplayFast.packedGroup 6 0x144c9c1861b133a1eb440488c32a22119a4cece4b1131186e4cd8bef0c3a0ddc0b58013104215740fc84271b12267443588750c3526762d085a307d635f24cdc37702d6004c410899b293e119a4cdc16b086e22642ae84270a22144c4618465100621dc30d9383256e393a30dc55d084e4adc6c444678a22144c7324437802620840b4850d0a22143c28993bd096610dc9c184671c2611043978e4288cf004c4108169277a12cc2898511086e4e0c9cd8bef0886111c7218bcb1c2510de0b493bd096635ec21b8bef087a111c68f8d79077a119a21bc169277a12cc00988210a1a143ca4f8d7908821cbc6c1416b913200c428885131336347c4ce84370966112c224844517de186c9c18d79077a15c40b5461b9c2603547214437886e1444287837f25f654b4218934b0c362fbc00c801f0a8a394422f930305aa384c6bd8551045a4e24410826f04f2393c4578da0933b267421bc0e701ca10dc25986350c35267644c80312909266e07e81c503a6122c09e44378a22143c07180e7086e12ca4ccc6f70bb926262d588511b4123ce01d92d491931f440ff886b054a1684907461b8a22144c30d4883900a21b695d85ca8e531ca4259472f832a13e2394d3bd02d1186e6e093831add109e46f8426896714442898d7f270638f2213c4270e52186a213c57f0afa21b444c861b2a4e14ac2bc8bef0d0e237c00980071042109c01892d511061eb43d584b30f02222ca1a88c90e5e39ec2238e3c91bf03f49aa472f8a5614cca7e461ba6aa074c39782ef0afe15f4295857901fa186c213889900624b543d287ad24e21e044648d7b11be1434289807100ea013c068822d051a260a46fc57f0afa15e407e861b084e226401888c91af6004c410853100e2002c027822d04de09e46d0823b04ae12cca1a83c291934c0c0278070913314442898c91270631d2441c52b25aa1e9c43b948a90db14442898ddf270635ca410c5110a2653ca3ebd25d0ef11f5601f8dcc8f3301542cd87b1043d109e2888513084d11960b480070026041428793bd08ca354c65f94b5273654fc6a68d411ab6156c2208383100220bc6d68787858234ca3bac08304991ca616081688e4316cc42844fd8f06205a232c169020a119427e867b273639ec2ae859b10fa1ebc96a803119151196082855d1b8a11940b48105273615746bc8c8b0d5b00c402a945e88cb05a49de84fd08ca4e6c70f44658a2614449c184fd02d2004c232939b199d11969cd8ddb2736384c28794b51c32041428685112a7e389c25884651c461a0e1e184ac88cb1444287868b08ca30ea27ec4fd020919062b6929482d3004c65c81691a4604140038cf509fa50d468344fd8aba37120b4c00719ea04140b48211006231b20b4c60d0aba05a4a6743eb8a1e144c04283ea83af143c28992f0800f186c082800703ae13f43208d23293e341c2ad952d1a2605a4287851325e2343c2d18377057e33f40ff86230eea20244558c6c8c83527c683855b2a5a344c1bb857302d21bd415f85e10bc633f430285a103fe188ca20859889fb041430d81d7000e1c84397869b1a5233fc343850d0a1e13f4320819909f119066918d290e521c8468086ff0d962ffa27ecd2919fe1a1c021850d0a1e13f40cc82cf2a4e344c30e84f70ab205a43628643286a22646838877265d13f639487210a1a07140e6850f09fa02c437d80831a020dbc18f89f08c37001c0eb85a9832a550a0ebc013197204140e987210e5e331c11782f119820b2434d8cef03ae1a1c66982c919de4ef466d80470b522bf416b82bd198916a6223843d199e337c2ba8537877a0e520ebc399198e04141178cc10afe07ec0eb8ceb0aae4ef466d837719de1a1ca8685a90b3654f443a8cd70b4621aa0ebd1272a22333a02dc1fd0aae5332003c7290e42001c02d953b00b6001c0eb82c9058614dc7578e9d0d9e38322d4cceb199e31a4669855727c514de29b86c90d9a0b0c70445379d321b2c1618dfe83af016c0038013020a1c8439782c90d36075c74e8de90d0e08bc6f481d30e5e0bc46c18b0b05ae27420ebc2c303ad107e02a839b9b2222aa0ebc7210e5e0b2434d81050a1a075c1cd93bd0a6e107c2d48c5309a630da20fc50f0a2612c420f92f11bf1107e08287330e42186c7578e6f2a96107c6da461b8d0e110c61b45379bae379429b84b11bc114de6f581050e661c84aa58d93083f186412d860d15690e6e0e2872106de0b242878c4d16ee4ef42d4839b1bda110c617439b83a61cbc28782f3160608bc17841d78a1a07140e6850f19de331c0d0868718a6313426b8a4880b7346c0038d2300b634a436487290e421bf4082872f03ae0e6c2698cff0d361a1c61b439b9a520414390872f0a1e33fc34d86871899075e69481050e4214343978cff0d361a1c62940d38d5a291a02dc0071a46004c65c80431a361ca4390850d038a073428782bf058a33f418e819f1a021c0c3678b3505fe33ec041824905164a3a003c0130a1e001c65c94b51a1e016c06981d71a5204143948721038a073439782b7033e340418f8cff06de543a0ebc1051a52156467d85ab03fa0dd40b48cfd0c3e21b443b8cff0d0e166a069c50f002632e4a5a8d0f00b633ec0218d1b0ade1ca40e281cd057e0b1467e8321033e340417f80d30bbe150c2a580b10a22143c289801d0046) (ReplayFast.packedGroup 6 0x3ec21a4e9189de1bf2745c1291ca13a1608b93469bd70a9c6f5831c9cff102c5ad4e7b837a149a1d8c3b100d139ce0f685d492a719844a94e6f875201a26b0c7270e5a358236bc4e30dad33f639a873301e633f2735c3b907f9153e2a4854f0c0539963a383649cb30dec72c4e618b0e0eea72cc37d0a8e030c1fe4e558e8a1d1c5bc477380621dcc1054e5180c637ea727c587076538f629c8e3c8bcb35fc2f24e3f8e8e1d2c5e14b4996922d3c2478b469c7b14ec3014b018cc62c02599c14d02962cca2a6c4dd17d9151e2a3854c9bf71cd439387330e3e37ea71dc5b507cd38c639a87331c47020403f81d89c3301841db4e138b6e0932706c3c3079212841dd4e09811607626fdd3490459370e92b8dc3005137e615b83209b3b19846ce4df3822e4d420bfc17f016137ae0e382ee9bc3005400e80b09bbf1a1c9184dd789de51ba6e9c5b70495373e328872e9b9b010c9474c97867e0abc64b4dc98276044408c93a89b87044409d4dc1a56213e2458c1dd066a22c469b8d889b7f15142a586029b6705546d94db582ba09322a6c54d0c0536ce393833f0b8636940cd4db1894a4c3a6d7c5ad0bb936b60aa833f054e0c726d3c203040e0bb26d2c5b70ee93686393871f06961bfa6cecb9b0d560cbc6cbc8b30da9230628484b70d52213c4604d938e6a1ccc0c1811b275207626c8c5ad0bbd266e2fe899a9b1f0abc18e4d898e7618fc3484d818e3e1cb4327869a9aff0dfc1bd84809afb081c1bf86350aa50aae15593d68bcb17942434d7b82ae06726bcc63f0da935ce0ef89129adf137c54a412f890e04bc2404d6d810e09326b3d33b099d358626781c709111b5ea1886d69abb0cd44e94839907211826a9c4f3277d3536185824a9a8f126c2944d43854e4aa26a0d431277534ee091846a9a671bec45a4d238e3e1cb469149358816101449a4d2f80ae520427ec4fd00dd34ae19c82b505a134a639f84df0a35348e2528698825f04bc21a4d1f80de1da63b587689a2f0cac9d24d13899a131c0ad933a914f22744534d0f89de1332685d383078501aea0f806a9a0f15f4a004c9f80ae327ca6e4d01806252fa67ec0f703b133ee0618081010a26ac66083fc99f300c432e80570ee504d609a82f099eb00c401b8ec68b9b17343d44cef8fae5472649c84f0fe9069e01b9089192505f60a688bf28a505ee0bd81a702f933ae01d820e99bf1c9c38f94fa99b7117c62b4cd786160d32669c5c716bd333e2e38b92999305841904cc5a5ee01d2661c57f2a3a1ec63d8859896cf2d9c2038b789983019423c83b899771de40374cb9802a52c265ac71f0e5a195434d4cb1861e093a657c199015d32a683692d90ffd327e99a806e99371a1c91a4a9b880e2a6a64bc155063932464048b40990b020c0564c7b952a29741948a6898eb0c7c2e1815d016131ce90e838698db158ca5749d183c22742634c0371fd531862ad8cb091ff1cf447f4c5f88a62c2a62bc569256526662b589988d430d643504c4d80720e22625c55729d931062ab951e986307c409d44b789b612da5bbc56916ed28ae0988a2a985f0cc49d7465d80621972616c03f294530ae19793a68e1707b43854c0783ba4f02461c1f327d10dc61b888c28fff1d343ff46218eaa18825e5c50f24a92dde01f83869683156c4554b35808a4e8a596c45507112c2e2b28388960712ec1f442dd8cc60b7257ec15709952ad60f68522953f01941da4a97838e06fc0ce4a8d80c20762515c22905e127461b092eb0b0526ae28980c303b1269e101837b0b1e02ca4d0c8571065267e2828509188126762de808f09e60fa24cdc5f90aa5262629381bd03821334393927c91bf18ac32c4815811a13041f447878106093a397c71f0e4e1bf229bc1eb06dd11960ef8176871707749fc41d79ac210c20b5c57526a50356343838a8013187c1514007800e03540048e3111be1192085c03b02150026003846701aa35040b5850f0a26075c0098ccf0a6e00249788e188a6f1574a768dc910f9075e003846701aa35042ae816b29da21f43d788f281ab237c2b8801308ca03549208cea81ab004c06a84670aae05aca76887510fa20343d7951907de075c65f8cd70062083caa582571985075e2ab81d71a9a0fc601892d481ab15c406a8013248231a206ad52d193615c493c804518d20354a9e8ca31456325a1f5d2c91459001e23383eb000e05ac46f801308ca32fc6648ceb007e09840b343eb800e0b140b4816b0ab600cc46f80131b5e32fa0b4c81518d1001e0b583eb11be156c0038169277a354c01f853687d7119c1f5816b11be156c2328d67007e4b543d687810ece32ba1f5c899045e05ac1f5872f0ab60e241f8880287d705ac46f816907d61cbe019803f18e50fae220855b06e6109c1f5872f101a262443581f903fe1e1a4c4c4270832188c1d18057058231ea397c50d0a1e1e9496a872f1ab50fae2ad85a10b460fac6a692d51b66325a44cc8df000e08c2410d49f1795205646f80128a6f3aac64d44b3902a1eb2211c02f0ecd05ae0b5842308cf237c00343cd83a607141e68394886f15d4025853688471444289842282d705ac0b48437277a12ca21bc16b0026208444c80310aba07e4213837713362fbc30e84371af6119c30dc86b2559119e2d083eb131238ea21bc37702d610dc0b488990a22))))) (q (q (q (ReplayFast.packedGroup 6 0xe520a9c115021e0d749bf81d902a64f2a9f1c203050d4eae9329331050d4a5e0f08366a40700ec96a9297020547de901844523ed036e0f093ab01b537266e4920aa79f18ac15a4c8d8a7232329e6c25b21a101861d983b900c249f20bec1db066e02640be53c180920e429ddc5af0bb94ea61a28536800f001c08253a783e612a4086c7590ba9041e0868005020d4e4e1bd9392965b00bc59653a5805e540a7a0c5691e814bde35b92f69cab1d0c72a4d0f8d6a343a62fc03318bd36c63ac8db0855719c41554c978d76325a6a9c6b51aa504d633b8134a6e30d0ca2d5139a6e244e45df848d17614e5616586f705a14e4e2c38552a71b098c84653858e8a146a8a5d08f229544e69b8849322714dc65d28ba909222e827d0cfa104c609748484fa19f42095c7c0534b950e2a3c2028a90a11f4d2c84753538b6a0f8a837ca6920de2732735d0fd1cd640029a5c26504b609847bc508fa11e3dfc12b8f9ea11f098c84753459196416c22a843b20e937162b48dc49faf112c7eb522b96aa0cc450a4dc9a456112484049ed9b9227b220ecd13083a008c99d9384a67f0a9c86b406b8aba015c0355327a1863f0412a9140a11f0974132908e9d2b4c9c74a4dc99b92425c12e8f88a64f09741318edc93db45547fb825521e50d864f68360a5434a845c7530b80fa532252fca6b139e0c9c52f52fd9f9a433412a9144a5f70d1c99e52df80ba4c2a80cd0e92032112c87d522d97ba2f6c2028bc8a443495c86c51ff8aca43fa820d03b2096111c8204ca581ce32927a0c5610ab643f279cc55d0ac615a49044ed39da6117c22491ac9da7467422591929da33ce47688ed3088e3b6a79ccf3908be11247a54f399e82112c79c515d8c3a19228add2a307a944e62478baea253503c256506d8cae41b266fc7270e3e1bfc66f906d8ca24dba75ac32726893a5675a82571d6539ae12a915a9cb33b1c8ae8ef29c6301540354dc984ae4f326d9c56300d700c40354da5a1ba453c12991c89b43495c0a14cc5915600cc6624cfd84a6478a599cb3323fe483421e91f896672ccc21d845324592cce91a844724412cc602b805522512c4e01e845f25bd18d631a8e9495d3158c96a4adf85961be41684a0990ea312a1b0c36113f5153e77d82571dc1151e89c8257216d0e6610b86570aed060e1c589f514ce0cac5864113829608d41824027804e0a2c1a581131b4207a46d98295022e3a149ad81cf024e04a40cd8cfd014e02941008e591b85009e94682950516009c2a3854f03060e621b0cb13065629b20c1c18305160a5401381ef02261c9c38f906d1d160d8438186fd0aa30b14118441589ae2f621b0d06d025604940e38dbf0e4e4cec27c84cf0b6a4b820c1c28b052a009c0f7829102261c9c38f81830e061bf416282c7264d060e38f93a10a9e151c26884ef03060d841ccc1ef01c2449c6e4436183de024c836812916860e2c50181dd06c20e643a58d6916660bcc56f439997860bcc574438b87160cc41938a5a8717272c19289e6830707bc0c1872701c2486405f8e1325ed060e1a087271b4a31d497b811926b5009e14a828b02261c9c38f80270dfa195c32892fd1cb228244cd40278516044c97d802703de030c14a82910e4e1c7c2688e6b25fa024c27c933f0162008c7188081010a04ac1fe84cf0732105499d86510aa21bfc191838b030611a624583c883072d644fb8b5d03be060a1c5c38b0916050407e84691436287c2498a1488d305ec97387f5275e409c9a5438b87164d8c9a5874b275e35a43fb814b107a2cc42348b38a697313c59b8747268b052c6b4533f842a0464993c13b1d1608c2735d2fb1cd54c1e2569316a607080410a80289cd707bc06192fd1bc239ac05881191b2539ae2fe8e31010a04ac7354d938276050409584ac804f17e41a0930319be384c0138d92a6071c9c38f8341256213e438152fb8bfa17e4061871f03ea149c27792fd11864e8496d8de11cd54bde1a0831ea5b346f413190c099fb1c9c38f86ff0596194467e4db39b660b04a2d52c99fa2098c868514b9fa6452c12a90d2a0df0c9c1988a5c8717286c4f4838b139941761958b0e9fd703d42184a0980360094058438b864a4d8a1b0c3610ff61fcc3cf8feb0fd21d1c5048d690716053458d4b4da0de111c82e4465829a135c2324b4596962d145a652bd8aba069a95bc2170bbd4ace3a58368960319845804e678ad2399a950c40517090b6e33182da95bf05340a58ade96672ccc5074273846a09ca844c203040208c25a2c4051689364e1a08db51b26081c4cd4e3d85ae0c126c9c341055e36d2089c295051616b42ef82171c7a07bc97e81132111060e3a2851b10c620f42348b5682270d2c0f487270e3e14e429f8541042e195c16982310e020b3408981831b260b8c3995291822e0b4a907c8910c2527b690789ed064a274a947c74b0c254a3638f872d24ab194c34d520f86620c9c53051bf9b4e54da0d3c255034d45865638235163936d686b8db52681449e0df81cf01c142261188e8b20db04ec71881190161282650489e713b24f3c4e544698cc211a267eccfd05693fae3cf8a1f166605e27afc49d0ba93ac60e381cf0122495a757c63f0926137c99f4eab80ba088269bc4f1277d23f669b88fc9d53127409f47338e6a1ccc728939504593a8e25094429d2b) (ReplayFast.packedGroup 6 0x344057442581aa32cc712853d0a16141c284850509d238bc2128e210d0a113c24a8845104e215a212c53d1c4a13a4717850b0a0e142428288131c3a18742218425106220cc412885790ae39d2409c53d1c4a13a47178e41102512ce259839c9027142c28385051bce11c4708839d1026204442c88271ceb139c20686c529c5394e6f38b8709362f6a720c53d1c4a14ec28585070a0a1174682934f28ea38441ce8811104e20742078e411c2e4ecc73683d3199a01f43c38d9a9c8303446c68ccd1bc7035c6444d8d810a268602080ac8a83021405644e98a16141430689a1081a38744118829101a21641ce8d271c2211742278d0528ea388206accb30aaa15046c680d509d200f46f18459299a0e0c4008ddd105e26aa6f1c53d0aaa3a5c68c876f299a208c4128e87101a200c1ce83831c82111ca3a8e7489d303542aa8e3509d20e1c6eec80110062034412839d0ede3a5c73e8e4d08b23a342388de68edf142c2828e9a89d3142428284530d0a4d9c1c440d58ade15542748801101a0e7406a44e996ee0e0c22c8d5881ab13a472080d51bb913a62aa94cd0ade378ca678e530ede00fc71a84e919b11dbe874876f1aa113a62838505007e2ddca648e35100e034473a885908b213a2a67c5070a0a35547438cdd16ee532422c880701a221642744e538aaa15bc29e850b0a0a394c23888ab1016200c3d78825081e0344a6795092675533e7258cbc9bcf14245eb4de38aaa53342858505007238d41c38803104a103c06b8de71ca639d406a8de29bcf3a1c06a8de69ca711c42848bd708b232826c6c541196614f42aa850b0a0a37146c68039299a38d41c388011006203493d8825073a39b4206860d299e15bc6a88d451a96394c6aa54cf9cfa39347348e8d1ca712ec238842e9b1b32cc2aa8d8d088e1dbe4d5876f100e0e0a6c6ccb30a823714a67853d0a76155428585071b1a15bc6a894a91a9653346aa8e531a8a0e74408880d103a20041e98003070d394e284947508e233cc22f8bd69b1b32cc2a08dc5299e13442aa850b0a1214146c6839d299a394c22f929b10062094206860d1cfa3a34726847117ad5336284850508a61a141c1936790861252729c53d0aaa142c2828e530706200c41293669b1b14ec2aa850b0a0e1414408880d104e2074400840d070e183400183d31b19394e29e850b0a0a394c9b3c40d0c1a39f46908e8d28ea3932729c53d0a76155428585071046209493d880316820e1c00183d326ce394ca668e5728ea38e2a66c53b2999533e29e85550a16141465e856f19d218342068823104a2034401839d25360e0c2298cb7888e32daa66d4a91931531e283850509e64bd45f64c83990652fe37d85e09cdb142c2838e6c8a83150465953679a1a52a46884cb799b232dc668947519b915062aa85070a0a329c9b38e9308b222ac2a0880701a2035c42c8ce509d313a4a3ec165015d4d9e2aa80331c6a39e429e8ead269e347422f8ea69d5b142c28385050976398c4558801100649ec4128e8f07a6103c2068ea100f603443028ce5015e13cc2f04ea78a16141c28485051746300c6128c291d070e9424d83be9ca7114c22c8e871ce251f472d4d278a0e14146934e35888e0e249b389aa9b1b3a5c6748e69295239f24d5c5070a12187421245418a1614142078805070514fe30e8c5d0a8214fc28385090856109407180e7087a34147108041032a00a40558127027226aa4d0c5070a1218742218d8d134210926c6c5070a0a1b2422184e69ad7007c99d4d278d92139a676c295015932ce6598ea71ca6349c01794bf1c6a3a0c41687830f5e000403880d700aa33b46c69435045e3ab46b5855711e5520603f808524f93a3e28585070b460f42741d4bf1c6a142c282840d081e183406b8e82873b142c284839c9cdb01ec1e94e539d4e52fc71a8e531cda3a3c411850b0a0a53347568e9b8c1a1032747c50b0a0e49ec1e883d30b4601ec741cead286a33b2729d4bf1c6a012472995111d5a05aca678d6b0f4e4b14a638cec9ca752fc71a804906f2142c28385051d36533475693c124f214f42a08ea70c1a1034411880d1ca63a3ca7a8bd9269e10e47414e538a120ef465994811ca553d674d850b0a0a3a3ca4c8bdb179e2fd421c85c507ba3a0c0788028a9e72e3c5c28b8d29db1d7496854cf8a161414412840d0c1a3a9aa66d4bf2a2238d2a5fd4bf1b8a35aaa64c50b0a0a5322a65c041298d53265bb8805081d51ce285850528e552fea5f8cb2a98f06549d154bf9d4e2d042f7822f1b19188e31182a2a97b1a2c2cf43d78b460f5aa58c02d00dd4c4e2fb9313281952be4bc8b8d080e2e126cfcdd31b3e49f2a53c4ef1169528e1ad866d0e6d0e36047838ca90b019ca42549983e6148aa45c66b0d35522600d80250159490e921822ca90b163c1db547b8ce6121a3f6c14b0fda4fda316c6310c5a1cda874c459088e43a2a39cb77081a20164138804a8bf189c312873691fb07843a388fd06d1516e0ed8337013205e2a29d2db0d7e16f418f544386660d9aa20c44f08ae05ea8dac6690cce154a326c757270e199c326869aa34b46948da8447232950c60e78400a83f126c9d5c3a5078d01d614b8073819a18049d5400180ea0004039540f867e170a9fec759094a1482727c3b31c9e4fe62c58736a63f4c7c0ce53e98aea)) (q (ReplayFast.packedGroup 6 0x80462e85030a12215c7368e170b62177c2f184251be209646cd838d0ba2197c989828f1319109636285070a0a0b0c37d8d051c4a11742734213882620b43d782131965104e6f1850b0a0a103a109c559108907b662e80110a0607b410985df0bc61d4420984250bee0a54a44881306fa52d45e5862d278a0f0a409cd5310260fea212c50b0a0e14149708d531825104e302850b0a0a02bc0688413104620b493d87af051e51846cd83d91c2e4e8c0218c891c9634fa1ecc50b0a0e01f42d583d88427142c28385050b4216c42d98e171b3601f41ec881b101e20941ce8e110426204c6a984249027142c28385090a0a30e41d28c12884b142c282881283db0044659850b0a0e142421285a10a8616bc2d685b10b66385c6cd807d07b2206c4078825073a384447681ed25ea34dc2f08ea71a8e3d1461e863f187523b62858505015e378406883ff08260eec302849b0bc2211e3a9930e884b142c28385090bbe178c3ae92f5015e4c3ca37849b09de302ca5a85f707fd01fe7178011084a08044238ccd008601fc47685df0bc64bd405148ed8a16141c2d085430b5e16b42d885b31c2e366c03e83d91036203c1ce8e1111da34dca078b9714fa2c6c9328235158923b60578de107fe0eda03fcc5d0a16141c28185090a0a23b45da8b9914fe2ebc32f85af0b5a16c42d9926524fa366c8b080c300fe503c054465f8bbe178c2fb87510d6a1cdc337865e908f00442828b8d0a16141c42385af0b5a16c45c28b8b07fe34dc99548478a0e177c2f192f51716375c99544259a7e32247258d3f006232cc28487a5101a0e7470884251c42211c70e84711711211e3d687810f4a20bc28385090c3a548a212c7ad1092337465941b58ea61482008c0110aea14ec2aa8cb30a0a10944238ce50c1a06d45b4899f1a46352c96d94a91aa2380c69c86cb1c62065427884f319e6112c61a4e3196d22cd46a54e0383322cd2691ce4b19ca18345b48847008a155428585050f4a1eb43d3880d105621dc1ce84130b3e034434285411c7238c472d499f8c1a2da44cf80450a1614146ac8e5d010a392c3d6882b2596104a611c60d0a161414206882d183f1ebc7254b698a161414747840d1453209440d499f8c1a142c28286c90d331034412882b110221ec95341b5802215b465984251c06307c342848b108e3394049850b036a1c344cf875d25fe51b430c85211ce61cb439385f709a232bc34c86ff184628a45b486cb1ad1267e6598011084a380c60f8685091615b4282899f1c82348c5df499f8a1614242828c0d133e3a0e2fb8e758eae1862691ccb300221094701848b1a4539063ab8db18cd61a62691c50b0a0a0f1c1d28bce983f1094659868509160044672860d108e14e428585090a0a307c5de8c3f2756306260fc04527ca0f1c60f8d231b6204343ac81c103da1a640558cb90cd60214a464c1f8a16142460f941f1889380e4238e0319c938c61de83909c07380c70cc39d141320345044e03993a323c1de93e49aef20ac43d859e99cb15d42b68d65108e15546728e8d195a392c3d2880d27ca0e741de8e4c99cb337442587af07e232b266ec6850a12141424b4a8b8a120ef46568e4d006234ba275c0d709d61eb43c08000908f15b42ba850b0a0a2a2c6b2860d081a208c414880d108e0e746a28cd90aea142428283bd1aaa1a1424b4cd98a161414a794a8b8ada14f42aa8a8b19d218346728019012a319c66c933b1c961e943d3880d10ee0e742cf8cd10d0a11c466e4ce599d218341c88c6700622ba43d287a7101a21dc1ce859f19a21a141de8cdc951713ac274856d0f5a1e04656885581ae0002429c0d7195914fe1fa8e1889d700dc10844e98a161414306840d105a1ebc962442580221094672856d0aea357c75092c50a1614143d6882b081e035c6534425802201142b68ea11966141c282842502ca14fc74986c909d213ac03b808510a6398c93d83d68a7f141c2828199298e380c3658bf309e22fe2274c50b0a0e141436484eb10aa2094965840e884b0044022856d1d42142c2838505016201dc0428e630b460f6440d8825042713a420740d59912084c6f84011884a0354659853b0aaa00442b78d3f0a7e37c47208ccd1516215ca638253015e366c0688851191238c46bb4e418a7e37c42b78d3f1c56142c28283850f5a20ac6f1840e951715bc69f8e2b0a76155442b82530bc2366c302946110a209bc6bb8cc31911215e28585090a0a2a2c53a8a8f1d062a1a29fc56f1a7e155428585090df614fc42b8ccd195e2a2c53a8a87286e178242bc6fb0a16141442287ad1056204a422c03725a914fe37d856f1a7e142c28288451c2e1784302840d104620bc29f8ccd04aa366c2e8828d262514fe29d8085296a52a429f92e0908b1bec29d850b0a0e211473683d107a633342d580771b360934657828f0bc1211637d850b0a0a206c4128813a9c61032008c42501aa32cc28585051c5e00444098823081a20ce3068e2a9063098498448138a7649ec4178e8f1c2e0214a5492e107d214fe70e84c10a7d004606a80111999028613292c0802303547178cb30a0a142c409840f104649ec7478e17105a1e2c41784250a76141c28485771912228c0168d9b011e2c0c70e861d135610ac22580111a0a028416182651be1204e06a8de2884b03542128e2a89d3) (q (ReplayFast.packedGroup 6 0x51ac242448183920fd4267439d890612040e7872d08010d960f9852883db50441b240ab8a0e1424055839d03da20b4a118c3c905b02ac284850703da0e7465993a10eb230ec31f8c2483db0354055839d196620b41d28853274e07b2429c0d50156212e3a98478905b07cc08685d50e3a1c7c3a98487286207b2407c3a70bfa10021cec5071966035405584790eb20e7223cc1f30ba90e763a9839c83db142c28381ed180510962298e2a81ab141c284850508f203542128c3889cf0fec1fe872d0707073c24440d581aa01fc659880f105a0e0c27383fb07fa1c9c0e484ce8707203c06a838307f6203c1bf847900221414425842d11ee266a1c1c82d070601fc65983bd1c56329c2b284591d5a3a4a425c5090a0a2f92416c479105714145c648298e4a1c6c34d48278d8a1402411d1332589204e0b093dc901f142c28284790a1230342508b988d9b141c2828c288707004406a84790d9a0e0c28585070a0a30144828c29120e0e9434c8d61085a266a366c4790d7314242828c2688f34e9c253847889671d4c35c4479893a1424259847909de2e844078cb30c7e1b32407c50917611b362848bb28d7b2fa45f5863f17ad12ce24e85070a122eb406a84b3288a2622259c49d00fe0044659850b0a1212ca0f6c50b0a0e07b235cc4ef1cf6343a34cc3fb24fa11c41d781c90a6a133a32fcd6107f514d635c86bd0aa50e5e2fb927c81ab0e5c24e80d500fe32cc2828e930a6a38ac22c8bda8a6b035403f8e93002232cc2828bdb24f211740248d1c89d3159c22186cd22b90e5e284850517ca14242538ba1094e035403f8011072e32ca259c39718010e7e0618400872f3a4c22c845d1c56069468e40d580fe004465984b301aa12ec73c84e71c8e142c28483c3194e0e5c02b89ab29860e7a273c3bd194e38ac73c80330aca38d206ac4b301aa141c2848505094e30e2259c0d50a0e14245d684bb01aa00441c7807f1966142473c8e2b088e2e8223cc5070a122eb2215c72d07e6122206ac0d50a0e141424e842589422ed21cecba3177618fc5dc421188f20fd40ec40d5893a32cc03f8211097603542828bda842332cc008807f097608447158397a73e39e42258d1c8423084425083838a0a2e92108c07f0022126c1c78e2a83db305431f8c1681ab111c73c40ab8a0e14145f6407f873a0e5c1088383196601fc0f685070a12103470b876f104620b441787af0156387430e89ab0856112c0748d051b760af415c80d51a7d02ae23880aa881b18345b4439d84220e0c00883bd071d0e5e1ce840d04220e0c1de807f00220e54650804b072d10361088383077a01fc3068cb30022142c28284251846103441488591a4e11741ca8049009633ca212c21107060ef40088cb3084a11741ca804918d51096659855900fe18343648d2710b2216c442889f0b9614d4324439d996601fc0f68e25196601fc364860d0ab2142c2828698842332cc03f81ed00220e74708821102d613a46a2439d9c3201fa108d24102d608421c1ccb300fe18342ac850b0a0a0e0c3428d7708190e5e6118d5887073274659807f03da3884306801118462da46aa8e5b00960e5a0f6c60d0ab21dbc5b494cd104620944068803073a22ac64a8c9d0706111c4558c8f19320e0c22c88ab08e23284055c5070a1212ec5f140a9808602a203fc07f015654440f643d38b5e16c426341ed80fe02ac0f683d3084a4f0c65987130a0e06bc284850509662f945eb8be325fe12545ab84f109de285c5f5833527dd12ce28585070a0a0e945e78bc9179a12542778bd50c7e2f4c3ac8db0892b346422b8e86884b32cc28585090a0a4f0c2098bdb17ae507c5e44413889e117468a440f8b62154a1e9c1ed00220e161e3838e83db0044659841324f205ac9e194352a2200ac1de821107a611740f6421198ce334465e84b31c9507b69e183bd02d6142c28281ed18e2351406b839d081e209c40841ed8022142c2828211073a07b472580d70f5a20ac20742118a16141440b88110f5e209c1c28e4b081a084465043d38a1231ac68480d71a5d08463028c8283db0e3c1de8c8e815701fc0088cb30a1214149cf8d2101563a343428457092a212c3d7927902d600ac1088d64815705ac1c792411aca2a2c4298ce880ff32cc2ac85070a1201fc0f680ab007253341e88e35070e3a347348e7d10020f4c4068e97073a12ec726847117c502ae03f81ed196615640558e35006632b2055cce918c6156428194cd1d1a0f4c74b841308be34840208195027204dc6568e230156034466244138a0a394a1e9c55909a21164a668ddd07050f4601c8e6d25460e1a109c6150e6d07b60088cb30a161424282885703da084c207840d01a218142ef8d910b42152c2d883d3015e0f4404c932b142650cc50b43d38a0e141497a8d5317d90f462ac94cd0a16141c66a83d1103649ec4078801073a4a6c65b838284271564a66850b0a0e208c412880d24f6200c1ce838711564a6c1c1802b000600e422383d30426177c64a8c67051f021467642138a9616c472b8e391cb651d468641ed99661564a6680110a16141c28285e30bc216842a585b10c0a10344118825101a49ec401839d07a24a6c1c18e391cb6343422394751cad01fe717807f03da33340088cb30826208c414880d24f621641ce8e1106f6084c69f8c8901ae) (ReplayFast.packedGroup 6 0xe761ce9037088e40d21cec45f089245e21c1c6d30e22184a0d7c84f107504be0ef8c0880ff0d1498a4011873a04bc1ce83d909ce125400883830ae24bfc03f81ae87b30e74425838300220f64283850b00fe1424605939b084a13fa1ecd49907390e0e03f850b07922e120d7c7130a1606bc3868509090e0f645b183831445139e2788ab487073044600863909ca0cd49d38c0f05560e0c1798af687b3004431283d8890f0e7400881f3090d12563a984ef0a41121e2ea8523021a1bac32c442b89424c820adc15f02b5109609581e70279103e37b85e2881b0afc18e439d80fe142c2828bce815722fc36a407f8a0a02ac03f871d0a122f947518b8c83ab15c432c40ab815604be24e8509094e2e22055c07f0ea61d6405580110a12230c32c857107922e22055c07f002218e431580ab025e1d643a9876103aa122c24e871d0e2e141c0d7870d0a1230f45ba8c3b073a3a942848507081a2dd20eac07f025e1d843a9875901560044315871d0c721c4c28381af0e1a14240ea8c3d16ea30eca4c84d1073a0e0c206c2f327ae2bfa1cec5070a120c8c19a8329146a492459743838daa4fb473241d580fe0044314871d264104be28280ab0a0e01fc38e871f002218a42848c39025e0e945da40ab83aa01fc38d871f002218a405584cb03921004284850517ca0e945c641d580fe1c6c008862901562bf426581bd0eb21d4c3b08523091612740ea437f877a104a0eac7170a122f5c5f58be9142e2d5c1ce82ab15e102ae2848505015607545f2421187f6120493e41d5815601fc00886eb09a214243ae876109e22fac5f380110c721c4c0d7870d0a12285c5ab833506ce4fb499140ab80fe0044314871f0e361c74281812f090249f426093210dd61c8c28e80ab0a0104be1c184008157079c108407f8022141403f8487092a02ac314812f0a92139a097c011015618a424a848700fe04bc095842a825f18ac281850528be0d6c63b8c59081a2bea055c495090e01fc282855503aa02ac482837f13361a641ed85530ce6103c097437f8a0a121c03f8011092a15c45d2837d874a0f0a055c495090e01fc0088505015615c4a0e8ba4815712542aa81d5090e01fc2818505120a02aa0eac37f06fa0dec32f40ab933602ac41685350aa60f6c93e81d5084a1cda2aac48700fe1b322a4c3a517491256243807f0d7112262b585da890f121c03f850927422e82243c49d0baa06fc0e093b100fe2e1a216c4ef27cd103616b8c5a873b0bcc458407f873a01fc28493a117110f460b0881308660f421fcc16107a31b0418e43bf83e20dba1cec50500fe14245f2407f8a0a141c008807f077e0f445da83a5038212841ce947128d10f4603f81c11ebd0efe03f81c11ebe01fc0ea850300220fe4a2f8505081e10941fd837d085a11cc1df88eb07a220b21dfc07f07f2103c2168473084a0fec1ed8673002214142068571077d120e93c83be885b0fe403f840f084a0e74250882a884b1c9423e8480881f07540e785030e6e103c1d2882a881f122426183fa87f31cb403f81cf07f21224008862906fe121c24e85f90bfa00442828b8d11ee154c2b883c280ff01fc250882b093a01fa1d7c8a70d1904be2fe83af080101fe008807f085a1cb409783d98c524c82097c72d1afe17e4008812f074a0fcc1ec8571072a006c9c943d98bee00442838425133615cc2b5840f07b220cc5db442d80fe141c2828401074a11e45da44258a0e141423c8908882715c41c7440f9c5e3a3422a843b1a424d3c73e40d586fa15ac207407f81aa49f420083a507a210041d783a524fa0f6c1be80110a06141420688e70aa601fc31281d1090910361be86290976154c29088f687a3004428285710ad618641e8840d1c56183423c8bbc881b00442b8856b07a2141466c8b8d0c1a148474484bb087639e21e8ce2f1d1a10ec2268e7d09763a5a06ac0110a0a104c06a857107a212ec1f98521077e2e3206ac011082618a43968d7f0bf217f406a855287a300442b8857307a20f6470b840d1c550f661ec8e8f1cc6352c306947287b349ec400881b104a1dbc5bb8d5e87a300442b585730ae215547348e2f1d1a3a846b28455089a2ddca6483d11a423a5c400880b01a233a40ca927b0f5e4d7c1ec8e4b1dfd104e39684830739035628280d5037e175447b40d58e5a4afc473407f8a6a1cdc93e866f07b6154a008c07f11860042055c5450a920ebc416401180fe142400880ab0eb22fa2055c0d508f201fa008c07f015603540088cb30a1614242128de70c7e10b429085d509de0704608841324f910b66598de70c7e01fc284875317d5104e2098856884b19ec03f80ab01aa32cc284871f0a4213bc35e407f81aa01fc6598495084a214c41585090a0a216c216885301aa142428288ec885b214c05580d500221424282837f085a214c41585090a0a216a216cc27085a2414416449581aa214c4158495113d23b61ce8c26913f142428283c710b70e9461344959966004406a807f10b5104e93c80490826125425d889f08ae112c738489f9a2a10f468848538a161414008807f01aa214c6028cb310b73a2422b939f1a39056e0ad802890af215c229844f087a389425d8e1c90af388422384591ce212ec743485381aa0f244154425884a3a22416c99b07f610041ed81cf28f6154a241c72707e6)))) (q (q (ReplayFast.packedGroup 6 0x24ca5b4c6690b21232e01e80e71135161682d88cb16d22e62212c585084910f6229843d23e930ee227844d087247ea61cc4db09ca13846244c2b83be07740ed89708993133c26486b50a0130a685e91b304ae44f22a7c54f1e410dee332837a984f1bd42f14c258eae1a6a611c74f24a9305e74a8e588fc31f843d34c158e4e1c0228dc73f0a35304e19d853691d307c43aa833d06dd0de61bc88e898231c7c9d04c0f8cc60bcc3484c0b82523a121cec39d22e1302638d8526980b015c68f4c038a1236723b4c76900e1300623d867886f7105c69d437986f20dec1e14beb867e512a5f4c32f26f1267e4cf8453087646b25f3c1e7263a066a5f2d4ab252d1fae3f58c2a97c702646b44bcd839a1cda5e5c26321992ef61318fbc9777039c9014bb980622ede2b18e9e976b0fb498547d3854e0bb417587250fa52ece2f78b409763156c5a0943d29b92ebe3369282975b111c3ea4ba18b0a3aaa5ccd0770892488a5cbc69b16eb1c9437f4b6989164d120dcc32d037112de27181df0e7e123425b94150a35106e0de836e8243048420d846a96c748942249078965f487c8fe844724612cae2fb83fa8e0f0334383419f83ce045c0cf484d8d5212dc39d863f109a365a58dd3e52782067257fc1e71af52bde2728a1a95e307947574ae18ad6177a562c6970ec52aee37786e30e6d201640284109573411c8cc844923512ad632a869c825f13840974aaf8b5a16bc39b4a9b8662249a49fc93f15362aba07dc0fb25312a2e3ac8e7294bb021c04485be94ab1cb438f869e87bf031c1ef4a4b9e723d0486e855721b528d6878868721e9288e64d923293571d54a8b499fa32610f48ce499980720e1a4c6c00b04752626164869c92134e4432448df91be0b2a483c03d070d241606180bf07cd23de01c88ed8ab615fc63948eba1821a1486248e78ad6237a471c2ff1a9e08f21efc3df24f9236e7c6816f20351f562b487d4919317dc7304095872202541c74485825619ac2518484892b187c24a48bf83e249fa458c57f29c9229e2c792a90459227e2dc84bf07d1216e04785bd0499215e316843490a712ec21a484f94424df454a483b8956050241bc44508d520ce0f99250905b19b49e345d384b6174c930931890571d6c1df48258492031c6cf428f8b620a3c2ef482388b23132288c511280d206ea0182b4860b052c18241098c3a039c08443ff88fe0eea0fac1f5010a0ffc38f87350bfa33ec98747d3838e0c72230c51b08c220dc43047b58d76363a3c7d1f104ba45323b8c249010e38223b7c6530d391c5e82484492335176e2b185da8c473b4c82040e981d2188a389c55d04191c36800868720091b363438fe68d7b16c41f446b99f1e094c7d546998c7e46ea337c2651ef90ca63378a9506522972337c333064a2caa32fc63528e20b32312c5610ab6159491d461b8ab647fa04ec037041e523c04e45db806e098c41145d5840a4f8a2d0c2a905d50dde0a8819a8543129c0a0429f9f42453c86e82551fb90a760e881c302850946a7c8c7704a236e47148c871bb215fc02a82d704421ed43e9829d053e0a84072861f1a060b24719429d86ee526c6cc8c771c5215fc1288db91bb20b5c643805504421ed43e9829d05fe37bc16280091c650dde63b8e290afe09446dc8dd905ae321c02a82210f6e0ddc0fd835b1996319467b85a1053a1dc41ba88db1c2a08d46d18d98853b31dc71482511b72376414e80e51a060b2471986870ab212522d0cccb19ee319463b8e290afe09446dc8dd905ae321c02a82210f6e07ec1ac872306b61cc4471877101ca340c1648e330d361a1c570437798ee0d6c1ae83571bb216841288db905ae2aec52583251bde0b0ca4a425198ee0d641ad8d7504a20afc15e8e1b19ee38cc681837701ce112c01a8c8703f601543c745a19bb231dc0e8835903860d6c1ae8ab905ae542c6dc45558ac65344962454994aa29a41798a928a4716942e94513942a2f842718bda892b15fc16b859b10ea49743e88221001a0a8a243d40929210f361e684671ab5109e02593e8884b07ec96f43cd884a0f342868513269510962128605020a0f34213859910fa1ebc32e8ca2884b157408241a781ae069a1e6c48719460f3402a8006879b0f347138569194622ac4058783007e01c21e6c4870ae2109474c826104c637fc6708045092a390c16383cc8a1721f43d14495890e109474c82611bfe158c24a82c71a351256651805727c11096243952d1cee0ddc0fc943519c200dc12a825f1b5237fcaa585b31332397c3028105000e004c03d855d084e166421288750aaa1d92243c4951b52095c12a8e99090e3382283d15b16ed121e6d4850f296a397c2d583751d3a121c2b381f9194600c429144959d3a552c72f84950a0e142c670826300f63a642d9803b084a121c2b381f9255a552c72f83750fa21d942a488b71b06155602a8ca28a930bf418582a51b8d142e74e8507084a1254aa58e5f06ea121c2b380830a92371c2aa850b1191155601d856725591526041803b2a96397c1ba84870ace07e4185824f0b42148e30d850b884e0412283c4951a36004c6708503810601040c980b0892b3a742b38dff04be09846708e99010651843c9826f1b0604142138de90d0e49cca00442581ce039421244878c3e1874212cdc72a4e39da1ecc73f1a81) (ReplayFast.packedGroup 6 0x35fe2ae8563200124ae497892b05e625026b8cd711261335e66b82d09ae335c453b4d7b8e5613326b8c40714fd23ce2b388f29a9b16cc6a644b9806e12e2009c26300252b966b88ae51fca09548a84ae584ae098c7d145d38b4a174a4a6c94d080e2b926bcc2611aef097c7fb4d719f06438c12e90929acb42647c5825d21f1358612b90b89abf05740ac80289ab721dc2c3447f88fe50b26acc08d07d1355610b85e29aa707049ef4d5186b604a40ec42738bda09ca6a5d2b10c69054e09581e702a604ea6a3c111023231e2471c2a70672238a6a2c3bd18b114963a984ef0a4907b627281ec8db318fc27286d89a8307cc0958ea89a770ce498a4d3598f20a1a643c27910b5018e031805f03b11dae82a8f3323a6108c3c1876b10161e9c64390d31a6a05ac8e44d3596823cca691c55924b52c2e8f68b0b1a4621ec43e87810fce463c79982f9045e447c02a82d70a6a45b415e90549a47463c5858d3523e215642cd857f1a4534d658582c9057e41548b68d350fca1e04799802f2a02348a69ac2f905ae348e117911e96171a2c8c7481988be20649578b0a969b2d34691907508b24162691c4410886418a5a6cb4d20f933fe50c80ba999f022c0ec4cbf8cda1a6a656c1eb02aa0cec0cd4c9b94ea333c5c74c8b8cd6127c34f4a8d8ac60832003c00715190dee003837a8427001c1094c3d800e30f2557c007155d215e00388569577001c55d4771800e1dc240dc00710352fbe0038fea82a7001c0a94bd3800e388a316c0070c592426003945e9043001c72747b9800e490a39bc00729451a8600386a08e53001ca0146b3800e1ee22d4c007195903d600380f48ad3001ca02450f800e1aca286c0072691119e0038c9a87ab001c94f40eb800e03aa1e6c0070e6d076600381d883db1cec6bc40ab82961aac05541d383ba0c9c0f6937a839b079c98f41c5a53a19620cfc53107a905a65e98995080e2fda082c16d04be0272009d2c5006e35c2003c007002604146e28c8a820b001c0cf83cd104205a2003c19f079a143428784f709f2001ca999354800f001c0098031020a504c3d68781038a1d9c5f741c580261f54287850d033e0f3427b86c5038a117ca0987ad0f0215a401886ad0ece1ca2082c50f0a1a067c1e684f70d8a001c0e68013006238dc691856725aa1eac44586430d0e04120e2c61d1211001e003801383a6071409d846701fa004c2d48cbe919b035c46645a9833e16a41e64c7f8f4e21dca6e4bef97de38dc2b486ac975b00c4a0041cd83a607140e680fd027507362338d3518fe33fc0e68ddb175a37b4003c105000e1db63b68e4a839b067c1e6882103992eb69de8bad1bc934863da8552998f012c9c44a2f84c6399a3b6c76d006254022f7c08301610dc62f783708a47095c291491f924e247c26a8920923728b4517840b12352d862038b6098d7157490141cd8026331a05ec0bd0be231aa0cfc4d1039a34ec0cf8d209a7f0a54a574d3b8a1a143c69c8bed17f213645ed4d399a72137c2698bf2943334bc51084d5143134e65f084d517b134be26b84e317e534862878d21082b34bc27084149a5f28642698a149a53152c29e85de9a4f0054a834d238c3a187c70f95271b7934862868a1b0a1a361c5ed4c6789264daa332c6651a75238e20d8deb05de1c6c63345058e7e141499188b9116622a4437860b0d19084e30b82128d97401412a915e881b0b14206464f8caa193c2a946498c3e157c36585a50c92225c93887d111c524262b4803f088e242268ec2b505764ac268dc2750e224faa68cc1170281345612e91009a23304c14b4d0d8a46498ca524a8d80ca2a320bec4dd02f934260b086c127a210cc18e4d0582a20672681c71b283133eea5a83e90b721c0a67bc1e726b6066a679d18b230e11048c04ced819600a2674c1e31d5d339605280a7192905fe70783a0810302040bf459fa5c2204a2cec72d0e3e1a6a2c3c59f0a56167229ac02f00e10dee2c393f8835f06bc1bd437986f214d20adc37902b50dde1bc837699c30de4977415186f20542326c3790c99337e1bc91b482a70de40a94cdd86f2368266cc379244133561bc906c99a30de466f4ccd86f23ac2665c379237d32f61bc9302996f0de46e1499b86f2266a659c379279532b61bc92c6994f0de49964ca386f24e1a650c37926dd32761bc923c99370de498240b386f202ca64cc37924b132561bc925680530de4014455386f2154a647d3ed0db1226663b889903b12f360e58bcc8daf077c36b443d889e10f2453c067114d0ffe2c583fe9913129c41948238aca208a30dc5690c35321e2ae88f29907049c95a45a1825a16822fcc341267d0f7e2fc83de98f30de413785d526fd1b5e39f86d68e6716243994c71819639ba0a7c14f289d14a60f9849d0a5131ae81392eb04ed207640e930a98cf06fc1b748f983e24cf2478c4931a51067e1a5819e912b4a3c44a952e91c3078495948cf8e963ad22eac8e10516233c47085d5051a23e22eac8e10baa102447845d5819a18042ea41af835e231a632c75125a1141e03e85ab0a0d318e39e85c70da51b6e2fd82868db31b6c38486d898bb08d42f693690c25106e392871d0672106c18e4c5b80660b5c5d08c790f6d316623892a498930c7418c85bb0ee930f634a86970e6d220e2988882913700f444d4b998816)) (q (ReplayFast.packedGroup 6 0x133a07bc0f703b141f6157831aa0ef18ac18e4e29a6ca38a49bb8b4ca0eb145428984df09c22882836ca8314ce0bcc5294ca397a628ea288c5d90ea2328c059851096a31d4410c8c7704062d42339c67307991b5e19786d69abb3574536505b8082045c0584feb85a20d0415a40a7811a0f92052c0a5014e00a2532c4bd09ed27564ea8335156d0c9e1938a649ce31adc73847038e4e1c0a6aecd5d1565272e542833513952aa63a38362953b2a745548ab1091e2a9a554cfeb091a2aa254ecaa3153a2a8282cc119022200a2820c213155e15ac36e85e2a06b14e493c4e8f82a23a3a672c13b19ca449a326c64d0cd2308a803c5f30bea193c2ce4ff5a7a210cc664450d98ee14327f5c493153b124454e43d58a86152c33c83d49b0706146c14fa586f638da7d1c4bf09ed35be6b78a88962315646ce43ad96220cac4fc415b87560eb40ad4d7b839635ea7d0cf8b04b242627cec25f04a63e9a7c4d189217a097c7de49e9864a0cc44f44f67854e0c627afd48107753ad675a8de4862f0c5c07b82b49e8b451c7e78255219d3d062b586589e734bf479c8fa504a63e2279cc25904be425a2cac56b1da512d62ad84b50b293a9620a8ea49dff0d345f6c2a727ad105620a8bed17b6136c50d4edda6265034718c01d07751e161a68e310f093b4e48486589d6b020490c43d989c60f62758c09102a205741a64e999d3209847584e638aae398a758ce9904ae4522731c57f1cc533f667e8ef29c83064c7204ead8e461cd430c4a3d89a628f209eceab0b5204f41dd4eab80ca04ac1dd47b18afe1ec4a8a4cfd99fa3bfa754d137216a095c8c74ea78e3a401a752cbdb26c62d52750c54307753a7e1a68785854e0c8204fc785013d3a7612b82631f513a4e2ae8e929d373a6c76e825b1dc53a6e12b82611df93a669e6909a9d2f36840aa8b0c9d2700c464f4e418572390235cd14b0d72096412f909c9af33e246bc8fcc9d1f357c1a64e8d9f3a096c7da4e898a72151432c4e5f9cbe3372084c02f021133f61298f32962f3cfc7ad84471e912016402930c80fb33f48aa406d8b5601f41f794bb00d928068a08253231d04fe64a802901d604fa4f9c5bb0495279658b89f313ca0cb45004e879dfa097475c442586e61092514c5bb079910461f7951b145210426bbd1e31aee43ca73eceb71dc2098c7904e7b84be3f0273cc26104c63ed273bcf8d04ba426a739ce7304ca09648a04e73a31e097489b4e6f802e0f9a736d3271cda09749c64e6d9efa095c7ce4bbda3662ef485e4b0f825619e24f9c325066627ca194c329161e0cb45af4b1786620cdc1958b1696a308ac7364b0d9cde2d441968b0c9ce31d4437f4e6f86660c945904e6d8bae17640598e329cd31b942d785e29cc7539c0004cb78402085465b4df99bf20d32658c08b1961398622f9538849f022c1274e5f8082050272ec7430d25396e3a2873b18a1396607291768d7f0c8435d86be9477046465b40818082020226ac2a70699034e06984e309aa28ea07dc0fb2551394e3928e529c07380c3b84e57a7161a6c336822c99c302946704e478b76391a729c5bf0ce133263608cc882b30adc190815d02b232f2727cbd301613936a5c92a92549391e188824a9c8718b499d4e4186420d3271ccff50d0e3fe265fc75b197d38de00383b89c6b14343dc46f38dce1bca719c671079938c6392830d05dd04f6250813c9c5f19b46114e2b88b62d32714cb4d08be4d92713c5af0d76154a339c5110ce6154a4aac95505e625c20bec73b02f926b62038b5292a325444b647d78fae01c24a8c9ad05e62542712c0431909388e72285be8d7f1afc2a942b385660c84360842e9c430d741bd92f294472b3c5114e1f8892117c7f940f581ea4cea70ecf671eea111c7b646f38de60f3270dcfbd0d0a3efa70cd4652a9130de61b8e1908b611748ce4e19a32e117c8dd4c37a51640ec22c9044946330cc61b84e3146119d652484df148119c633a86710aa5056e1bc815b0999385e23b93829c2b16e41e64e118cf20f32707c5b30aa538261e683210e5219e2701c30f03b11bc637286f1079937fe0e081cf1a8e04ea64bc5fb194e325c1274df1804e36ba23fc06508fd378e6f18df123de1a248f04df18d0e1a2c8f24def83ce066a6f6c68723951ac62f186b10aa521b643688789bd31d5c3278de799be1a6a6f2c137027207626f1d191231a1a148c444958d0e156424a4abb955e2aec2f14d21863e1afc6904dc39b861c946114c49810631241244ddda1ae4a1c6aa4ddb907612ac4c44dbda972460a54dca9b1b7936666cc8fd09bb3086463b872905ca2abc2a9476b8ed647b26ebc4c909f12c2e58591e29b8f086463b81d919321ee26e1c6530e9e1bfa121c2431a43422410b8d209b4328446d089f494230ccc1988a10965b063c0c381d888f711ec2c682e9146712ac33c489b91360ccc1988a3295370ccc54d489b96e60cdc4fc453588aa2cb444d880b001a1e0c29a4dbd92260cdc4bb4dbb932a262c31f8996984f15ac6134db988be1f526adcd5b1005119e66f84669b631ba44844da9922a0cdc4c34da388c61eea6d0c33716a131ce2ad8c729b3f156c90e89989b3b01542bf94e89b373f241f78fc69b331a1c7ea4d9797a602b26c7c50d0459361e07780289b07037c06e81d89aff35fc7c785571f19) (q (ReplayFast.packedGroup 6 0x2dbc1498aed066b2a544e68a8f0a9229a42718335026a2a749b14aed85262dbc051829504622bb49958da115eb2b8c92b82b726d92bb614682310526028c57685f71a063a9c7518af505863a1c6a991f495eb140414a86051f2e4a7483a912f15ea3cbc88d91e701ae398a7cbc50124ae0ca468484151ff63e5c7ec8bb31d852bb65b7829315d944be13292051ea644bc5d99236a53b264404c8a1aa51f1a24579c68b20052bb614a8ea7278e253e84d816905e62bcc5768407129d30ce6199256a21b44345be833713f54436199833114853a1e161935b1bf130ce57a8e8704ba45248a18bb322052dbe5b7942b01462dbc6194af7a0ea2bdc5fc4c33852a1814350910d20ea26425b7c0a30a0250a492a490f925e250c19a890e95f72dbc57d82f318654a2e3a2868ca51329b455882f314ad4a0e0f9927ea4ef00f40198ece816702cc37f4ae395c62d0c1798b9080d3325403452738ce24f1a931c2d305a20cfc40d5261869a0ae4664508d822e33da667cc95268d02ee27080ba810f021c6674dff9bfe0a1a2b4c56921192a3629692ab1519496e6b68e02a4b304dc7e5cbd327a90dc67e5837082131a1c2ac81089ebf010c7af52579f8a3e547e88bb31d71058e1dc81631c6d38c623b8f9082c700740b143df87be38c28b0cda122c1495614a86050d4225e2928c4330c453206844864c8cd719a4335425184a231dc6408e00a47b49f48f880cb077139d6712923d19092dae4bb840716d533f68038e74945318148d243b19d3633f2099c13301960ec23c3d49b14521e1a924c71f29013d7e056801d1ebd32065d98c808d4349248c180d71e2623dc77b45f98d4217e435d858b0cf13b762eb861504963b742c586a0a3073adc7db803323063e4a924cf1f01ae3efa8c1c57f23051ca63948909059d460e7df8c731f6d458e6d886dd06f643a2886d197236e3c748c1910ca08b465c8dd90451032458a0acc15906994726146885a98f73f148a1825d23912a1e5478a87080e24ca5b0c2cf01ee32f2194c32918f52bd68f691c91e662ecc88f430996c2101c18482f315e946f63928590a21f46f48cd910f1cf223b28d2d18d1e2246048849183806623b2754c6190786001c4644883870e220c6394e7b9b8a43b4224901c8e2f1c5c8d54a01940239ec75443719f8a3f447ca83711d713fae7f582d28b334cdc2cc5137a26e4614884806d2305267e4cf91a4936b18b421749a5934a26d44d8848f1381490e16694d505a548f602082d2a47700541dc4ba592fa2e942038b94936b124c24689b48b9b17341075231a32a399c85e5225a7820502031c01f00c51f8617d87e125a9488e50a8099131548863a986fb0a41487e96c8fbea43b065405751fb809233728a2c1f10ebe0dba84fc6f90a0142561b68e470799388684a8f8704ba43b2122c245050d1b6e9c18e210db5324630685868f6f547464887b680cb0bb403282ea8f671ecca8e50978c02427a335c66b077101f684b807d04c2095c8a25097a12e43ca84fc0cd050d42369fd85529f230f341bd867880c700740b180629d1b19c41764d159f22345484f4e7b84b609848464e79806600f47664e739ce63a347e04a019402430a325c64b23f639ec8614cd399a62d6a141c36d06d6391c63e8dd305060f341748e028cdf03dc15a415b82b64d3a325d1fb1cf219ba322c64b0a5e191270dce1b1f85486613e8e12a12f425c12d90cc937313744dc51ff9e3a1b2479051fd8eb614da8fdcfb5216a098c8c751f590b649f28f8c99b07f539567c7816d203930e672a8c4e947b30e426f8a3ca383097c800514da59247b271dc54b229935e65c680bb168535de8e083b8979735dc5e58d78984318649688e3a983b329c1434b5392d210245a94b6192da2d845b749a39842268c4e184091839268e202840b13452f2e1328bca8d73423c35c4a6b81ee32724e7c89b154a29ac19a89cea3831b0c1bd51bf871a499287ac1c721e946d69329382a35b06440c481d8a3530de42654e53831a06140ec4e2b8e5a394a610c9c718a2101c61040f781e603da714d1410bc12d367148b4d08ba38aa8ccc7310e461a6a8c8c56b155e1b742ee405b8c3e016a581ce1507c5214e581854b10a5461e1f48e158b6a38525e7d177179d45e625d8430a2ef4bb44c9840717a145b61ad866d155d17462e8885aa2c3272c5334e3386b638ca5fac4f303451746a3285d089ab0b4c26a82d0979f26445e7840917e92e665488b99151d45769508b8c96d311049114467804e2da4233515ba382282a8a8cbdb1316102c5ee514fa386399c866514d8a7a1772473c2d311ce0b2a513ca271246101c51f514b933610028a0c56b0dd22abc2ef50f5837e066a069c51501a50426225810891971124465507d83824d321bbd08906ed396e2c592769be30a546f84819807a2062291c5630a45303e3a38c0e9a3b18ac68e46bb8d7641f2633c7431cb518ce0ef928887ff1d1463343178c660c5a032c06507fd43c625d853b07d2008c29e8434a1d317642eb909da112154a286c2190a191426284944697cb076c5f24be386622f8a426c4db1099155613185548fdb0cbc3f64cd1a112334284dc969135a2d625afcb5d16be18fc5aa509993aa29c26d3cbdb1792101c4c54c9985de369c64c4defa11232cc6f74e2b888a38ac8fd5093a686) (ReplayFast.packedGroup 6 0x4b4c6f78500952b4a9494c94b892d707240e0819a880b1014205896a951f10245b240d38816034a39fcc670e7e1d2462a4a39818e33b2516c05f080128a69228b8e8d7b100406386bc944b1c7c60a4a1981ee206a502c16d2035246620289189313198c6984959a9ae1af247bced106e25454812443d887a23da4a7c61b0ace1574905490f9756281c26e8ba289eb035c7bf444d8c5a4d0a21dc43b1876113422c84f4889b30ec5b49200887b10f4226844f239510f68f28459238510ee597843d240e10ec91348f7a3be47ac22991c489b3290c26c8a3891cf289c4908409144919ce392872d0e6219ca2fcc5b11ab113d622191f288ff352c6ba418b8316365a1b8cdc926ea41c4223905e8147239c0518757052a422480384f519020dc4149834d1d0a17e40e784a90956154434d847f080252ba1b8c0a311ce13d464085f9095212ac25182952112401c3ab882d06e2044449991990d36206c3338669059a15bc2f185b1247a52ba1b8c0a31056239c27a8c810b8217e425484ab0946122c14a9089200e1d5c41694950e5223dc34d82d3059e19a42b78433103637a409295090b624d1c91e832906e123de05194950eae13d42fc869520810dc614a860506e223dc6b88ba501ae26044ac891491cf243c05188e709ea32042a88829129e25461618230929f0cfc9ad82310ade36146fc490f89ea028c640890f04620af46aa85b31bb924ce1648230921f13d4051875721124d6c487869b10520b4c334831f0ade16cc6f4490f814617e41ac87570d2a13d4557856b014613d464085e291cf0ce441548c9945a02644d445f98bf208c2267c379099d1a8625583c88bf326240a044f5a11233f40514309a4a20b3a0c3c7511a061bfa051c1870ea2028c14a834b1d0a302c08b935119ee074409283090dea1b8c1678e75281e185440d43098146045c0a0818706964d44742812b09ea12b40e881e7038e1d4475441878146045c0c386a1292a028c0f3935b1aa620d49a381250612061c0ce94c519ce049c93f935117d60ad46a982950786383446483971ebe352416843098146045c0c385f906121a86051934703ce4d6c0ce81271aa608c465b8085052a50e454a430981464d441a281e728520a549a3935b033a049ca4a8d53106a49fc1e188c904620b147af8545074e03d45a6895106122bea2fcc5f90146061c9a88345052a028c0f3935b292a354c41a814109161814a1c8b8912f22e4c5a18b911af223f4364910e8bf350a414a80a3268e079c0c3935b033a049ca4a8d53106a4d440b28d0307862324191949526b6354c41a90890aa208c40218f5f056e30dc64a8545208a2f6c0428d131a71061e0518117030e525405181e726b6354c41a85f9298a49fc6738679268e049435088fb056a364ca60875d05a22abc6aa46a1a98a028c0f3927f26b6339c9a38125052a0664a6088e71cea0b3c69082b48bf3028c9a38127292a079c9ad8d53106a0f0c464812524fe061ca6294c11cb6185c931856f15750cd62fc8e1c830f028c08b8ea7278e0cd4149890f0146061c75681e726b6354c41a93471d4e4f1c19a828d04620a4c0f3829509ee049c681908911f6085465b8933199a0f744a745f99c3e3f5c7ef4335830e0a4c26880a3052a1814350908d0646065c0a0848b24aa25a4a148ca91321061e1188293014642240ca818700864d1c64a8085066a4d1c0938125292a079c6a9883524fe0a5468183970bf2243ea148ae28bf352bc70684f70a8a359a19ad089014606549a38231008632540418199052628a468185c3065109468a3825d23d1028e0518293066a094484485f90bb2175c9398ae28bf32814051829315c60cd2051c251121e17640518e69151e42242eb927328520a4c3a8861507860f2424584a10dee0c8c11882c326b652547c8862d25262d3475240a381464224128890f0bb2175c9398293066a0f0c1e484a10c2a2bd41468edd0bf1028e8448251121e17642eb927305260cd405194290792122c14a86050a92495c47b8a19253a488c06b84e1122d2a3e128890f0792128437d861507860a3476e85f9211217642eb927305260cd45478af58a9227a64f4905d13ed2a3e487825101460cd41499429211217642eb927309a21bec1e4848b14330a54302854924ae23dc94e80d726c625a2487c90f140b3a9c9e3490f84a21d44149890f066924ce125885b0492152c0118d66921f4b44a148295129d13363a88cd10c310f56505840714090cd605182950c0a0f54995942906690f568c18fbe866b028c14983c909160a5430286a112d22644499891726fa262a128c293151e185c05182952112339c487825128524f9c99584ff046215bc2f183790b663a1c958818315e909464878293151e028c14a82310ade178c2d785b30b623a1c5b5848b04a24db415e935b1aa64fec2808397066a0ca492b84cd21364a7450c936284a32a3c48782310ade178c2d88b6b0b5e0a4c2d98e87298a185c30a8ae3078612841ea8f91065209425b5c295079241f454a490f951e0a4c05182310ade178c2d785b31d0e243a576d10d1ab925669be89590dae2daa47bcf311df223dc792490f852a181435091a51536243a54ac397295d2a3e5b78a8f285207cc54a8293046241b49b682bd24fd2a560518b6f151e50a414a932b0526368457a8230951f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc06e8df100864e8c93e8a3a86b702fc040943503de0a2c1188203043231dc1ad83c3187632d40338129194515360f7927f027604ac6db435b8462086463b828b017e037474e84a31d6a07bc93f889881030a4405f835b0086020425084ab03de153416482c3026e393c82d872306b21cac04286ff0a0235ec20a89e91bf915360b583c3145607bc100804319b202140b5949526b604ec06e828b042e375444d88f70a9a289c26448f78a0205ac06884151b85226e28082950ec64d6c0f780d125621aec18c8c15082a19645e988f711364d2a6eac08503de0344013933329023aac2a280f50992105427c8dc393d22f4e8f491c51e5e15846624a2b83de08bc100804319b205aca4a935b0276037414a80d1058a0adc70794811d56151407a839d24590d6e05f808114560d6c1e180dd03de32d4020813717a603ac1188d938406019c014435b86ba0d6c61d4cb583de49fc1458c3a93a72acc27289d2945702fc06e828b0462086463b8eb514552d1689f90bf04ae46e2515c04503de40d46df45b7a56216dc27d44679ea643e4909806b246d020605f81ef0102119c1ad812924fe448c3368a2b17a6010469c44678102128c14580bf01ba36dc23382c91b25119e05f80dd05220a2c04084a308ce370c6db80fd2112024c14a823104324a9463b8de5028e45845a284011b0232d44cd4db783de0a5409d81271b6e021465b88989b6f2e8c8ae44678102128c05f80dd08ce0b1c6c9d1991d692d165a2915b03ba05d497387f5204e301c9d78c5088cf0a2c14881ef02764d6ca4a8125024e2264100822f058a085c7078cbd10520214a408df90b7e0ed4233489984624a940f78295027639441cf915c81030a4405f80dd03de364c25681371d3a08bc16482c3057a020441a88991c3a38046ea8db71c153a760f78d931cff02fc06e8231043231dc75a4e778ae2069251dc29522b903869f280bf83de038406080bf224e436465b8231040628ea73ac56f11c923de09d9495169a049447b4e6ba2de48349049125092a466a731cef91e6a3c4424a8f029cb709947714e3b811a0f9a6dfc21918ee49fc9ad87b8955f536c694927f26b6525433c87b9155e4adc11844c5898a0fa247bc0f51b7e390a311c54b07cd0e7681286231da20dc400087790f06497443e88f71a460b5c1ce4db7892a36da0d7ca5b14f2294c53d81af14f938c63128e312416157c9044e318aae15649064deda50e37b270fd335000138760c1934122c1381e64d8e071c9d384e3068e629c1f1c9c0138df8898313040534e098e4a1c6c8c84ddf8d16377a665c54519952926952823093ab27541998331149137be2ae85590aae44026f6c6bb0aa536be1328f8c93f339ac73b8e9d1cd513664fc84d899df33bc00044ed82de13b226ccdaf191a13624a9c66312a52dce12b8fac96db162c1dd4b6784ae450a547c6ff237a02ca4fcd4db1a52364433c86f0880b10145b3840b151d25b631f88fc82fb2dc45b9896d16da05f44fc418b815e01040c54de9813229226eec5af1c622aba6ecc1170a01024698b907d01213726286822c8da31cec3684dc782d65444165454d9d12362c26743eb8a9a0faa46fc8df05a51a7e3ac84a50d3d3706044914a9b0f414c807902d1d9e3d942ae81a68217039c222810a9a5f1e04a904489a9c2122434b8695155d2c561028b148a9b34bc2a64b6b8e0e2daa07cc43301f1192612d86489357032ca13473f8a2a1cfa122c7412885031606282448b6f0cf44d542858b6e0a1269cc2071b0d34861028e0e99f70074758413d827a0eda64bc3591c110de61bc909282ff0dcc0bf4b15992e384a51ec2031b8d090e1218d209423081c6ec49cb88aa2c52435c08519f514261a98508856728444e540f981f20aca26cce3b27761d8c70843eb87d628f426c45e98bd217ac4354a99846252e41e3464591161912513c433059d27ae1d48b68927f138c5504935927e24d449e84091531246669c8fa11e890c9619289ea91cf289c473840b144e24644734db59ede3ffc2258fec9aab089c1434d13844634d25f9d24b233925664ac8b6f828254441e449598942129c2f0862129b634a46898119022254444ac856f256e364447285b116de2fca4acc4a70942344ca8881110bc218844ac8d551b69256669485e11aaa08c44ac8c3a9a270b4c6a9856f1a264ada4f4c9e920dd36d661d8afb046136866f691c69ae716cc6da93f292b309e4166924327024ac44ac4d71aa1202bc92682b49abb46fc84b4d599cfe25a25f9c3c317e60a5a5b7d08916dd344e6c885b11a2535561188d4b84460a5a6a4cfb70faa3df2142c2851ad934e67ce8f449a471a1c69146738e3a19ca689d27d179d33f60f18d7299db41d49b14ccb845a08c2640c6711995319e8dd91af0d0a46da61dc3c3186f52e4118454d8a9a2fe260ac6bb055a2dba44ac71511292fce9799383050d2d4e5a98b5a97570e9c2fe83fa8b87170c6e04ba3a4fa0ff42fe83b8821b1294086927c96df28e44cd927c96d70fec1fe805f1bf5253e26d8bf28c37253c30d90df0ab2436a5b4ca39080118be2c5862e880b10144b94b658c3e52741064a318ea64ed2202c40512e101a603480288ceb28c433a84e109ca314a597ca03170e136c5c5410d8382043257dd1b507852bd62d982050b1e52e47138e329577) (ReplayFast.packedGroup 6 0x3402782a3054a0b5417e822d27e6441412a8f9a8477392c5d687ad0f02000472587a5101a1eb43c0855d00621e9c43b889301ae08c44ea8fe71b8a229c7ef83bd254901ae9f985b3004e0a5c035823080272a3c859917d0026441c3b68f0e80f315b42ef4013a2fa004c13c913504de2a3c859855d1e1e4594144828b04460c447d9807904aa372c3d287a724e221dc11d85310b3619ec539431180263c3c1458311206e2a3c59982cc862351f45ba430f82722d1a183c55d18fe197211ec55d29e1027602b889a80d70c44187836b06da496c0948e348027004c54782cd22ca2e0c7d98079216645f42ae8165068a0cfc5ca809d1e1e0344035829680273c3c8be8a8f2166392c3d6878122ca0b34035801301a20002009c013052d01ae8be8a8f2166392c3d388770f5a20245c18fb30aba1814a5e917b01ae01ac8b98999114e4a941de917080270c8c8be8a8f2166392c3d492bb0f4a49c45c18fb300f200dc10c8dd106720d1c1498b95139a0a0c89a85e122fe16942918bb7047a004c457860702961aac18387c70b052e5654790b304c609548bf93f322692e0e8be8b49206e2b840b28f0f16eb2a3c859803b0aba392c9018d2f0f592d260138af2968f009c92c4b3383262b8601380ae80f301ec03c9175190e44d2466c05511991f5e02a87d72a39228e01382968efb035c451877d29612a3e8be8f0f151e45fc5708fb3045e441c26cc02d0aae035c26c4ae1845e441c5708a8f01a245fc8be8e131e1d2b865798ae1206d2bce08b80ae95c32a3c8bf8f0f005e08bc8be9107156b15fc02a8071266a1e8a557c22f153305ac0514a8f951e3ecc54c8f0f045e441c5d9917c953350d48b84a8f9e1e035c8be80010f06202c6638b4122e129ce06b892a90af461c011885694b31d4430c4a3b8e3a2dd2518d13b1ac246822e6c5630b9928b68448019003e54246824a2b871e0e4429c923a944f089414b4a25852e281e13f823093ff080414b822f1839275e23a81d88dfb20a437e47358e5a1cd451291410e0523ae475868b0d1243fa08dc11b0099275670d8af31ff11a7e252869f156a337a4e9c5d70bb232024c6c5b115c108f62d2823c921f465c73390be920b3d847b982571eb91fae3f58c068e071c7c38148cf828207cc8fd47d588b61f5244dc0311955226611780a290db261404c8a0e8e6352e4516822c8e572e3c4bc840917091c8e54089310e03102c53f46f3974e2e54204897c8b7716ec126468398920554a43463196960cc450545a9968e0cc4503459f93aa2e0c19b89fe8b230edc24d83ba8a9b152c96d44d98c1a3672061cbff0b8e2fea060c0c101863a84482447588ea03d2262ca5914e510f61b98c04827b15fc1104027804e045c844813c863336fc118429d8a7236fa0f7c71f0e4e1bfa09ec02703de3392013c13d004e0a7209fc70f0d1d04f601381ef0286449c26c93e5004e13640f78143224e41f40a0828b0522320c2d48093008204a49719317052a1534844813f010a2e8c54f831904621ee4a6d813d108e457209ec29501a2326c8b0813d21a50c66164822f057a1a7421e8e1d063213442628de316922c7c50788cf1785153601384d903de050c145814102524b8c98b8c83052a0b0c16382310f7237ec665858d29b64d0c5c38b3308761bcc64d44d983de009c0a1828b02520f240b58a98898b473479691672312470c62d911888cf1d4c37f443d8d3a38746f1843d17510e761bd83b886f301547884309811a13145e641f580f60f5a05fc5a5131902064e984e109be275a013c0bf01ba009ca4d8eb5010105662ab860d10da312a09ecf3323da01ac8e9412b80ce08c2040c08102564362040c081095612a405f80dd05161532040c0bf004e020c1028cd90086020425380dd051651841bc4081817e009c041820519b2011434180bf0102009a070c6dd0dd23e42040c0dd03de0202059ce77059902066f0828b2936020c3ba942f0a8604f2036caef17be0bcc5aa4027804e02fc04080dd052202cca1080412746129c24e8a310dc6056437d8eb518ea31dc0c18df51b2a01b46fb40b38522009c09b80bf0082020425381ef052a0384059916103ea0b0c70341f59cfe009a059c4a7211202fc020849d01ba1d4c0ac8eb50e621cd463b8399043208c42c882c9058602ca0acd3a31bc22e8c1da40e18102129c0704027810212a424e81ef052a0a2c01394210ea62aba013c1ef24fe0a2c14880810952129c24e80bf01ba04ec9ad93e5024a049c1bc822f197a02140fa8a9f170e009c16282bf1c3a2b8c89b4027842e07bc09d8127094e4224a4a935b093a03440ac82cf061210cc1b88b4d1da2409428e80010f0621f469191dd22c2009c5474159856e0e745f780f51a1e18c40ac437983de04ec093812527ca525493f82311492332c6df8e5101ea14e42a1839f06f2196451887530dbe363a1bcc29501a20b447f582b51936167c27f8b4d121e119a1adcd2b05a50206040942106b602fc040820101ba15bc6f88043274649f4a1a88990786226c16482910956128426c8295144e072c391872b0e0213e469494db06f1289e05f808106b603742b78df100864e8c93e943511320f0c75a889a91ef462c8b4911b23d612548f3489b83de0a5409d94db1d5513662b781ef052a0b0c93f949509b1226605f808106b6)) (q (ReplayFast.packedGroup 6 0x50fa2fed4f9113217f24ccc55b1331316e36f86eb0a19312623894b698831a1ca894c27984e0984129902e984f407412d900896cf2d9c6d24c1fa0ca05bc7f24c1d94720ff260ac25b04ca3eb2602c6c917f92fce248938487130e244018877100e222c3238533265d2fae95d8877254d2c460ee8d2c8ba73d948298b1120450fe6998885b07f2386217fc2ff0ba52f4e1f785a302fd206676c8f0d1eb6206479f4b6797a609845b34bd3a122096c86343579ba60d5a384ceb31cb63bca13bc5ed04ed04fe384813e90a3015c4284853a1e249e400b801910a52a1e9a58295150d2f360448a3907cd0016002820e93d7321c4fc493f804e32ba446c6f7127d14be844888c839707240e5430f8a5e0c3a0c5c52f0315008601089ea8b7716ec9e946b58ea61ad25b0c027190917ee2d9938e818b17ec06241e583ca009c67e4a6b96c20b4a1aec35d14d52f0e00b8cfa9107155c4414b65933648f22b4d0890ad10d5e1ab909483d307a467049eb802a27aa5a7c56716c92bde2978fca92ff1d448b146b58d6a3a4236ac6890da91aa6354897e8e330d4c39d86630e310936043824c95870fa46e083e2954b36d4552804f088a3fca552c44308ba3db2540d0191502407c22290ee9503110c22e9016927f525c6d8862b04fa35ca458cd332629126e3a9849b1c2121760138958829f053c1488293171e25e498a885c829f0a44a0d8a7512f20c8c19e8b1905120a4c5618b8f0816053c5c694a7171521762058b8c83731cf40dc47b18b5a180a040c9cd010224fc552474583ce3412289c56d1a7914463068bb88a17142c3a287471695142e5df874d169d13ce57b85128973307c405404f809e418c25c8edb045e42045d990288973013c279406b89623432027cedb0a22420c027806b00f241aa035d0810f62407c035865d0f5a1e2428584b91ee901ae3d8901f17a61444841850b1eea013c692825504be40c482b827900d5214603d802d01ae067c65d47b18a22331c8414511a102155c2858f75005a013c06b860d193e05046ce906720520ef42888bcc8f1722c499a95008a17142c5f990808eef52045e7450b82d642042858141203e08c42ae80450eee0ef48338e9329ba034443a80ad101a0214a8c83ef20d51dde3209083252a109c29d901f10a2095c818450b809e2a042859067077a0502285c02721022fac183901f045e40a4825804f0aae53742858cc310ea1ddc137880d2a2a0a5ca8c82d707da217498a8934809f013c44c84f3a03e3714831404f9db62f0c7ba84f32062013c8418605051a216c83585a30aaa407c11790812052412c2ab878b04ca415c42e82d70f612f0e2799031052a2ea60228c8489e7013c84185a51db61814279822f203e095c5dc44f3a05213cc5e9901e89e73b6c02a84f31eea013c84186050aea420482585570b4e21d443c925d2576545416b885d20ae096c620939d20d513ce02790830efa3b6a027c04f1eea13cc14690811db6185c30a822f203e15745d490670b1e52e472587ad10123b6c1688a110ada22ac8314ba9a1023b6c0278f750c0a537443a880d2a320fb41f78bc2809f013c80f90810c0a2ea4814857f1b3e331c8314ba9979a013e8408edb0c0a2f4c06b8e9320ce163c02745118c1a098c540404fa1021444049820904aa097c818905704f242046a6804f1db514462ae8d251b961eb43c488091332418c288906b097312e406b8eda8a2315b410185b100f2178c30a851117512ffe2ae860d250a15523c5c07b0a161e2c967450ba05215fc2854bf38c1a2faea1a908297a740a410494f6979b08bc80f4bc3a9b241aa588c0d716212ede06b8e9291b7236c87b4ba98ea242249c18067134e17dc719828d1b1d2e9e9548a110269067e93d880d00ae0fbc0cf83a09373138c4dc4b839766445a176d38305d904c609882ea94cb1d5c72b46c18d822fcc8dd46c18d82469c22391968d83492c22191928d670654382452f8a5e17f601394768a5f31dc10c8ead09e750d405144bb8a6614bca72419b833634621acd2c300f6524a1a1d08919b9066e2548027095642240cd810f02aa0d646f28115147252ba0cdc4a914ca079c5c185fd033613dc36080270956128c25d88130ba2503a0cdc155068613cc926819b28a60a122feca65094612a4255815506b2079c2fe84f70e9e1adc7d245fd9706128c0aa81e706b212ac71b85fd004e12a425d90890d82204c2408c3d07ba1acc64a833f11f6010c1694a6583ce2faa25dc15506b210cc9b884bb145a10c499d86c119924efc2a28e370ba112ee219835914ca13dc25d832124ca0a1471b80070a8635b45d1428587f60a141fe4b9584f208c25c1c4a9004e12aca574b7581ae33ba5a3c231084e028a547d1f9241a112c8304937804e24da0e5c1c70396380a1bcc379221129ce6d0918093ab275413182611f29275688f825f1f3101e62d88078915f1834860488d9abe4cca340c0110b8e1d0c2f6832d0d5622343408c5c837317b42e381b8911b1aac3a18b9b111a22cc30986870da5229ea8286708edb1bd461394c519ce16b435894c08d7b0b4c013921c8d6315ac3038c3c8c8b1af4a5646078b5e1ac2291c36522710fc60118017048234d2188d29b0c8a201a151c16d139908ee2b383f0809f392c3d287ad0f0200c43e8801329ee08ec2bc853300e2) (q (ReplayFast.packedGroup 6 0x7bc8448a59179e2e6451c927d133a1ae20e6ccf7069611d20a2c1d7085d001e0a2847502d601fc0f3800727820e441c7841327862c6c00b853b0a7a1cbc0e4815507d2093c21a927d06e1001e0f38007009213c20c0cd032085001e003814583ce009c0878a2c800f11d492f92790ada44ac3978a5918461c1429e853902d601fc0f38027211210d42158623077a07340c08007077628e493e8231071a05145cc89ed13d61a2c736462380fe009c8448b69179d13c69ad819c88eb01fc27b841783ce356c08b819c87c712ac34e437195022a1a0abc44120e501fe6128475022e346424e802700fe13c40ab870b15fe22d438d8d3709960214a84829726765194311407f9a3212740f38c25022e0dc403f8d5310690dc697a85e080ff346424e84a708ea309408b84a909164bd4013908906e20f8c744928300fe105c1628e250ae60afc6f98c9b1bda13443b58b0d035d105e68c92f5022e12742538475184a35dc0b28a4b19362e1c73d8be687c74bd468c84a9093a129c08b8475184a35dc1f1857706e22e1c46f819916990f8e97a8d19093a129c08b8475184a35dc7188c9b170e08bc5478b1716620e6a1b8c3e3082e4bd468c849d094e045c23a8c251aee05940138c9b19ee01fc15b8297103209bc1178b87204a39ac3db8370882f045c1628cf687c74bd468c84a9093a129c08b8475184a35dc01384171ae633c403f83e31af7519414b4d73984a346425392f51936045c0138b8712f22c5c06b8334882f045c91f92f51a3212742538475184a2e1c5c48b8b082e35ca6bbc42727ca0e441c78095278648fc00b80190a760fa42188d7399363fc49148f492436484406b8d1187de13f2612c11703ce49fc1468d19094e1d746888d03184a0e440b580151adb37241184c258eba18642fa8c249a23079c97a8ce71a32129c9e1811719bf0a34612cdbf01451b0e0e78e8488eb346425381e7093a356c6128539071e11d428e92f509e2001c66f92a50d86357401380a31a21356e0f3811726b11b0e6ad83b30f7205543614d27804e349a23ac1e70a4e1c6c08b8d19094e127409d8d5326b6049c6608a97153e150c2a28ba308ea132c96d423d9eaa43ec11e92149ac305ac1e44d5b800e0ed26aac4a906c934fe0f392e29a6b376c11848838c1a220a699c20904cd0c961af8a5f06620c9227ed51900ae13f2697c9d51eed307e60f92129a57158c9db820e9a4b0a0414b4d0f920a0974131900899df33bc7594d05954a0a5a677c16f1ddd2a962ff8d5495032a04552825504c633ba67ec9cd03ba076c4974cfb9c9600c46d54cefa05e456422291528b2b1bdc2ca4a05922e284c2048a1c89373e3450290d08387070c24d466f838619ba043c1c3010d1db60e1876c8d63070c358428383860a0a42bc1c310ad0e760e1839c88eb070c23a40e183860382672c1c31bb916560e185948913070c244444d8386113250cc1c3143126d60e189b492ff070c4bf41638386058a596c1c3165933860e18d9694d7070c535472983861ca266fc1c31aed33660e18f909993070c72140638386018a65dc1c3230d03de0e180f6996b070c8d641e9838607a2655c1c31c1103d60e180f49947070c7294c9f83863852581c1c31605320e0e18e288de3070c3784c8183863b4a61ec1c31b0530960e18e3697df070c6f24b15838638d24ebc1c31b61001e0e1800686f7070c1bd42138386084a484c1c318791dc60e187709037070c40d483583862fba316c1c30c5920860e189088f73070c410478783861ee2287c1c310690f360e1850e81d7070c075431983860f320ecc1c303b108160e189d68337020c01380af03ce081472f831903361a5c34a8655162a1e1a18cc0270106349c10280af1966079c7448e25172a0c625f3d06121ba2eec8fc42ab8252448c15581f1105620b615c813a855719b48918c8105560afc61242ab905a08ac5f39123190220b464182d30eae422415586551942284430c4c838cda320489182c11849320641689e5804e352a193c9e5064d2f9e89182bb0cda20b40138c251a95131608b8be6864f273419384c497ff34fc8ae41d3889e074a4b4c1db03ba1e4e01389688ba7194432b855286ef079c1bb4285a8ca216c14244b9a0a61e4c80785d320aa12e47b2888d97fe4ffc96244b9911a414425c904d18ef009c2a0c0450a8122362e990550c1a1e4c767900f0972413401385a31772155412b8f65175240b23c9c4b902d6413225cc4b91d9d174e76785d31eca50d482684b9a0a612e41178bb32045174e2e9900f20a608bc8118055207200b406b806f0ef21e0c92e887d2a2a348c16b804f057e40ca2e9c2090126361c3c9804f18ee15b4446905110a2413c47285fb005a024c30286170c2a0e5c2e9938304f2163c63fcba7297122368e480788f27035c8298c770ada1574104802d0126361c3c9904f193e2144302807920a11e4e0e190530f26408c6ce86051c12392444686e906f634823c9c5b321121e4c2c788b70116154c713907698ef371482644b99d9e403c25c8b76982b102498546d3804e4caa12ccc1522be0964802424d8386093209fc13f0da528d69118a8891d723ac51a90bc98eb1a1c6ad40fb81f6364a62ec1c30dea12222fec687009d07460d2853d28e9070e62e85fd03a2070ca88813a98bb009ca3c48998ab6) (ReplayFast.packedGroup 6 0xfac2d545ef8c1a1a1c3c685c10c72166433d908901ee0254245859f25f217149688b2b039207040e780890ebe18745af84f7033a33fc2f7863f17b51e368a8863f17f91a4e91b90f91ffa3d4c5db92128c3b0254844859f25f2171459583dd0382416409d45ef97c2213c5fc419d996606722cfc67b1b76369c31f8bd5080e2fe22cccea70cf602548948bff170e2cac31f88530b3d13ae302923f15ca305c4fc80570afa37bc2cc42b59ffe3b0c7f08ffb1ffa3fb47f480570afa155c30e83ef11de2f4a07bc16b15c2011407b925f252103de0b58ae1008a064c0c684eb039e490492f853d067e0b4407b82b505a20b8c11845cf97fa102c5fc44eb987a0634670437f9716280c26e8b92812b0ef49f283bd0b9e0dfc213809527863fc4876922909d63d222e7c3bd08e228aa01dc03b04c23a022d5d0f71ff63d448ab8563034d167e0c08b9286ff0ef4213837f27ca0e3c1c880950a7200541dc84710b3e3e1c77590eb01ae18345c7829512f1167e2cf85ab111a3afa2d5c60d111a3fcc72587a710ee161c3438fba8b3f3fbc7a383ad84c6154a192c325075914862cf90988a230d942d58511297e14843a985e08b5717843a986f50a4114464ac88472841121e92e87d118de5152183c09904ce1e343e1428b890e173a068c7cf0a2502960688f63051640eca1a828b014a40ea068cecd208e035c145903b01a241242b68307201a08c42ae85ab1d2640f40d3851120560a3430a861715ea4fca2d5c6050a230c1c806855d051640ec06890490ada069c472902a860f0a2c81d80d1198e4122068c0d7005a18344468557201a3674068428b9d9a411c2ad828b060e3d8c06b85ee860f411c2ad851120923b34455880124f64974145856f060e010c2d5828f0bde40ac60a903e8bdf08bca9890208b573b34a30872104de54748104511860e1834823430785163b34823803311da034611790208183128451940a5a09205ac76690470c1a40344468f63008a034481e82312112019c060903f0b46037c5dc902b04c232145ca85ef20720294a5c40d1860e3a4c12b80d1190a40aa145cdc520190546a6f83ef103a204206fc5ab04ae144206ed3c1097100fe01c8033007e3aca060c045010a019c2c78203166a02b406e815101be03041458a3c8aa7035c2b18dcb0ef61eb4005926c848f0c9c0ae87b50aa6091c9fd468f826a08ac5d342eda5520eec2c582ec8b0b15bc73a89fe82631b7c3758318825b08a409840a5987a04b405244e9829608d468d4383912e286c274868f13ee0e0c38a8585142e198444b8a1b03ca12446988747259a1fdc45486930ab21f6c41e8605052a245c20388a1111e277a450c2df27b215fc2d3805d24ea0e8244bc68f13ee1c542c28a17140632244ef8897091e285244bc585142e0e0c38a8747004e245c0f083690fee280c253883d1c5a4f621c1c3830d1e27da1c1c71505e6277c4478a1b0706280a447c027122e223c2058a1c911f009c48b812911b2101c50985f7139a223c4e98a58911f1c542c28a170922225a42bc4c310ad20be697908704ca421238ac71509d20a4c447882f142627dc38a8a1f11b23a0c4e6864d112f28841998cec911f20bc5098a1f09162ebc3ab9325140617146ed83d4905f0a5448b84070e2b287c9d38a1a8d1f1c543478a1a8e2b0a4c274c4e914391a3ea128a0287070bcc64489de827f1cf41c188a9027e1a3c45d8715241d0e0e39e888f11720e0a2c2ca0309420f1c01389170b0a286c1d284071425161624e83650b0a507c5014585804e2812274c0270816245a214c71b06da0c72002c5670c3a13a42588897114220bc3d78005085103d607a858490e71cdc6b64871953208c2437cec71d66098475c4835a17a46cc5de8bb890330b4419f881a89af135c48f47b7a7ce12b226bc9b9137a135c4e147718466170412b8d648e8b11dc66c442b8032497a1eac231051a3722173c3d51229081e1a586570c56081c1738ca114b10b9e6f986eb0ed64b743a286df06321abc14b842b0c560afc3b582e7172a35c2173c207114e0b9417380c5165a09ec06683e51c5510ae160842b1d091d16315871f0e8a175429b829683d3009ca3140dd81ba07a23b5c6f50dee37ca3a2d08919411c660138bce8e17005400e8342873f0e7c6bd45d584de175465346fd839225ac37c819c8023004438c46b3802221c2311c011173506ee00881ba8a27004446244f1802221ca23dc01110dd11d637686e1063110ae87a86f9152d103e328865713350fd61a582d2871334e464c437183ce13c20e6c74f0df906160c986b2809b144c2d88ce7298a0dc41e183c90146019c30b8185009a20540e68213097e4e8427b41cd814611dc70b867907ea07340ec8cb50a3e14020c2c28d14c9013684486150a260f0c05180670c2e0a4c0c285130b620f241e185e30ade339c1b884ab094238341fa804d17de493c2fc8cb124c101369ad804d0e8a0d3466b82d109aa0c3464b4185852a144c2d883c301461854a6285e30c2e0f242b78371015e52d4a6c818d1b1a06141fa81d908f60e4c168812914310dc62b5840e86af009c49e42e9877a4fc2127c2611ac507461de81d083af15941c441cd85d2028a0cfc24b06ae1dc42a1854b02522c3a08ac07b033d001e003847502d601fc01381cd021e04549cd9511032e)))) (q (q (ReplayFast.packedGroup 6 0x143411845b38b52544416945a980c616362c6859582d608c22c6c56d1cd2084c30b8615051a1634117856d1cd2544493c8015045a21cc172859505a1018e2b6939f028217842b6838f004e15b46c8806319061bc44ac406380f215b40139089012a34a48f894db02d608c40318d4b018115ee437870904c6097c799456780de1154052452394021a2403e450386ce4eb42cc44dd86ce4eb461c44d989ca13745ec44c59ffa09548ac43bb89ca1fb20e8c72505720bba050c02b007e497c0508031005a00fc91f81d12a223e3a0e8c0a1006200b47c6867b0c1a074405083bb006200b47c6803f07da2034a8c84c51f05028601f923f01424f04a888cf5006e0fb433d8ec50c1a0744406926b1d7a13161de869c83a321d42c340a183a24e9c01f923f1d663bbc1dd95111d063bcc77a83ed1de21834050887f101a49ec935951b1dce3ba41de88531dda4e645ee40a1aa223bcc778860d1dea02847718197098a209c29644c581360e0a1ddc03f278248fa0e8d23f007e0eec01b95110cf63bd40e88ef31de218347418bdc8967422460e41d187da113c2218eed1dd607447788ee70ab249ba1ddc03f07da48fc33d8eb31d92159c1dd844f08863b0475f81d11d8a49bc75e43bb9d6600fc91f95111d8a3a0c67a860d17b900fe01f8c2d1dca00b47c04029947200a41dd927c895b1f143f484e8893f0504104854f1e4209842818f10877702340ec43b7876e127c1dd40fb826a03ec2f2449594522caca5744838e8e1d0c537441da3d2479c86791cf18d23f3a170c5d10d7108ee7e885591f6a18e46cc841d1efe0b3414c8eb9047600c45d694670d5a1eb43d587a70fc215ec02987810fc621dc00082f9297a078417087d9275910762418eb909723ed47e88559005e1072241cfb5057a3ebc75c82ed24cd00263e8925d05ae0024006813c883b1e2c93343f3a29a0f4c8e090fc87a709846d740b383e20dbc84480b307e61c7c8a29315004e0f4c66e43f3802e397a059c4c501650f4ea4089828167107403783f303e20dbc38d9145262a23e40138289028241f498b81432572049c05982c9057a08bc8f2916723c2125488c40b399960f4c18f866f015e3ce4059914e87a74d7c1188787191a0f4a20ec1f125c64c54415913887e7451498a88f9004e0fcc8a29315080b009c39143f387e636a42058a0b066e2f021f9cbc5066e28321e9cbcb0e450c963458d0685db1a2416b82f90fbe1f943e8878125025402148c26318ad08ae1928a5e84531a1c0eb420398b63a22031c2910512018c2c487b080c70a24117820300c615b461d83f280c70fcc144820329721abc3aa88f9067a1bec37286f106d614346e4801500c608a42ef8d2907a619e4239848284531bc437286fb1916199c20e42038eaa08a411582030a762e9c50883bb07e60bb46e383c285db08ac11483bb07e60dac93f95110785080e3d882030dca23e2101c2030eaa0c6471982e50ada0bb41e183f39162260a0b8c1a302e20e0a147c2e51b91094e4738935066210120d3c6f504a61a7414781a7004e4cac0578e1b1721094e268848b04a64bd435781a71af10ac67be8cfb1f71094e12981a7834e1bec37a885c84a7094c0d382b10617009c51442b18df64c545708fb514ea0e0c1988b4284a7069c37d86f504a60a3e01392f5034e1bec37a89591451094e01389592655069e0d385d70bb21bec84486e3042619cc33886f50c9a2abc16982cd2a2218bc1e142498e8a0f0a0d3c5d70bb2422437182130ce619340d3852300dd069e2eb85d90df6422437182130ce6185437a864d052a1bbc9e181a704a602bc995824884a74bd425642499f863ed47db8fbb088e12b497a93150b5229e20d3c62d136a391425984ac81db079461589fa80df01bc78d40dfa74e260a037d1b101da46cc30681a700de442c11790bd111a3ef412991a30b46037c5dc913d04c2020c13c918904920c2c726919f1412537a129cc8718ee30a491841a781da46cc037910b034e468c1e48c77045e3ef444690bc834f03b48d985a3004e01bc88583c90c1a08bc85e883501be0114642913c81db01bc88582531f7a035c0d383c701da44f495e822f217903b62c780ed1a4216cc0338279116e52e415882ed2626177a0d3c2531f7a035c016806f221608bc85e855d034e44f46438b95004e468c4988d111f12467c6a68e4c834f069c7de425380de442c1178721217a44f4147864107e64624129923087e701bc88580ed045e42f42ae828f0c8246540188721227a080c5a088011016200c406927b0f0621dc449919f254a52141f6930b234616c41f985e30ce61bc2147d435079101be14785ef2366136430e806f286a46544768b410812200492e927b2a3a4c2c137946122791876019861c80df015403784d90bde46cc3c1880b16821876a1a919489b353dc02a861c851f086411891a300aa03b426c828f0c3b3ef401680d700de1e0c405899902d64652147c043051d13668d1857f23661e8c26c887b1f7a202463b8b41232917be2bf87a310f620245a0919501da2ad4017939f0149167e0cb8500814f219c05383e526a629740ec45998e8e1d0462a41cf9a1e241480e8255205d067633d8dbb033a454431f85ce833b03dc2f7859f0b8218e4844816b012a166497c85c5165607240e081cf0112187427b838d033a) (ReplayFast.packedGroup 6 0x8f41c183f50dea1bdc856817321450fd636280130d0e166a11ec1170ed60fd20a2c033004e17843628063214a42841d980af0026045c343823d201500ce30290a100c642940198edf002631d45a040338ad6422430290a10702156c30a861710423b7c0518033168231cc40088030af215f493d88770c0e34840a290a7297a084c84590a921562ed470b445388a6126206fc02701bd06ee0a581ba89e3198c27844838e96120c538459b8b3614cc32145cd8aae4a142e6415b8ada534a078c0f102b64cea30ec117061d167613f822c889b1674a45844c8c13155c66145ef8126035c60b45e58c961a2c1f943a3877a0e8a2d9c55d175a14cc32341958332065416545ab984e12e22d4c1c903823024265459980ae1da22cbc8b50df24c52291cca3165a1c12234c3411ce10c161198304803f007c0b14455895a1fca1bbc11706ed0ece2f0876b015d0e8e23883b286fb15fc44c42df894e144212cc94d15cd05f63a78b96821b009c12c9151274e05f4086802704b245445c38c89094e01b4037417d804e09648a88bdd151222d498a84d1068e0ce41448be1164606e4566410d8916009c4c5825917ba10245e49151170e23d40be8a8b0ede29549fe810d0d3e0f6c27f417d804e09648a88b870916144497f8bdd1512508c5f0807f028252641c18a3509a205f212ccb8728520a4c5aa8007004e2e1c6d382df04b20df45eb42df800e11a212cc007170e09643508bde84b30d7c0138a89170e19ec12c806d025250a4742887117b6369c91593630bee13cc5a88a5884b3009c4c581e1000e34b43fb87db10e2086416f8aef181602bc51a8aaf1a91041e30486c70a25038e07182591fa9040e3af92d081c709643c7403d8f5e504c01e879502060034083845508be355c3c180e3074601c47a743a380e23bb415f8f0881c71ebca09803d0f2a040c071800d020e11246ab87830b2e148c01e80711de23bac2ad94b71892118c1d18ee68a471e0c3ca8107007a355c081800d0b2e038c22482bf0b3252dc624846300e23c2c2918f048b3301c478345978892117c01e80130b2e01c47a54597807a10cc231847100e23d647a185238ab60e8e2be83a3101a20044834135826a4f1c286c71d0cda1eda275c11726bd05f62e380fd139e05ec3ce92e70f3e1f043fa88bd04d609b461788ff046608245b8817d24c2148a26cc6670c6d133e0a5812e899314ec2a585b123e1131e66b82d2898b34541318b72876b3d9c19343b387660ed42a28d6a897b128421944a5a5d22fa2243c49d10950cd61b582968403121c0fb813b024a4c54013807f015e22d497f84a7084e12a424e820105120ce41628215033e33348bc932b066a2e1a243c2c3262911ae12b81cf08b60a7a220cc0719264ee221ac027037a071c57b935a815b009c05643df80fe2d6216ec02721350a6e2a183de823f0a6c08f82dc883b18ac33742579aca131412b82631f4d10565678a2300dd08ee7ea823b1f990f4e13282a28013002443a859686e3039416b848686531b347f1431187a64b22186c1c10df9049e093813a86131564620428384f20a0a175cc9f06110ad63a58598840f1dac10341cb837a072a010c01f0041013e16182c5009d070e25281c2804b00945e140e193ae038214ec54b19c908f622f8310833b0a9c1754187830e0d320bbc6170c2a18b421a81771991061e18682d08303060483c905f088241c20c0d1f708b62d8a0bbc4bd08e6084a0b4c8af2185051641080d48187030c549410f870613644a78be0811311742218175036211aa003c16b01ee001c0c3829d099d001e286848b053a0a4c1468187052a0e4403183810942340c0038147037a071c0e4935b25f203f49cd939f0a7614f41268e3b2686356c1c181811856058426389e909a205dc54381691b4e1e6c4fc8e6d0d0e20e2003c0630a1a340c43884a1053a0a340c39089052a02240f3800724fe05143a88b14800f01249cf8bef021e14ec29e8a39179a359c0038da6828b079c43884a11aa64d1c1b88dbf25f2049427b85390a86151493c8e6f1acd02260318ea710e20a4c1469089072202242b8939b24be00540a28cd514b1051646f8e891dfe08b2044c50d09420a74149818700c605142e88181011213cc2808ff506520d3420e40898ba21d449688c2101122fbc2758a8683030a740c382950c0a0e4403184f9082a060434985ab056a2a4c0ce823c856b1dc45728e951aca2edc7d341458a1a21c4250848b053a0a4c1468187052a018c59581450992375c20a8383150e426c6d382b526fa4a720a2cd031d4e10cc0a293d727b61d4458a813905a114360c383c724490a761468871285207cc9e0829d071d133e14a93c1295e354c97c43e3811e0e5a0c3c28d10e252e41178293012a0a541c880631d4e0f8c0a0925302524f5c9cd818b17da0ae49cf89e9030e14ec6f18dd909e6092c48c8a9287c702541b243d58a86327c267439187aa12ac1c843d587aa4e6c0a043d587c60e461ea84130a1a109c9e0838f072214f400c8b87171a122c16983230b521d3c3ad8b93272e2d0a2d4c2d3170e2e34414859d091619ec39b835b10321c545a1937d14e9143625483d588261a72031c50d00c6185c2b690890c9a178c8b685af24f205ac00a83d48a1b05ac03185a90c2e18542d98821273615b446f90e90dba)) (q (ReplayFast.packedGroup 6 0xb4869855729d5039e013892681534ecc2dd89f3289101e6227810c80e3009c03b807123da01e4054407181523cc4038802701ce01140d28c851d3106960548f3101ce01140138c8500e243442b18f310062083c3d492bb0f5a1e043d280e70152452493d8f3118ee475498592c308120002073c07121a23f441888552815301c4054407780e201dc054c2a9238d01de02691ed1e620a3403b85a30b4a475442d914880ef009c02691ed00e243443028bb91d322ea41f94071955e009c110837f23da3cc42ba80711fa208bc88e805500ee0af405481a5077a1df41f783f9229102a603b82c923de0af48b58f31045e44748c682ed23c101de798822f223a01c47e880d7231a12e49d28779101a0dc48b582bf23de0bbc8ed8141044210dc2198da323a101c6110802700e22bcc150842680e30884013854100e20a5c9328bce80e308840138af30096422403885370e3e1ddc667407184423cc4013822f223a01540fd854123aa2bcc25c802f1b9a02a403b807106be0dd4798918d005e1de43bf87650fc6039c07282f523b645ac16a847e844308bc1c591ed1e6201348e3802704423f445798385076647ba110d11d00aa463406b88cd296214ac2b2877923de497411082d7057e45aa1c5d1c7045e3cc42b0841f22390e1625c85651e623984006839a86ff013403c42ef8896039c0b59539238d0aa66e290d08537009c275427188b6315a12ac04d14b1092e25783d6829f01340a74213809a466c5578546840b092c1e6834c83db01345578e6c83a301349688bfe83930134968418b84f231f20bbc04d0bc1058e02685dc829b1aac0f64135833a058a096ccbd056e04b2057c0af1685044e53380af826a0c2c5718129004e04d428580af051a3a9c9e393d704320a64742814d0716062c0898981163a282c53f8ac702ee4a5a089c38b204e1fcc3f481c912b6251448a8113126107261c580af080e07244e68a7714b61fac2fb8a591509072681387f5113a1fcc3e287fb10ca07244ec83ff159907260578583016a1c442f3827114b208d459089e709c61b54319418b87162efc58f898515062b24507902702ef02d422a414d95c602bc7538bec826b2e44571814d004e25e403f838302ee01fc0f98129004e13441bf93e727ea526409a871d0e3e1cac24e92a505de100421985a882ef01fc8b081e10e8e01fc01383670ff61e7c995817b01fa4a0a0a6c14d02c3009c4bc414da5ea1d4c0b08e3f27ce13442778b8b070605345f18a7482c32b8c0578a591d4e02bc09493d703e620b4668414f86961332065d0890dea013406581b5078e2ffc26485de81971dac1c186dd0dea1ba431c804d09163644a6d8c831212196c0658b91029e1edc4b48b43174e2b8c698404d815e0134065c063078502be0658617015e11e205ec98112f602f44a2411b83b607844fa40f98d52261a057c0cb05261d74026829521124f9c03f93a70da61db4057811b165618540b084ef298a458407c834d04aa3ed46cc8b9c82c3032c3ae93e700fe13fc37181a70bae176484493a7052618547198ae28237058408d94ac82c3032c3ae93e70b62205402685d1052a01fc05780630da612749d382930c0a13bc25f94c519ce458410986791d3e062c7e340f98eba4ecc0b083931026147c239820502ee17ec07c418ba562060c7e88eb917623f1208dc04d0bee191459540cba11201345ff85f70802032c06390591aa500262bf800881f7358c1058713006e3f6a026c11b031603ec0268ce7077a028c0338e0c8317013407d94850315013607d804d0317028c21b8230809b08bc07d804d254a11dc08d828d0c2e0a4c1c28213262652e42b6856b03160724605818683930b4c0c5c58f19820fb414a81d103160a6c1cb81c9022e0ed49958f7f1f8a3f242838f9e8537163c95284770bee14fc1758bee809b185c07d83bd014617dc14983a70b8a046c844828d045e52e414d87250c0e15ac02693d702520aa426a8119027200a2026c04d0d860e5a026c11b053642241d386070ad603ec1de80a3051a52e4117804d059a0b8c742429b81f60ef4051828d297217dc989822f0526046c2e2831910e60b9414d856b074a42241cb81c9018e0c8416682d119660d321d2c11b298a01341fa429b81f60ef4051828d2972046c2f185b1072e07041d2829b0b8a422482c927e823703ec04a811b0bee028c5a88498823703ec04a80a301f6176470b89a7042503ee5b780fb254a028c51580fb968e0a3430b861508fa0a4c1178385290a52e454a856d0ad619dc10980fb018e215c1cb40fb85a619dc14a908901f626846a1811b13d24cac11d447d8a2215e4213828d0a2211f41184579851a1444051847da54a11f454a45118b1a0f2223ec47d290a17dc37882931a7e3bfc24cc28d29710fd67a082cc87df3f448ea8f3110a247421c2c58f0c2a185c1468c7e847b08f478a4255864e0d346cd407980f2178412a856d179e36440b5927d03824bec51242558ada1d4c9e185111b2234a42ef94db2a2205ac2d781c302b6284411841739d6e3bec12a8ee082b70b440ad93950bc1056e9e18173272a12ac0ad423d87de3c5a0b9c28d0c2e1854844856d070a49e44bf801519ce056c118822d0c0e1cda0a2c2cd1cee0b2a019d0af00c642942ad8033214217840a28f7b1332201c401888b10ee) (q (ReplayFast.packedGroup 6 0x9c48d45bb804e45da2d7c02711cd16a68448e8e8b37009c6e64591804e38920a9d08902a516360138a9a8b0742243274579804e30aa06ad08901a915b6013950880eb009c03a4565a11233522b1d0891929033e01380ce8a8f009c4694541804e234229fc02711ad14ce01388d48a57009c4a1451f804e24ba288c0271281142e01389608a0f009c4b144f5804e257a275c027125913560138964899b009c49444c9804e252a263c027128d13160138948896b009c4e04499804e25f2244c02712cd11f6013898688e7009c4984469804e251222ac0271301114601389b0889f009c4d7444b804e257221cc027134910de01389b28867009c4df4427804e25ca20fc0271321101e01389948803009c49d43f5804e26a21f7c02712710f9e013895687af009c4e443cd804e244a1d5c02712450e9e0138910874b009c4924393804e24821c5c02712290dfe01389c486fb009c4e34369804e264a1b2c02712dd0c3e013897085cf009c4ba42b3804e2472158c02713850a5e01389b6852b009c4bb4259804e265a126c027137507f6013898e8377323ca97413d99ea4b52070d383290a0eac2c8401b86a206ea00ac01b24be005c00a80f7012a104c2b883911b1633c432c862701c2009c2538abb20d20d141f380071af5038620984a70a01006e92f801b002e15c404a841327360e446c58cf11d12001c01384a71aa64d6c8d483e907fa2f3a06ec04d0911024e5ca885a80bb171c074400980123c9403880e1049a024c771822f1df2398c47682c924ed002606e8f1100e203841268f0301263b8c2ab805d1e6a1a1c11780091df1017602e80e100e23c44796868b0b0e21f43f3824d1e06024c771822f1df20b5c17c40e9817a2e3a02ec07101263b8c0258f11049a3c0c1748f27189621d492e81fd05ae017409e40e180e218347998063049a3c0c038860d1e663c440498ee3045e3be416b857f04b212e42b780e50c0a3c942ad92771396226473183871e5a19ec400925d0fa22e840748f271e56362c62484710dea1cd4a2880e084b309340498ee300e208bc1648e62849b024c77182bd01263b8c1268f33057e3cd478880710d0e05ac038860d09723c9493b8b130a6612d2126c02706fe3c9493b8071049a0dfc79280931dc60df40fe424d80e2024c7718f110d0e0afc79a4093852e3ae401b809304b2018c104857b052a3ccc038855d049a44cc146885b1e510a5e0498259004e2ea214ac02700e2024c12c80631e6618341048a91175215ea049c09304b337147924093812603760318f32812701c477e85a50c1a082474d8c6c80ef2234031855d1e66035c68080631e66035c01b8093041201dc1de91d31a220b848eb40778126082403182590f0621f435c8027078e037411885e5172a01dc14b92b92971096603188551e6509362ae865d1b963ae2109c60d0f522fac3d34205809a317203bc6050b0e01da0fec22f1df107b668a84c50d9507460f083690ff61fc4026848f11fa18e435a8469165e2c644638b8a82a318fc330848f25ad053e5c98b9112f22e245c3848f12d902f6557814f017a29d4026828d03a207f41af80af03d9053e05e814f03fa29d4199804d1a060a340e8835f015e054403882311e22280485a8e4b10b6521c3d291851b5a2034a6f8dbc82a308140a78a75017a0134146833f290e066404981d103fa0d7c057874106660d8c3fa87bf052a1814136826704622d142a790c10d92431415d8e4d14620e2c0a890b70a8242ea102c0bd051a0cfca4381d103fa0d7c0578a751b8a001c10940bd840a053c0fe8a7506660134753828d0d8a07441af80af052a08c410c824d04b2192c90f8e7d1dfe52e414282e7017a02641584259852a4d7c0cd84c6849b29d41188219040a07440fe835f015e053c3a0833306c61fdc3ed804d1d4e340c14686c5052a39b45008cb9086a39041a68eff1aa60c84a5c8dfb08020a64a2e82db04b1081653a804d051a07440fe835f015e1d7430c85f50be607cc1b282311d1636fc126830f1cd907b608b81e7181608c473688fb18f9053e53a814f07260a54159804d14b2422466a872f19a232bc753828d03fa0d7c234820503a202bc0f642b3829e0e4c026828d29da07440fe835f015e0a54159898715962e7c2f894f713a10e4e97a8b92829f053c5c9828d03a207f41af80af2112013414a839314fe282c3188bbf13022b1c58880b50fe612b458e8a5919aa11a21c9c75103a207f41af80af009a0a5496687fb10ca4b44a2e82e707fe2e920a7c14f03a207f41af80af178e2f04966811703ce1fdc93f813b0fb608c4575811d04322fc21c5cdc51dc22ec485c41fd85262d0a08dc1e3023601fc5a541d18eae35540e841f983f207f413443859e420dd63068f1e86e31d3c6f381cd1052522c3168e228623171c93442f588ee2db2177cfc10c1a3efa176c7170c1a2ae2154c60d11d908867d1890883f70b54a5c40dd9f9a22348f1407983f601e406e8079082603f416941a58c1a104203cc07900e2155c0d290cd1dc613d430690b51c3e52f2078c02728b101e60d283c7008a43348448221219e0aa403c939d021a114421c84b9219618a40784079834a433403c90ce85530694866857100f301e486a4221a93e1af20d2c1a501ee3dfa0fdc06321a5069604a806301263b8c27a80712192) (ReplayFast.packedGroup 6 0xbd46858065057e04aa0e4c16701d612ac026816710ba018c0bb819f034a07240e982890193013473a856f1a5203ac31880c9019a0bd41e141c982ce0134075806302ee067c0d287250e3a34a411881c902ee059c026885d03a70d1c45141c9844609220d2c04d19061bc442e419f82ce01343968c830b5a05dc42e92b704620d1c3394167809a0c2a08fce1b251e38e208acc671bbe48e4344922e820b0e0c5498099080d040e02683b281d701345b7830a817310e403740b18c2e2a0a054c6c502ed028e42d80a8813f0e441e2409d8bfa029203bc077009a319203bd42900ee01342fb8ea71a06040c0a08d5326b64be41cb880f077a028c6438cdf037e079c280828d155e1cc4525878527ae0ed425e84b909960fac8e28ca523b101de2fb8117023202c42fb802103921d743a88dd9013e1d7c04e8119022e1c6c279939f02d614f403b89e90c8e0c7418f80ef054e327442d85e724f901de7e790cf00ee01c204fc1c90eba1d4408c81170bee376404f80b1a90202c204fc1c90eba1d443af809d0232045c38d85f700420fb4075809f017227a41608647063902e602686051f9e47148f480392876201204fc5f7004207243ae8751022e0e0c075875f013a046438e8ea307da02e404f40eb822e13ca05cc11713d204443238d09021a179c5f795290875027e02686051f9e47148f591e90c4a00e41c3880500e2200c04c918b084221dc3439482813b07243af87510e3617dc0108117069a044432181190572191c2f383e3064100a6075802880b3205432c8bee805709747bd4019813a0064015886907ae0ac422783ff068a039a00cc47d013a0ac41eb82950e8e00ac456884107ce0064331832300b2122c2508ca90d220a5c22784430cc9016604e82b107ae01641f3801900dd02761f3801907ae11f4253806f03e6129c22792e3091e0a5a03dc45703a500ae1f3801907ae0c8c3fe802b052a39943ff81dd056201fc07340598926113a015c07b05620d14073852b067213540a583e700320f5c3ee811f03e21fbc3e7832305260a241be84c9033e08d4274827300b2113c77d9373020214fc2998289099202e468f401987ae0bcc14a801907ae0d14073886900560ac403dd42508f900ae1ff844e80330ce426a834501ce052c149837d0a560c8c00c8289099100663f787cf046a38f4139400b80c603dc04a816b0032002c6bf802b1f1a3f8c76283f3013900ae9cd806301ee02540b58019001600ac92f8017247e005403d857b1d7a059c759407b8d8a01ec7c1860d189621e40ac92bb0b4614b41708f8480f71834362807b211e098417082852432366c52c8bd080f719749ff85cc805735fc91f81151f1d002e00c816b082603dc031939b00f6002c2bd80091db21ab4151400b813e01ec00c816b08260254031939b01ae00ac03b855d04be1dec67c800b020a419204fc07b003205ac04a80f700c63d5c1f990fd242e035c02b877280f700640b5841301ee018c9cd807b07e61ab41c1849b0aa63b5203dc01500c6183403d80d706d2159452c407b8c1a006400a86c502d6104c07b8063273615ec00486ad0a5a0e0c444816d0f5e38147654019802a05ac20980f727361be403d809f0032098c3568383111a0eb47a8816f1dad006604f816b00f6005437c939b01ee48fc209809500c600640d2907f0d7a48da00cc0150df2018c9cd8f531db2043400c84451e91069606b81a5183e1ac20d2ce9309fa18141f684a70e31027e0b5807b273603dc91f809500c635fc04f81159fca400476394ef0279027e031816b01ee35fc03d80150df21b1404a939b034a04547fd809f1d85069691f8f691ee205640b385a3039e17447b54115821a018c0b580f71afe01ec00a86c5088a00647f78ebf013f084c7254019a4be006404f841280f7005437c925f0032104c07b939b00f63e2c7ae810d088a3e1c04fc4a1296d01ee031807b00563bca03dc0150df203dc9cd807b01ae3b2c67786b080f7005437686f924be005c04a806300f643dc870860d08220da461090e480f7043400a86ed0dc21be492f8017012a03dc031939b00f630841b4860d11b61ac203dc07b070605bc46d9015034a404a03dd2f5277e107c26981fc80571afc20983bd00c6438c06b925f0056527c9cd80790d5e3954873807b022a027a35fc0632736407400a86f921f21af60b786b186960e0a357c3bd00c64e6c03c82e11caa2734356c015077a4e6c97a830d0bf64be4543439383c20e4a0a7d2f515c1009e013814e86e342241b840f9804e03e2354c0271a091a8684491a88767009c1d945d3a112174a19ac02706691a7e013895480d342240344495804e12521ead08907a900a6844802881db009c0764253804e094a28cc0270a311a4e013915089af009c26b4247a112091a103c027040d161601385848cef009c67e4673804e3492338c0271191103e844840e8cdb4224667465ba11232ca32cd0891799193e84490068c9b4224561464b804e1caa323d0891abd19160138a248c87422482c4641a1121ac231bc027144d18c601389fe8c5b009c3794627a112233a30bc02710d9185601389528c0f422474645fb804e2e622fac0271ab117ce0138b528be342245b445e7a11228e22f2d0890d7d178e8448b648bc3009c49545dda11247c22ecc0272651175e01389a28b8b))))) (q (q (q (ReplayFast.packedGroup 6 0x1174324825b1a1a01ac78084af0c6a3c62001c13b1e4600e478980631e42023c78b85a3006e3c7400486cf1dc200ec1308831014a0014a59887f1e32000c93d824b0cbd033e09a80a50b22033a09dc0391e26018c790808f1e2e168c01b8f1d00121b3c78f85570c1a172c44088770276050c052803b1dc2053c77d859b057e1a0c13c85a71ded053e01c8f1300c63c8401b8f1d0012023c78b8143014a00ec7708f1f0aae1b3c17f82bf1e01050e01c8f13006e2d2409dd39b02e1023e04780a5026b00dc78e80391e26018c790800727363c8c38283751809033e00480391e26018c790803701fa033a047c03701fa00e40478f12819f033c75b408f98ee05c201bc0391e26018c7908037293e15c475b8f1f0aae183408180a5006a04d4004816b04ca05b412c83591df63c5c04785bd07d20e441c18bf511bd04d608180a500723c4c01b86f9026a3c5c4298015021a3c6421f806e826b00e47898037293e3adc0318f21026a176c7704135858a00da081c0391e264e6c01bc0391e2603dc0548ee11d6e00dc01c8f1300c639f47908f230abe083c1c287a92576001c1c8810d0a5a18fc5fd40a9807205ac789403980723c8405481a702ed02a6054803902ee3c82054c0a91e463c7422c80391e42019428a86c502063adc411880710b213b4052935d004d040e01c81351e4102a60548dc51dc102a605480391e420b24052856708b6081478e40a99e3e156c0548f1d00723c842b581a71a7a3c5c0818eb7189a200493d8d851df64c2c1f68166815302a4081c03902063c8209ac14f00c902a601c8f210ad601340548ee102e6315a054cf1f0ab63adc626880710b200e479080650a2a0b2405280a909d900e609a8b49070200e41c0813a807308bc01c4135870200e411780a50b823c4c77081351cfa36e43ea8f2302863c7209acee1014a3c4c0b08eb7026a0a420b0cee11e2602940b082711e3905867708f130286336c79141439692170401c8f130ac20294483880b0f5e08bc770824f00121be40a1819b0a9d050e7338f1280733bdc78f8f1300722d2473c82a880733bdc78f8eb71e2600e4154413581fa3adc78980390ac2117c224845b0ace3c8c78c8f1d0c520e1c400880d24f6050c23184711e2a1eec09a8ef6828710bc72284af03ea3c5a09dcee11d6e28bc78941359e263adc1178a2f1dc103d606b860d000e0da2067c1a307a5029e0948027027501663428c5f1086114a013c8c303e601fc08c811101ea12a409b82550a3a009c02c85b50a8614ec2a58c9f054619e409a84c1014e2fbc1f08d47019e017c0a141358a8616d42f883db254a04d2013c0f50952230c03f82a705260724086837102c22e245c880270e8e0742153c1110232230c32584b324ca4a940a1425783da095c22c829e84ab095407a84a9054e4c5405742a781ea12a412a8371118601fc15381770c4202ba1b8c293015d0a9e9e082c70586187401f861b05720a9c571850d27ad0a9e1af834719361b4c7c7870d0fc1095607a84a90222230c03f8383021a095421894b72686152c29e82a70d6a2e4c5c884e50d3109569e0810d00fe0e0c36082c705924c540e48cf313d20cc49e88b2f121d03d6a4c807f11864bfc42580f509fd050e1188201114503d607a81f30a4a050c108c3c72781050e1e093a7039202bc01340f588f21c6c38f814301ea0ea40a0837104224d0c29e939f079103d623c81f30a4a09541dc83930a8a14e43ac81f3021a3a241c793c901e90e4e12a83b90a8a050c23c871b268612045d1837187ba190a12ac1f30e1507362689498828707cc0e68a9f028507369c18595079107260e081c928462d0a0e4cb43039250a40e041c9838214540e483df070507265a181cd16ba07245ab810d091e05dc0b281c10f26129c5348ae119a602647fb41c983922d6c29481c08393070430281c90be507369d381c08393507c5a141c196b2062e3c98b43135a01dc2fa406189560704946806081bf072414f4061895602f4329882900ca05f41a0874f0632522c334839103160b0c6a981cd2662018406f41cd82fa0e6432988290e9e0c6433383470c61037e0be83412662100c06f418b8956194c3a78065039a522c0be8a49127e0434329806507220e64717867b03160dc414f81ed13f22b942238c611c41062e0be8341031608c20e0c4050c9e09520bec653038205f21a9c6450d510cbe1c883c8829b0cbc0a6431d8c0a120a183c2730a45078625092e48237078408d40e180ce038216fc2df00c90616139818485f722c4032404d809a239217ac04d1b210b8613992dc854f01342ef4033806642c2151c04d0c310a7602694da851b0134655428b84e60d243aa92dc84e74bd40324089a8820222131c81905a5029e2d880a684bf076c183425984ba0a2a124c745063102ae19780aa848f0c8c1234213865612b20fec5cf04b10016221800483cb16b414e41dd8a760f520e9c1170cd907260e7845f03d907069d38064836b0d4c27841a590fa1f9c17d40ed8af203b20cfc7470e9a313a076c1e5072603b2069c0d309ad059e026806505be192a095c7430c2503ae37a81b501d503260268d2880cb018c0b3817703921bdc0cf804d034a01940e0933d11460324322406582ce05dc0e4804d0ad6177c075819f29b619044c681a50e3a0f0c93e829d08ee) (ReplayFast.packedGroup 6 0x7bc73680df034a0e3c1cb8293044e028435c82b90d3a1134a45869b10521364060839c814307bc0f689f90d0e1ae40d087590e9e1a741db809501420a7c0eb859f04ad068638d81ef0d720ae40f6868701e2007c08c811703420d320d2cc8706be07bc0f68e6d13f21a1c6f786b9068a0d1c0d282d5197e0bdc08280c30fc63e3c3d5813c834b321c14481ef13f252e457281ed1cda0c24343835f0349037e0f78c8713f239b491f80df006a02540a041ef80ca079600f817681bf48fc64389eb03da0a7c06f822880bf017c2ce41d38c1a0f020abd07b02ae41820aac2891995020e041833b15c1020e0f7815518261c6c18f808303ca010c0e941e583de0554609871b063e0a6c0f7828902aa304c38d831f0eea47f40f28cf105a507be0f7871b077d081e521840b019d07be1448de1040e166c0f782310e3a0a3c20d4207886a0c7a0f7cde10b361dd411885431bd608b20f2c01f0eaa0cf435b80650dfe2b84103937083871a2c80041bf8cfa318a075c633091a043206ac8f10219006e0ed801a819b2294459928b0c1a1b42065c63908c103261af8292809b0a041514023a6da4f1c15d912a803f01343a9801f00460bec14980c9053a06fc93280cd28ca3574300838d0bf20b641d5838f25ee490c37283c70de209240e1866a809b1d4c9d0839880470bec14980c9053a0a3432b80d50ca603ac2e9804d05ea499406586db0d1e079200fd4170ea607cc9d080270046007c39386e70d6e0b3c9418d531431007e01187532742188424381f3037e4bd4233834107320f3c1bd801f0739008e3a993a1090e505c0df86510cae008c36f81ef0bba0e620f7c37b0bc61ee20dfc753085906863238320830b02f404c819a80434c5449f88b4802f09cc0c283490eaa0a2c0d08a3b03de2c0c65d8021002e02141bb41a1830a0074139834928161c0c145875503d621ac17581a0830b061497a82fe830b06141a5908c830b061404282930c020084103937100ea08bc1a5865b059506160428293019a18040108185060e06fc1a58a6a87a7021405643cfa8ca0a4a1e3d22100c90e1e4108678807b241c4058cc5013200f202ec05d17250dc60a0834382320d0a186c26f05250b9604c826685c30f04266840b149d063e15484e506e104c64468f3c81a71c04239401d8dd61be401182e115c2008c00e80d302d60c2c17f840f07b604c42e9858b0785034e37a86f90dd61b7c00e86570ca2034c2e8837b26c1034e35c837e8047007427c81170046007427c8207071a1bac37c830d15be194432b8537070d008e00e84f9040e0e3437c86df0b861bac97894cb031e2b7c1b7822f00e9007627786df0dd6195c328801d0ba60dec326401d8ca2165c27786df0dd61be432985b5193e034c160838d052600741f294651aba0b946a0862e803b005c00e80231a263272069c6eb0b2e13bc1c686f921ae034c56f93a1004d034e117829300ea03141f24007800e034a1a9c00706a5067e003819e878b001c56240c3800e030a19ac00706690f060038a908773001c26e43b5800e140a15ac0070569094e003825283fb001c0fe43b3800e1a4a0f4c00703d10e7e003839e8757001c2c243a9800e19ca1d1c00708090e66003864a872f001c4f24393800e19121c7c0070c6d0e1e0038630870b001c316437f800e17ea185c00706150df6003873e86eb001c6694371800e175a1b4c0070b890d6600385ba85ff001c38c42a9800e16ba03ac00700e90a9e0038b2881e3001c07842a3800e180a149c00711450a46003876284e3001c2854265800e27ba130c0071679096e0038c1884b3001c61f4255800e28fa127c007188d09360038b048497001c568423d800e10da107c00708650816003842683eb001c1d541d5800e27f20e8c00716fd069e0038b788347001c56c419b800e0dfa0b9c00706f905c60038abe82db001c6224167800e2cda0b0c00715a5056600389dc829f001c4f14143800e243209dc007121504d60038c4e8207001c51b40cf800e291a05ec007148902a60038b26814f001c5c04093800e3142047c007167d01de0038ada80d7001c62a4063800e0932030cab71bd20f5a022c0610edd00ee41081d480730f7c4fd403783e6029a01acdef1cda07b460b8ae50d0e4ce2003c0bd00ee21c400383c90942342a002cd1901d9000e01c8f1300c63c8478f860d0152040c00180451cfa001c5484003800602a477080391e26018c7908f1f0c1a00dc05280050d8a47fc79180350aaa066c75b403580723c4c03180a900063c842d180931e2d00160548ee100723c4c0318f211e3e183400285a31e2e31dc73e8a8c800b02a477080391e26018c7908f1f0c1a155c2e588890f5e155467588f302b23adc24f8f2305d23c52001c0391e26018c001854f1dc23c8477d85a51e3e183463640039df6000c00282c301490016001803700723c4c031800523fe01aa002c0371e3a00e478980631e42001478b803b110e1e2401a8c771d6d00d60b78035079d00ee01d8002800b000c002803b807601ae1628f22807700e478980631e4216942af83750b9500161e58003006e3c7401c8f1310fe221493d888b261652941f6823d09623c641d1806f058a0adc7918f1f29423c02001c0371e3a00e478980631e420024367808f1e2e04ec791855f000604d406780a51df6)) (q (ReplayFast.packedGroup 6 0x2bc0748489018e115400f8b93066601bc052813f0c7e1262052caa90fea22743fe801f17260d3c07487430cfe182c28980f909ce0e2c36c849880bb0174042c01f061500d6020867b015e122c0428035014a2d0a01ac0e90c1a010433d80af0916021401a8b43003e2e4c02080e906662aa43fb87f5115222740588d8907090296074804117fe007c02e8b9306660292042c00b212e01d45a180410cf602bc0748743010a0c8c1b187f50f7e030a063c5150615030e042832304662e541a0820900ba09a201ac00b006a010433d80af046602145ca8323041209a43e087f915522d0a058c70f037d02963a183630fee22a444a8e5c810b010433d8085051202ba050c337014d02460ea82f3029d022e0f7800b0af648fc3eb89d5105d0216185808b001608c410a828904f607bc00f807f03e607642b18241064e0212045c00b04620a240de808b196e024400f81ef1d2e0212048c0410cf6002c983813317fd021602e918e80fb0ac42e3820e80bf002c499405b8b8e018202cc0831959010618593a7172100d684b8bfe80670a4c137857f0f31004e16487790f06497443e95151a460b5c15e80128057002c1184025846a09ac10987bc803b1d0c31f83af11fd002e020801f02ee016c015822f0082007c28a801d00161ae460b8033052609fc4fc8025006a27b402c8627053d00d602084a7006900ce01a8041094e00ca01ac01d045e39b40158639008200d434e883325fe2b8a01ac02b045e00744fc86390016017c149807d247e028401a407d845e007435c8041003e002c02f8393004a0e3c321405f86be017c0208289274e00ac117801d1cda27e434386b9068a0ae4058807c80bf00ac117801d1cda27e434386391bde305c0e7923f021200d43f08c591c4100ae0208085045e007401580910082007c02e8f8f0122016c117801d00be371414f405f81220074117802b00b607b46bf8041003e305c02f8ae500ae029402e8e771f1e4f847b940a5810a010202fc04100be021604282a080bf017c00580a1a4ca521202fc041003e05dc0208293262a00ac02d822f003a07b416382bb00be01f602d801d045e305c4fc8041003e39345728cfb00ba3e3a015c22f003a00ac048805b00f902460f28040810b024416f80848123010413c82930ec207dc98a8e470396322458a4085845e007403ec1ed058e1ae202fc2a1008100ae02d822f003a00ac0f781ec805700ac0a0805f00b7010413c805b262a0a4a02fc22f0082007c00e80dd05761ae201ec05f143100ae0a0822f0596016c01582d10082007c06e822f149600740e78c17007a0a7a015c22f05960b44020801f00560cd49d38e891b7d00ae0a08041045e056c00e923f001609e40e7802b24ca0382015c01d045e305c4fc8ae506e6015c2118cfb0efe00ac3c881ff01ca355c04b876880674bfc020402ba11600ac019404d8122190a020c04d0082016e13c829306720a0a020c04d0082163c032801d00160bfc932822f066a52e44fc8e6d1b7e0aac0788687058e07b2026c065003a013413c8293008252e417f88e310490106020828505fd01060208065003a013611786b88083002c17f84950e0e2dac1fe83fb175626ac19a80c70e5a36fc1e180490711007600e80a100810076020801d045e2b840f58b490106354c6f988bf083a0652020c0f700160a4c1c78ae102a601fc9328afb17fd0076117801d16920b4a00ec22f0016007414983a9072e0e4c113827915c2064c0cc8ca305a203cc131871b01ee07bc16885bf0aee35f401fcb4d021900765a48d53045e2d24168836b06da020c144801d03b20b8c3998a18803b2d249ad400b80b6002c01f939b073200741e4403f8016050400ec2ff094e0e62005c22f00b607bc643804115c239b400e803f0512088c163814100fa002c026407da74e129c571404d95c207bc84f846b021900fe1178c8700822b840f7805b003a0fb401f8ae50b1e0cd41638dbe807f07bc60b89f92a32205c3c18423039e4e6c01f8766808301041d485b50b120a0402681eb249e1e1c1fb8d50808300741178041068a0e4a020c04102ca0074191822f00b607bc643807d010a15b463b81931946292c061839706a6037c39286a30e361b842dc8cbb098634742c1807f01e20414052806d030240440ab8bbb1cb231aa082c1fd06ea0a9c57883b2814b029486191b9021646aa06fc35301be1bb40a0807f0789037e410831902821a5460040c3868a007203ec4170083007402d86f9032e06240c88d191aa601fc2878d510442080c27b8345097e0f1406f401d845e016c0f78c8707621ae404280ad15c231dc020816514962d9c2d5853500fa3a146a98df300fe079c9ad850f0252030c00e889f078a0ea41a9890901bf0e1c18c40c383de1ae45708b49010607ac1658c0b0839016e117805b010a02b40208ae10ada321c169893f031a030c1d483970726098c38d940f05a235d43378afd0a99030e02d8085015a010416980a1868a2b8202dc1ef190e1ae40f68e6d01be27e43438c1705720284572837300ae15f41848bad10ea21ec3c0805b0bde52c202dcf8f1ef2016c7bd40a181be321c0f786b9057206941498e6d04de07b44fc86871bde0284078801f022e030c0f78105069a3ec47c78fab05fa187c09e8cf528021e9429892710fa2353c11f40a1990e) (q (ReplayFast.packedGroup 6 0x22e445988bb0b2620f43e2847b0f8208c4090846d04ee09d435386a5041208dc136809b0849013e19b8289094201a4027813504b2083c39d8099021a139431f884d0156093c0b3833901234ac4039c85b07a1013e005947f00e6128404884510cc215042a385c7066e00840f7800b0916028404b809b0ce218fc36c88b9107a08c4090804f00120b147ad40a180e602442e3833704da1f0445d86d907e9024603985c701320cdc005809128fe09b2048c5c7066e1f0445d86d9021901ce5fb8069801634d2021c1db095612d200bc41700420a4c0078ddb00fe0084149800b002e425c17f401789a2005c11981170085005e010801709160dd4153936306464232021c01700421344021820903ce42341ef927f06460ad413487c10ff20d8c94b869f0969010e010848b211a0c8c9b1818a80430d14846802b0086008405693a924920bfa00bc1e9001e005c932801f05fd014e0058072804703b40258293001e122c005810d014202dc011830f095612843a58367096a11443fb87fb0fe6198441e879f0fd201a4044805325ad01a618783670ff61e7c25a8d6902f6052408080688047070405b804b01da02840868293001e122c204874b06ce1fdc3fd87f5107a1e7c3df80910956128460d8c0d0cc2008c0d981b717c620dc0ba40238cc2240448180ed06ce1fec3cf87f7115220f40f7800b01b6029c268818f0112303c0118af8816f012c07680a1021a0a4c007848b03de002c0a1820f034e04ec25584a10772067c09a82590fee1fec3fa8661107a22a43cf87bf0122096c05b80db014e13440c78089181e0934011d3c70046502a053c12117c605ec0d881490202166423640a1821a0a4c007848b26fa138405384ab03a202849c240a789164df43a4936b014321843df82dd01230a4c0059097046634cc5ca404b821a0a4c00783830132129c07684ab0096128404d809709160244034937d039102461b2937d08a101a633082930016083c18785470a824eb43fb87f3107a1fa4090804f0006014e34f93c70e5a4db414c8129033a37fc18284f4809f1da421e805308d9012e24581850bb21464025840b26fa0e92025c40b05cd00b6042826f03de002c0388009009e00b402587d7223d012e004808500e2013c016826f0fae012c04280710012013c01680390d8a002c4419110809701c40428009009e0974016803902fa09bc00587d72206012c30681848097012c004807100161a2c343911922420ba415f911307f2214488a404f84de07bc0058fd31f2a155c3068cc28073030c042800f04de07bc0058039009e01a40388009012202840b980991fa618247ca40a1801201c4042826f03de002c050820501323f4c7ca85c919850286004807101da0294042800f04de002c12287fb0fea21943df80a10b0e21d492e951d1f2a376c0c240a18412002c34586331bfe083c11982e4812301a407681d504aa033c81387fb10ca376c06a80bc80d301a40ea8333019d01a619880a0809f030c0278aed0816163202dc7d3059e05043948315055a128466c8068809f00e40048071042e030c0528085001e09bc0058ddb052232040278fd516ea4482027c1ef00161a1c2ac8033223e016c7ca4039801e002c4a8883b018e013c0058217056e00d44a885510646030c0528085041237fc0a0806d0466122c01c809103a218fc053403980da0c8c0768038818f002c10b82b7006a25442a88323018603b405280850412003c41d8dff028201b4119848b01ba00e601c83b50fea1efc1338269018e171c20580188073037c1e6840b0071037e0f780df16fa2dec18785c701321c3206fc37d26d6102c4308311052903760618085041209bc0058091034e074405381d5040a18fc26f810104be026480187d71f35024607682b5076a1fec3fa88650f7e099c063818526d60242061c0a5010a003c0f7800b0542376c25381f305920b0c1a183f1064e08ec6f18061030a171c58540a5801e304406185010149031e2ec82f30d3e02644f040c3803e180417f40a584fa1c9c04281ef014a15d42ea8dcf01863a1c73940c3814a15d42ea8d8104fa17fc38f8085001e07bc06386bb26ae0c9c03880090186038c02f862901ba4d6c35083ea81bb07bc1288fce8187002c2ac8687006619d488d40a584fa1c9c38f872d010a07bc00580a50d361cbc06180c701ba0c7c1938c3281bb07bc071800b038e0bc49ad82bd00da0c6c19388f708b231ea063c27d0e4e3a1a061c1ef014a1cbc13e86010e4e1c7c0428e731bf206f429382fe814b09f404285730baa1944314805f01624c6c19380a48163002c2a840a583de002c63d8071001212e45d9855b1706446c7ca816f119502160429265008603dc007856d16c2349c63c8aa51c19021602183d280bb0b0c0a040358b4204b40628606801f0a2400781c9066600d2007c1c9001e00d60428b92801f03a4020867b015e029447087f5113a046c02e803504de07bc005800f018e02c48968d3101861ecc7a640c781d2003c020805d0cf602bc01a868503760734185400f80ba03a4020867b015e029447087f50f7e07e43fc889104de07bc005812b027e17ac31d863d01861e9492e85e9001e087c89840c3808218f405280e90cf602bc47087f50f7e0174204800b018608cc84b8b84818709ac4228268814b017401a80410cf6) (ReplayFast.packedGroup 6 0x1c1e080170282017c5a49425041e04d4009c099023d001ea1280070106004c02c801914860ac46298ab30132005c0a0805f023d006600c80170282017c07885c7002e019420a401980b2273455881e1154e198439e801d0bda0784553801d06aa0ce4550809111822aaa009c007284a0064009840b0106078419c893707de423404889cd096e1002009c1e100ca002c00b85c70282017c00d840b00de44b47a6923500aa0004a3390f3002648ca00dc40b087100660f081f100ca00cc00b814125724c5c00c840b052e12441eb40198106102c00c801186de2f2c15e8428800f0074a128011000e00cc00d80170282346495c805f0042102c01280190656378a010c40b07ad006e20584d4800f0074a128011000e006c20584ea8037001c03280170b8e050402f840b082a141a003c065003a006c00b85c7037208d468c84d10a2e001c05191548037006c0f08d6f153a1aac3a485ed007e078c0168937004218fc31180cc807f1d242f6851b10be188c20580218c2a144200dc1f1025249fc95c8e8501fa122c01f89cd010218cc0ef84a4802317b40f0801102524ae4742803f139a02045508ab315622984553863f0e7a300a008c1e100ca006c0088a611672005c2e3814100be1052008c01b0082004452b8b071602010a008c0b50d561cf42f6835500422ac446e8aa7160206d4008883f0f9609dc9888aa1153a087410d82390c7e1acc9ec86650b261064204817e8043005c11a80431a3200843318a408083006c25a8357002e1a0405c401b8562310c5848b3b156602d4091944d002e1f3468c801b1485008698887c727ed007601082931a760072010c293008200841704077855612ac6ed8c37013d010604b80c9158201dc042809d11f20102042c0c9158200745278087066e0212043c07701922b0400e84c502c201942e380831fa60264042c9db00b3045c02c407781922b0419c801c808301dc56b401d803a01049d382e0808300740208077149e50945264041803e0b8200ec62100390086005867b01250076010801d001602140208d3501162b52042c01d157a19ec04b808715ae13140b089db03b602642e380852601007603f8515157a4bfc00e8acb0a2a0074566809b0082052c0a684e5117a1e7ca2d8468813b19ec9d38ad70ca6293c020801d0d39026e28a89cd003a2762049cd350081022e0458adc80ef024c0458076812f024c045862100ef102c03b40938116132431082928117131c04580930526008452840938526022c0f1811700b2102c1e081710d560cb47578acc8117022c205815881170a4c04580930816026407481e1007e092c5668141092218fc5a4805f1ff1024e28a82e08117102c0d140878e861cec03b408589ca2b3203ed465150d01d62ab839a80d312a41d1405b804e0c2a029c0170097129c1bf400f801e0a4a023c293001e0e8a019c40b0a55008e01182d2805b2ac40f1851080572adc53884411559008e9e782ca802f00fc0158017004600cc02382c30059011e0118139026e00fc149802b002e0294253800b1bfe04440438047197900ce0158023007e0a4c00b804b094e00cc00580a507e204dc321804798e2094a019c033052500be1488c80804700ac011935b008e1c6c206803f0056005c01180b1005e0a4c2538032808f00fc01580170956008c058802f0ae60a4c052935b094e1ca415f81c50067014c129402f809600b61498085005a3ed2011c03f0056008c6a9935b002e129c00583230526094c03a880f0485008e019802b007e0a4c00b8085094e012c011802f005a0d0402982a8805f07bc005802f000500ce015803f042a0a4c00b80a5010a129c25581ef00160a4401c80030066012c017cfc31f7e3e4c017855f1f8100ce6a9828706460c9c1f8805a802f00fc0158293010a005a017c29304de00cc3eb802f013900fe03e833900fa07c400e851500160dbc0458069007e04dc04982cd0852011c3238c7105fd024e01f801d0a2a01f404181ef01de0af435c831317de04642f382fe807f0b4c16784bd02d600fa034c08b00fa23a400e851509420084034408b80be07c41b7871b00fa12ac4748cf128ae1c7c04181ef26b60c7c206809307e609bc0454069851201a2049c01d10b649f41ac407d8c4201f2044c1df013202d40bd879725ce084c430938504c101f600e84a10042122c255837d00fa02240678173021a023c04c832b099d0226250801d095601f41be848b0112102c29983d7052e135422783ff0cc20cac0a58863025e4dcc41e8097013603f407f8c31117e047400c846d087a0022044c5150042009203ec5150042122c039807d06d2102c26f83a7074a0acc1a886ab065a18fc330850480fb171c19b81df08161b5c1ec844b0c7e141a039c10d09be013c3198861113a01cc0cd814d04e101ce319886125ce077c04c8d170151013e13280bd03ea1aac1968ce8804b081c073401d894e002c69a804f003a0a24250848b00e60cac0a5862115ae310c158809318a6198404c81db016a51343a18213004a1f243cb88a50c1a20f40bc868d011230d2039cb2511d200745fc406983de13ec03985b6803b0074027c0210705010e2f683550e7a1aac068944c803b129c19b86c505121284005848b009e06ac0d481ad03b6010c2628451041e01f439d85ed0cc20fd427286d9003a)))) (q (q (ReplayFast.packedGroup 6 0x360018071231e46041bc8074800f003400880170782122c1178293000e007c1a58045042e0adc4e68035002600b400b83c1002a164401240158526007c00b822f212e2a1a008c05d001b0034245823100160f041498223000e007c1a58045139a004c016800102d20f02006c2310526088c003876f0462002c1e0801f006608c4005834b139a0d043b7800100de08c400583c1063a050416388eb218a29c4531807b1545001e029805d000e12ac003869d058e20ea003c231001a001c1638140800f08c40038011067e0a4c1cb83a9094e089c148811705a2079c01e4011800e0a4c25382910462089c5ca83a9071e0d341cb800b002215dc00a82b90bca04643234015869a0b440c382af01820c62008c4a7077a0e7c5434007800223ac118800b15250006000800700860f22006c00b0095001e1048231001629d2000c007293e0002003c001000e08241668b3305a100060f782090462002c00680fb0f5a20240008b770081003600682090462002c0008003002200549cd869d06fe4bfc1cb8548802b00340a08011841208c42c78067000e35141de8e4d290a4a946608289050209fc0088049027200a2008c209000e0514118800100060b442b88023090a0042006c2090462002c0068015185a03ec3d6880916ee00040018f3b1e6e0c9479e4015801a08440a0800d801a00046e28040801b00349cd801480470d1c3298022801b0824118800b000e0b4402593c0800307bc0008b49009d0006000802b006208241188a4b00164b543d687810f12202440f8fdd16824002000c031041208c4005820b0f5a1e043c4802f007e207c104823100160f0402782c70062082c3d388770f561f8c3d688490f021e943e8802b000e40047fb8fb11f823f4c6bf86110c16226c0e184bb00020be4006805101b2102c152849706060c04284403f805e0824118800b0056105434e8a92805f00c410482310016082c3d388770f5a1e243c087a5101a013c024802b007e0ba4017403f80620824118800b04161e9c43b87ad0f121e043d2880d005600fc1de802f903e00ba01fc209006208c4005820b0f5a1e243c0881f000e0824166804f006208c4005820b0f4e21dc024802b200a40047d88fc10d0e0c245a78fe50d8a019c726828904fe16a45f7402fa0023f946bf88928057010c015804f0792016a015c04f0056001c104939b059900ae017802b009e0b1c5a483ad041208c4005803115d21e94938803f200609bc5ca9467017e3ea201fc7ab0fc61eb43c08fbf023e1d9c7f181fb05f100be10482310016074a015c02b01ee08240278007005e05141de803e809b2e5400e403f80622ba43d68781075a1d9c7f1402f81ee0824118800b00622ba43d2880d01fa0c8c16383ad2006338c9e083bd1fc6015c6d983c10c1e10241d085310b0234ac08386c90f423fec0bd8197139900ae07b803115d21e9c43b804f273602541d68c4b19220ca47dc40158412001c16882cb082600541a386530412001c168857104620b2c1498397094e0ea4113802f08ea194406040238016007c1cb803e8023230c0174009802e003a003c00901ee002400385710c560b04104823100aa01645ca8227044642749ad93fb0856008a003c055211a015410482d3001208c400589cd0722004498b805f000e0a245ca8225009a0f2c9cf853d24864bdc958802b09fe043c08a405fa5720e5a008c00900aa082416982310016012409c805f00c6281c1128bef062e0d7429e839508de004202fc00b0446017c1cb4011877a01f2004c059041208c41118281044a2e541448055001211fc00882c10c8601ac34e899f079202ba035c2090462002c08b80ef01fa0164111839317de051c0af815d011a206c39c806b09422bea035c9cd08e6299c0c18a7d09b62f92008c20900b22e5402a82310446002423f828900160f04140822705a618ac0a0935b002220ec150806b007e0bb2008c48b0c7211cc5298a6702360044057898915050046245817d0d2e19542c18695094612a45c9856903ba29fc26f81ae801301641048231044a002c5ca828900aa0044160861b041a1eac4458c570012046408b822b0a5e273a004c00900e2472c53985b280230824118800b0782050453c84a7002101ae032801f1e81001e14980070165016602a8293262a0824118800b00b1018e149805fa62a01661e0800701a5015615c804f8282010e10482310016012c53a40419d7604c479f403f878200ce2f0802d88164a22012c00301ae0bba010c00b04620c2c00b8d6080370a2400e401986ae1884536817d15620f0410c801905260e5c52b928911c21fdc3ed82db17e20a6408e82791d0a435c1b040198c4205f41e08065072e4a249234007800e0a4a009c51f06ae178405d8936800f188400340119542102c49b400780ee0784a12801d000e0f0400b81411a3203f4008801300320434270801b00e605cc047832b0111006e249848d02d9004e12a80cf009e0432008c0070782005c0a08b49262e34640f081f1284a01940098255017a040c24883390021004e00383c1002e050402f8b490032006c035801302e5006e1e08017028203f468c81e1066e138c00d818502da05ec973886101d5006e27183c1066e077c00b814100be2d2407e81e1003608f45f9886125ce119419c809100c5006e00b80128033) (ReplayFast.packedGroup 3 0x36005800500fe007c00788c30055002e9d38005808e00140b58009079100160068009008e050407e80051a324c5c0328007061a08c4026800b0782273418e802d25ee00640148381000208ac4f884e1004a124c065402d808e002411883a9001a34640328007052200a401d8001004a1482014c0090792011a006c009065e011a004c00d094e00241bf400d801a0024014801f093a01fc015c6770226299c5418b9314f229ec8b08150805300241d1400d801201a2001c00300e200347da80f5231d007601c801c8003000403c4025800223aa011c3f10039005e1378dbe802b37fc00e4013818a0072008c2270039)) (q (ReplayFast.packedGroup 2 0x1c6088023001a0c9c00e8002801b001403f8677139a000410b801f045e0c3400481f30e1632dc0098163001605044a88b49059203f44198015004608cc19380030476378c03680610776298a003c00f00550006005800500fe07cc00f830d001200345b7800706e208c400883c90002148412385710049) (q (ReplayFast.packedGroup 1 0x9c01b812718620554092835b1d12005c118400380420dfa000c009061a001400f81f300fe1c2c0058001045e085c65b8141118625440098b4902c6) (ReplayFast.packedGroup 0 0x800325fe000400d800303ee4e9c00f84a70402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33399 : (runProg 6 (evenMask 217) (s33399,get4 s33399 0) p33399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7034 u116 116),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5147,Z7762,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5817 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6522 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R Z7171 u116 116),(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),(R (R Z5379 u36 36) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2236,(R Z5986 u68 68),Z2236,Z2236⟩,⟨Z3080,Z6670,Z3080,Z3080⟩⟩,⟨⟨Z477,Z4633,Z7292,Z477⟩,⟨Z1453,Z5639,Z1453,Z1453⟩,⟨(R (R Z2400 u102 102) u106 106),Z6128,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3226,(R (R Z6806 u68 68) u92 92),Z3226,Z3226⟩⟩,⟨⟨Z703,(R Z4864 u36 36),(R Z7633 u92 92),Z703⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6276,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,Z6907,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7056 u92 92),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R (R Z5164 u38 38) u102 102),Z7835,(R Z941 u20 20)⟩,⟨Z2096,Z5836,Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6551,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3849,(R Z7215 u92 92),(R Z270 u38 38)⟩,⟨(R Z1257 u26 26),(R (R Z5399 u86 86) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u76 Z2277 76),(R Z6015 u68 68),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6703 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),Z4764,Z7352,(R u15 Z525 15)⟩,⟨Z1499,(R Z5671 u36 36),Z1499,Z1499⟩,⟨(R Z2501 u104 104),Z6163,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3251 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,Z4881,(R Z7658 u92 92),Z721⟩,⟨(R Z1788 u36 36),(R (R Z5768 u36 36) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6316,Z2700,Z2700⟩,⟨Z3458,Z6936,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7112 u92 92),(R u65 Z66 65)⟩,⟨Z1063,Z5188,Z1063,Z1063⟩,⟨Z2141,Z5858,Z2141,Z2141⟩,⟨Z2986,Z6587,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R (R Z7235 u92 92) u116 116),(R u79 Z331 79)⟩,⟨(R u90 Z1324 90),Z5460,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2330,Z6040,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z6726 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z4797 u86 86),(R Z7432 u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u90 Z1533 90),Z5707,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2529 113),Z6196,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6847 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4899,(R Z7687 u92 92),(R u79 Z744 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5785 u36 36),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2753,Z6416,Z2753,Z2753⟩,⟨Z3531,(R Z6980 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7135,(R u65 Z127 65)⟩,⟨Z1094,(R Z5359 u86 86),Z1094,Z1094⟩,⟨Z2162,Z5930,Z2162,Z2162⟩,⟨(R u63 Z3024 63),(R Z6618 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4334 u38 38) u102 102),Z7261,(R (R Z401 u68 68) u104 104)⟩,⟨Z1367,Z5596,Z1367,Z1367⟩,⟨Z2361,Z6088,Z2361,Z2361⟩,⟨Z3210,(R (R Z6752 u68 68) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),Z4846,(R Z7573 u92 92),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z5725 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6224 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),Z6886,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5123,(R Z7724 u116 116),(R u15 Z766 15)⟩,⟨Z1917,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1917,Z1917⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6464 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3582,Z7005,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3639,Z7038,(R u1 Z7 1)⟩,⟨Z864,(R Z5152 u36 36),(R Z7766 u116 116),Z864⟩,⟨(R u40 Z2040 40),(R Z5821 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2862 40),Z6528,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,Z7187,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2241,(R Z5991 u68 68),Z2241,Z2241⟩,⟨Z3087,(R Z6679 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4694,(R Z7332 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨Z1471,Z5649,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6813 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z707,(R (R Z4868 u38 38) u102 102),(R Z7638 u92 92),Z707⟩,⟨(R Z1736 u36 36),(R (R (R Z5755 u36 36) u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z6288,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z6912,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7067,(R u65 Z34 65)⟩,⟨(R u84 Z951 84),Z5170,(R Z7840 u116 116),(R u84 Z951 84)⟩,⟨Z2108,(R Z5843 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z6558 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,Z7219,(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),(R Z5406 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u76 Z2287 76),(R (R Z6020 u68 68) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3127 63),(R Z6708 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4784 u86 86),Z7368,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1504,(R (R Z5678 u38 38) u102 102),Z1504,Z1504⟩,⟨(R Z2505 u104 104),Z6168,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3255 127),(R Z6831 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4885 u106 106),(R (R Z7675 u92 92) u116 116),(R u15 Z727 15)⟩,⟨Z1798,(R (R Z5772 u36 36) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2717 49),Z6336,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3491,(R Z6943 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3730,(R Z7116 u92 92),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),Z5192,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,Z5865,Z2145,Z2145⟩,⟨(R Z2990 u26 26),(R Z6592 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z3884,Z7239,(R u79 Z343 79)⟩,⟨(R u90 Z1334 90),(R Z5471 u36 36),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2343,Z6060,Z2343,Z2343⟩,⟨Z3194,(R Z6730 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z620 15),Z4809,(R Z7441 u116 116),(R u15 Z620 15)⟩,⟨Z1542,(R Z5711 u36 36),Z1542,Z1542⟩,⟨(R u113 Z2533 113),Z6202,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z6872 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4903,Z7695,(R u79 Z748 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2771,(R Z6438 u116 116),Z2771,Z2771⟩,⟨Z3539,Z6984,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,Z7150,(R Z139 u68 68)⟩,⟨(R Z1098 u24 24),(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2210,(R Z5956 u68 68),Z2210,Z2210⟩,⟨(R u127 Z3049 127),Z6623,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4556 u36 36) u38 38) u102 102),Z7279,(R u1 Z426 1)⟩,⟨Z1387,(R Z5614 u36 36),Z1387,Z1387⟩,⟨(R Z2370 u38 38),Z6095,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3214,(R Z6756 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z680,(R (R Z4850 u38 38) u102 102),Z7584,Z680⟩,⟨(R Z1631 u24 24),Z5730,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6230,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5129 u38 38) u102 102),Z7728,(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R (R Z5805 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6480 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,Z7012,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7043,(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5156 u36 36),Z7785,(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5827,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u40 Z2876 40),Z6535,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z244,Z3829,Z7192,Z244⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2248,(R Z5996 u68 68),Z2248,Z2248⟩,⟨Z3094,Z6688,Z3094,Z3094⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4756,Z7343,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1482,(R Z5656 u106 106),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6147,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z713,(R (R Z4872 u38 38) u102 102),(R Z7642 u92 92),Z713⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5759 u36 36) u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2645 u116 116),Z6298,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3417,Z6916,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z7081,(R u1 Z38 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z5176 u106 106),Z7845,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R Z2131 u106 106),(R Z5847 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),Z6564,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3868,Z7225,(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,(R Z5413 u86 86),Z1274,Z1274⟩,⟨Z2300,(R Z6026 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z6713 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4789 u36 36) u86 86),(R Z7395 u116 116),(R u79 Z555 79)⟩,⟨Z1514,Z5694,Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z6182,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4890,(R (R Z7679 u92 92) u116 116),(R u15 Z731 15)⟩,⟨Z1809,(R Z5777 u36 36),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6344,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,Z6969,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,Z7120,(R u1 Z89 1)⟩,⟨Z1075,(R Z5325 u86 86),Z1075,Z1075⟩,⟨Z2149,Z5870,Z2149,Z2149⟩,⟨(R u90 Z2998 90),Z6598,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z353,Z4033,(R Z7245 u116 116),Z353⟩,⟨(R (R u90 Z1338 90) u92 92),Z5496,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2348,Z6067,Z2348,Z2348⟩,⟨Z3198,(R Z6738 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),(R Z4831 u106 106),Z7459,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5716 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6211,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5083 u86 86),(R Z7702 u116 116),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),(R (R Z5793 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2777 u38 38),Z6446,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3553,(R Z6989 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3773,(R Z7160 u116 116),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R Z5371 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2217,(R Z5963 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6655,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4590 u38 38) u102 102),(R Z7284 u116 116),(R u65 Z441 65)⟩,⟨(R Z1392 u92 92),(R (R Z5619 u38 38) u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2378,Z6102,Z2378,Z2378⟩,⟨Z3218,(R (R Z6761 u68 68) u116 116),Z3218,Z3218⟩⟩,⟨⟨Z690,Z4855,Z7596,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6246 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z6898 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5136,Z7732,(R u79 (R u76 Z790 76) 79)⟩,⟨Z2003,(R (R Z5809 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u63 Z2826 63),Z6495,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z7025,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7049,(R u65 Z21 65)⟩,⟨Z917,(R (R Z5160 u38 38) u102 102),(R Z7795 u116 116),Z917⟩,⟨Z2086,Z5832,Z2086,Z2086⟩,⟨(R (R Z2906 u104 104) u116 116),Z6540,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z261,Z3843,Z7198,Z261⟩,⟨Z1235,(R Z5393 u86 86),Z1235,Z1235⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6007 u68 68),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3118 u116 116),Z6696,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4760,Z7348,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1494,(R (R (R Z5663 u36 36) u38 38) u102 102),Z1494,Z1494⟩,⟨(R u40 Z2469 40),Z6155,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3247 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z717,(R Z4876 u106 106),(R (R Z7649 u92 92) u116 116),Z717⟩,⟨Z1765,(R Z5764 u36 36),Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),Z6310,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3452,Z6930,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7107 u92 92),(R u1 Z42 1)⟩,⟨Z1038,Z5183,(R Z7850 u116 116),Z1038⟩,⟨Z2137,Z5853,Z2137,Z2137⟩,⟨Z2965,Z6571,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),Z3876,(R Z7229 u92 92),(R u15 Z314 15)⟩,⟨(R u90 Z1320 90),Z5431,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,Z6032,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6720 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4793 u86 86),(R Z7424 u92 92),(R u76 Z604 76)⟩,⟨(R u90 Z1527 90),Z5703,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2525 113),Z6191,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6842 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z738 15),Z4894,(R Z7683 u92 92),(R u15 Z738 15)⟩,⟨Z1815,(R Z5781 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6410,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R Z6973 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,Z7131,(R u1 Z100 1)⟩,⟨Z1084,(R Z5352 u86 86),Z1084,Z1084⟩,⟨Z2153,Z5903,Z2153,Z2153⟩,⟨(R Z3012 u106 106),Z6608,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4154 u38 38) u102 102),Z7253,(R u40 Z371 40)⟩,⟨Z1356,Z5506,Z1356,Z1356⟩,⟨Z2354,Z6079,Z2354,Z2354⟩,⟨Z3202,(R Z6746 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),Z4838,Z7484,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5721 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6219,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5092 u36 36),Z7719,(R u79 Z757 79)⟩,⟨Z1897,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1897,Z1897⟩,⟨Z2790,(R Z6454 u92 92),Z2790,Z2790⟩,⟨Z3572,Z6997,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3795,(R Z7167 u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2224,(R Z5978 u68 68),Z2224,Z2224⟩,⟨Z3068,(R Z6663 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4610 u38 38) u102 102),Z7288,(R u65 Z450 65)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),Z5628,(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6108,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3222,(R Z6768 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z695,(R (R (R Z4859 u36 36) u38 38) u102 102),Z7622,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5747,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5141 u106 106),Z7757,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,(R (R Z5813 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6504,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,Z7030,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7035 u116 116),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z7763 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R Z5818 u106 106),Z2029,Z2029⟩,⟨Z2855,(R Z6523 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7172,(R u65 Z226 65)⟩,⟨Z1167,(R (R Z5380 u36 36) u86 86),Z1167,Z1167⟩,⟨Z2237,(R Z5987 u68 68),Z2237,Z2237⟩,⟨Z3082,Z6671,Z3082,Z3082⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4635,Z7296,(R (R Z480 u12 12) u26 26)⟩,⟨Z1454,Z5646,Z1454,Z1454⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3227,(R Z6807 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z704,(R Z4865 u36 36),(R Z7634 u92 92),Z704⟩,⟨(R (R Z1733 u36 36) u38 38),Z5752,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6280,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,Z6908,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,Z7057,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5166,Z7836,(R u84 Z948 84)⟩,⟨Z2102,Z5837,Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z6552,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3854,Z7216,(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),(R (R Z5401 u86 86) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u76 Z2278 76),(R Z6016 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3124,(R Z6704 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4765,Z7356,(R u15 Z531 15)⟩,⟨Z1500,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1500,Z1500⟩,⟨(R Z2502 u104 104),Z6164,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3252 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,Z4882,(R Z7662 u92 92),Z722⟩,⟨(R Z1789 u36 36),(R (R Z5769 u36 36) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),Z6318,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z6937,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R Z7113 u92 92),(R u65 Z67 65)⟩,⟨Z1064,Z5189,Z1064,Z1064⟩,⟨Z2142,Z5859,Z2142,Z2142⟩,⟨(R Z2987 u26 26),Z6588,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R Z7236 u92 92),(R u79 Z335 79)⟩,⟨(R u90 Z1331 90),(R (R (R Z5464 u36 36) u38 38) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2338,Z6044,Z2338,Z2338⟩,⟨Z3175,(R Z6727 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4798 u86 86),Z7434,(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1536,(R (R (R Z5708 u36 36) u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6198,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6855 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4900,Z7692,(R u79 Z745 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5786 u36 36),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2757,Z6420,Z2757,Z2757⟩,⟨Z3533,(R Z6981 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7136,(R u65 Z128 65)⟩,⟨Z1095,(R Z5361 u86 86),Z1095,Z1095⟩,⟨Z2189,Z5947,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6619 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4423,Z7263,Z406⟩,⟨Z1381,(R (R (R Z5608 u36 36) u38 38) u102 102),Z1381,Z1381⟩,⟨Z2364,(R Z6089 u116 116),Z2364,Z2364⟩,⟨Z3211,(R Z6753 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z669,Z4847,(R Z7574 u92 92),Z669⟩,⟨(R Z1628 u24 24),Z5726,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z6226,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3316,(R Z6889 u92 92),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z767 15),Z5124,Z7725,(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6471 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3585,(R Z7006 u116 116),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7040,(R u1 Z8 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5153 u36 36),(R Z7767 u116 116),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 Z2050 40),Z5823,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2865 40),Z6530,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7189,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2242,(R Z5992 u68 68),Z2242,Z2242⟩,⟨Z3091,(R Z6680 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R Z484 u26 26),Z4709,(R Z7338 u92 92),(R Z484 u26 26)⟩,⟨Z1478,Z5652,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6136,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z7639 u92 92),Z708⟩,⟨(R Z1737 u38 38),(R (R (R Z5756 u36 36) u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),Z6290,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z6913,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3694,(R Z7070 u92 92),Z35⟩,⟨(R u84 Z952 84),(R Z5173 u106 106),(R Z7841 u116 116),(R u84 Z952 84)⟩,⟨Z2109,(R Z5844 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R Z6559 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7222,(R Z295 u102 102)⟩,⟨(R u90 Z1265 90),(R Z5408 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u76 Z2288 76),(R Z6022 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3128 63),Z6710,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4786 u86 86),Z7387,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1508,(R (R Z5679 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z6172,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6833 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4886 u106 106),(R Z7676 u92 92),(R u15 Z728 15)⟩,⟨Z1799,(R (R Z5773 u36 36) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6338 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z6944,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R Z7117 u92 92),(R u65 Z71 65)⟩,⟨(R Z1071 u86 86),(R Z5314 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,Z5867,Z2146,Z2146⟩,⟨(R Z2991 u26 26),Z6594,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,Z7242,(R u79 Z344 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5472 u36 36),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2344,Z6062,Z2344,Z2344⟩,⟨Z3195,(R Z6731 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4812,Z7442,(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),(R Z5713 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2534 113),Z6203,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6873 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5078 u36 36) u86 86),Z7696,(R u79 Z749 79)⟩,⟨Z1871,(R (R Z5790 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z6440 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3540,Z6986,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3765,Z7151,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1100 u24 24),(R (R Z5366 u86 86) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2212,(R Z5959 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6624,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4574 u36 36),(R Z7280 u116 116),(R u65 Z434 65)⟩,⟨(R Z1388 u92 92),(R Z5616 u36 36),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2372 u38 38),Z6096,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3215,(R Z6758 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z686,Z4851,(R Z7585 u116 116),Z686⟩,⟨(R u88 Z1646 88),Z5731,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2572 113),Z6231,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z787 79),(R Z5131 u106 106),Z7729,(R u79 Z787 79)⟩,⟨Z1923,(R (R Z5806 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u63 Z2811 63),(R Z6488 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7015,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7044,(R u1 Z18 1)⟩,⟨(R Z889 u26 26),(R (R Z5157 u38 38) u102 102),Z7792,(R Z889 u26 26)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5828,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R Z2881 u24 24),Z6536,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,Z3830,Z7193,Z247⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2254,(R Z5998 u68 68),Z2254,Z2254⟩,⟨Z3096,(R Z6691 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u90 Z491 90),Z4757,Z7344,(R u90 Z491 90)⟩,⟨Z1490,Z5659,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z714,(R (R Z4873 u38 38) u102 102),(R Z7646 u92 92),Z714⟩,⟨(R Z1761 u102 102),(R (R (R Z5760 u36 36) u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,(R Z6304 u92 92),Z2658,Z2658⟩,⟨Z3418,(R Z6920 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,Z7096,(R u1 Z39 1)⟩,⟨Z1023,(R Z5177 u106 106),(R Z7846 u116 116),Z1023⟩,⟨(R Z2133 u106 106),(R Z5848 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),Z6566,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3873,Z7226,(R (R Z299 u86 86) u102 102)⟩,⟨Z1280,(R Z5414 u86 86),Z1280,Z1280⟩,⟨Z2302,(R Z6027 u68 68),Z2302,Z2302⟩,⟨(R u127 Z3152 127),(R Z6714 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7396 u116 116),(R u79 Z556 79)⟩,⟨Z1515,Z5700,Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z6837 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4891,(R Z7680 u92 92),(R u15 Z732 15)⟩,⟨Z1812,(R Z5778 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z6346,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z6970,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R Z7125 u116 116),(R u1 Z90 1)⟩,⟨Z1081,(R (R Z5342 u36 36) u86 86),Z1081,Z1081⟩,⟨Z2150,Z5871,Z2150,Z2150⟩,⟨(R u90 Z3004 90),Z6599,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z354,Z4035,Z7246,Z354⟩,⟨(R (R u90 Z1340 90) u92 92),Z5503,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2349,Z6068,Z2349,Z2349⟩,⟨Z3199,(R Z6742 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4832,Z7477,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5717 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6212,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6879 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5084 u86 86),Z7703,(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),(R (R Z5794 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),Z6448,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3559,Z6990,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3774,Z7161,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1151 u24 24),(R Z5372 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2218,(R Z5964 u68 68),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6656,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4593 u38 38) u102 102) u106 106),Z7285,(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5621 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2384,Z6103,Z2384,Z2384⟩,⟨Z3219,(R Z6762 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z691,Z4856,Z7604,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6248 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3326,Z6899,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5137,Z7754,(R u79 (R u76 Z791 76) 79)⟩,⟨Z2015,(R (R Z5810 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6496,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,Z7026,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R Z7050 u116 116),(R u65 Z22 65)⟩,⟨Z934,(R (R Z5161 u38 38) u102 102),Z7806,Z934⟩,⟨Z2087,Z5833,Z2087,Z2087⟩,⟨Z2912,Z6546,Z2912,Z2912⟩⟩,⟨⟨Z264,Z3845,(R Z7199 u116 116),Z264⟩,⟨Z1247,(R Z5394 u86 86),Z1247,Z1247⟩,⟨Z2273,(R Z6008 u68 68),Z2273,Z2273⟩,⟨(R (R Z3119 u92 92) u116 116),Z6699,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4761 u106 106),Z7349,(R u90 Z502 90)⟩,⟨Z1495,(R Z5667 u36 36),Z1495,Z1495⟩,⟨Z2477,Z6156,Z2477,Z2477⟩,⟨(R u127 Z3248 127),(R (R Z6824 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,Z4877,(R Z7650 u92 92),Z718⟩,⟨Z1783,(R Z5765 u36 36),Z1783,Z1783⟩,⟨(R (R Z2671 u20 20) u36 36),Z6311,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3454,Z6931,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7108 u92 92),(R u1 Z43 1)⟩,⟨Z1046,Z5184,(R Z7852 u116 116),Z1046⟩,⟨Z2138,Z5855,Z2138,Z2138⟩,⟨Z2966,Z6572,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z315 15),Z3877,(R Z7230 u92 92),(R u15 Z315 15)⟩,⟨(R u90 Z1321 90),Z5432,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2326,Z6034,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6721 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z4794 u86 86),(R Z7425 u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1529,Z5704,Z1529,Z1529⟩,⟨(R u113 Z2526 113),Z6192,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6843 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4895,(R Z7684 u92 92),(R u15 Z741 15)⟩,⟨Z1817,(R Z5782 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6411,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R Z6976 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3747,Z7132,(R u1 Z103 1)⟩,⟨Z1085,(R (R Z5353 u36 36) u86 86),Z1085,Z1085⟩,⟨Z2154,(R Z5907 u92 92),Z2154,Z2154⟩,⟨Z3018,Z6611,Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),(R Z4263 u86 86),(R Z7254 u116 116),(R Z374 u24 24)⟩,⟨Z1363,Z5507,Z1363,Z1363⟩,⟨Z2355,Z6080,Z2355,Z2355⟩,⟨Z3203,(R Z6747 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4839 u36 36),(R Z7486 u116 116),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5722 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6220,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),(R Z6883 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5098,(R Z7720 u116 116),(R u15 Z760 15)⟩,⟨Z1911,(R (R (R Z5798 u38 38) u102 102) u106 106),Z1911,Z1911⟩,⟨(R Z2800 u102 102),(R Z6456 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3575,(R Z6998 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,Z7168,(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R (R Z5376 u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2225,(R Z5980 u68 68),Z2225,Z2225⟩,⟨Z3071,(R Z6664 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4614 u38 38) u102 102),Z7289,(R u65 Z452 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z5634 u106 106),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z6112,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3223,(R (R Z6781 u68 68) u92 92),Z3223,Z3223⟩⟩,⟨⟨Z696,(R Z4860 u36 36),Z7626,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6260,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,Z6904,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5144,Z7758,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),(R (R Z5814 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z6512,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R Z7031 u116 116),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7036,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5149 u36 36),Z7764,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2038 40),(R Z5819 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2859,(R Z6524 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3814,Z7177,(R u65 Z227 65)⟩,⟨Z1171,(R (R Z5381 u36 36) u86 86),Z1171,Z1171⟩,⟨Z2238,(R Z5988 u68 68),Z2238,Z2238⟩,⟨Z3085,Z6672,Z3085,Z3085⟩⟩,⟨⟨(R Z481 u12 12),(R Z4658 u106 106),Z7306,(R Z481 u12 12)⟩,⟨Z1468,Z5647,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6131,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3228,(R Z6809 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z705,(R Z4866 u36 36),(R Z7635 u92 92),Z705⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5753 u36 36) u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6282 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z6909,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7058,(R u65 Z29 65)⟩,⟨(R u84 Z949 84),Z5168,(R Z7837 u116 116),(R u84 Z949 84)⟩,⟨Z2104,(R Z5838 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6555,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,Z3858,Z7217,Z275⟩,⟨(R Z1260 u26 26),(R (R Z5402 u86 86) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2285,(R (R Z6018 u68 68) u116 116),Z2285,Z2285⟩,⟨(R u63 Z3125 63),(R Z6706 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4766,Z7360,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1502,(R (R Z5676 u38 38) u102 102),Z1502,Z1502⟩,⟨Z2503,Z6166,Z2503,Z2503⟩,⟨(R u127 Z3253 127),(R Z6829 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,(R Z4883 u106 106),(R Z7673 u92 92),Z723⟩,⟨Z1796,(R (R Z5770 u36 36) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z6320,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z6941,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R Z7114 u92 92),(R u65 Z68 65)⟩,⟨Z1065,Z5190,Z1065,Z1065⟩,⟨Z2143,Z5860,Z2143,Z2143⟩,⟨(R Z2988 u26 26),(R Z6590 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R Z7237 u92 92),(R u79 Z340 79)⟩,⟨(R u90 Z1332 90),(R Z5468 u36 36),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2341,Z6052,Z2341,Z2341⟩,⟨Z3177,(R (R Z6728 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4803 u36 36),Z7439,(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u90 Z1538 90),(R Z5709 u36 36),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2531 113),Z6199,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6862 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4901,Z7693,(R u79 Z746 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5787 u36 36),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2766,Z6426,Z2766,Z2766⟩,⟨Z3536,Z6982,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7143,(R u65 Z129 65)⟩,⟨Z1096,(R Z5362 u86 86),Z1096,Z1096⟩,⟨Z2191,(R Z5954 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R Z6620 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4553 u36 36) u38 38) u102 102),Z7268,(R u1 Z414 1)⟩,⟨Z1382,(R Z5609 u36 36),Z1382,Z1382⟩,⟨Z2367,(R Z6091 u116 116),Z2367,Z2367⟩,⟨Z3212,(R Z6754 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z671,Z4848,(R Z7577 u92 92),Z671⟩,⟨Z1629,Z5728,Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6227,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),Z5127,Z7726,(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),(R (R Z5803 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6472 u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3586,Z7007,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7041 u92 92),(R u1 Z9 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5154 u36 36),Z7768,(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5824,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u40 Z2871 40),Z6532,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R Z7190 u92 92),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2243,(R Z5994 u68 68),Z2243,Z2243⟩,⟨Z3092,Z6683,Z3092,Z3092⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4711,(R Z7339 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨Z1480,(R Z5653 u36 36),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6139,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6816 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z711,(R (R Z4870 u38 38) u102 102),(R (R Z7640 u92 92) u116 116),Z711⟩,⟨Z1754,(R (R (R Z5757 u36 36) u38 38) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2635 113),Z6291,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z6914 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z7071,(R u1 Z36 1)⟩,⟨Z969,(R Z5174 u106 106),Z7842,Z969⟩,⟨Z2121,(R Z5845 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6560 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3864,Z7223,(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5410 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2289 u106 106),(R Z6023 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3138 63),Z6711,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4787 u86 86),Z7390,(R u79 Z550 79)⟩,⟨Z1509,Z5682,Z1509,Z1509⟩,⟨(R u49 Z2510 49),Z6174,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6834 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4887 u106 106),(R Z7677 u92 92),(R u15 Z729 15)⟩,⟨Z1800,(R Z5774 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z6340 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z6945,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3733,Z7118,(R Z87 u68 68)⟩,⟨(R Z1072 u86 86),(R (R Z5317 u36 36) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2147,Z5868,Z2147,Z2147⟩,⟨Z2992,Z6595,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z3886,Z7243,(R u79 Z346 79)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R (R Z5474 u38 38) u102 102) u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2345,Z6063,Z2345,Z2345⟩,⟨Z3196,(R (R Z6736 u68 68) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4828 u36 36),Z7443,(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),(R Z5714 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),Z6204,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R Z6876 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5079 u38 38) u86 86) u102 102),Z7700,(R u79 Z750 79)⟩,⟨Z1885,(R (R Z5791 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2775,Z6442,Z2775,Z2775⟩,⟨Z3542,Z6987,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3767,Z7158,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1102 u24 24),(R Z5369 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2214,(R Z5960 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6627,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4576 u36 36),Z7281,(R u65 Z437 65)⟩,⟨(R Z1389 u92 92),(R (R Z5617 u38 38) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2374 u38 38),Z6099,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3216,(R Z6759 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z688,(R Z4852 u106 106),Z7586,Z688⟩,⟨(R u88 Z1647 88),(R Z5733 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2573 113),Z6232,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z788 79),Z5134,(R Z7730 u116 116),(R u79 Z788 79)⟩,⟨Z1977,(R (R Z5807 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6492 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z7023,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7045,(R u65 Z19 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R (R Z5158 u38 38) u102 102) u106 106),Z7793,(R u90 (R u84 Z904 84) 90)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u88 Z2889 88),Z6538,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z250,Z3832,Z7196,Z250⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2263 u36 36),(R Z5999 u68 68),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3100,(R Z6692 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z496 76),(R Z4758 u36 36),Z7345,(R u76 Z496 76)⟩,⟨Z1491,Z5661,Z1491,Z1491⟩,⟨Z2454,Z6151,Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,(R (R Z4874 u38 38) u102 102),(R Z7647 u92 92),Z715⟩,⟨(R Z1762 u106 106),(R (R Z5761 u36 36) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2668 u36 36),Z6306,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3420,Z6921,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,Z7101,(R u1 Z40 1)⟩,⟨Z1025,Z5178,Z7848,Z1025⟩,⟨(R Z2134 u106 106),(R Z5849 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),Z6567,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R Z7227 u92 92),(R u15 Z308 15)⟩,⟨Z1287,(R Z5416 u86 86),Z1287,Z1287⟩,⟨Z2303,(R Z6028 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3153 127),(R Z6716 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4791 u86 86),Z7422,(R u79 Z557 79)⟩,⟨Z1516,Z5701,Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z6188 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6838 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4892,(R Z7681 u92 92),(R u15 Z734 15)⟩,⟨Z1813,(R Z5779 u36 36),Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z6348,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z6971 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3743,Z7126,(R u1 Z91 1)⟩,⟨Z1082,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1082,Z1082⟩,⟨Z2151,Z5872,Z2151,Z2151⟩,⟨(R u90 Z3006 90),Z6600,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z364,Z4045,Z7247,Z364⟩,⟨Z1341,Z5504,Z1341,Z1341⟩,⟨Z2351,Z6071,Z2351,Z2351⟩,⟨Z3200,(R Z6744 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4834,Z7481,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6215,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6880 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5086 u86 86),(R Z7709 u116 116),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),(R (R Z5795 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6450 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3560,Z6991,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3793,Z7162,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,(R Z5968 u68 68),Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4594 u38 38) u102 102) u106 106),Z7286,(R u65 Z447 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R Z5625 u106 106),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2390,Z6104,Z2390,Z2390⟩,⟨Z3220,(R Z6763 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z692,Z4857,Z7611,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2577 113),Z6250,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3327,Z6900,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z793 79),(R Z5138 u36 36),Z7755,(R u79 Z793 79)⟩,⟨Z2016,(R (R Z5811 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z6498,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z7028 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7051,(R u65 Z24 65)⟩,⟨Z935,(R (R Z5162 u38 38) u102 102),(R Z7816 u116 116),Z935⟩,⟨Z2090,Z5834,Z2090,Z2090⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z3847,Z7200,Z268⟩,⟨Z1254,(R (R Z5397 u86 86) u106 106),Z1254,Z1254⟩,⟨(R u76 Z2275 76),(R Z6011 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6700,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z512,Z4762,(R Z7350 u116 116),Z512⟩,⟨Z1496,(R Z5668 u36 36),Z1496,Z1496⟩,⟨Z2492,(R Z6159 u116 116),Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,Z4878,(R Z7651 u92 92),Z719⟩,⟨(R Z1786 u36 36),(R Z5766 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6312,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3455,(R Z6934 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7109 u92 92),(R u1 Z44 1)⟩,⟨Z1048,Z5186,Z1048,Z1048⟩,⟨Z2139,Z5856,Z2139,Z2139⟩,⟨Z2976,Z6580,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R Z7233 u92 92),(R u15 Z320 15)⟩,⟨(R u90 Z1322 90),(R (R Z5445 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2327,Z6035,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z6722 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4795 u86 86),(R Z7429 u92 92),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1530,Z5705,Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6194,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4897,(R (R Z7685 u92 92) u116 116),(R u79 Z742 79)⟩,⟨Z1846,(R Z5783 u36 36),Z1846,Z1846⟩,⟨(R u113 Z2745 113),Z6412,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3527,(R Z6977 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7133,(R u1 Z104 1)⟩,⟨Z1086,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1086,Z1086⟩,⟨Z2155,Z5915,Z2155,Z2155⟩,⟨(R u63 Z3019 63),Z6615,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4297 u86 86),Z7255,(R u88 Z382 88)⟩,⟨Z1364,Z5508,Z1364,Z1364⟩,⟨Z2358,Z6083,Z2358,Z2358⟩,⟨Z3208,(R Z6749 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R Z4842 u106 106),(R Z7487 u116 116),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5723 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6222 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),Z6884,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5099,Z7722,(R u15 Z761 15)⟩,⟨Z1912,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1912,Z1912⟩,⟨(R Z2801 u86 86),(R Z6459 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3579,Z6999,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3800,Z7169,(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R (R Z5377 u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,(R (R Z5982 u68 68) u92 92),Z2229,Z2229⟩,⟨Z3073,Z6667,Z3073,Z3073⟩⟩,⟨⟨Z459,(R (R Z4615 u38 38) u102 102),(R Z7290 u116 116),Z459⟩,⟨Z1447,(R Z5636 u106 106),Z1447,Z1447⟩,⟨(R Z2398 u102 102),Z6120,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,(R Z6782 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z697,(R (R Z4861 u36 36) u106 106),(R Z7631 u116 116),Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5749,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6264,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R Z6905 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5145,Z7759,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z5815 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6518,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,Z7032,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,Z7037,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5150 u36 36) u106 106),Z7765,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2039 40),(R Z5820 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2860,Z6526,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z7186,(R u65 Z232 65)⟩,⟨Z1181,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1181,Z1181⟩,⟨Z2240,(R Z5990 u68 68),Z2240,Z2240⟩,⟨Z3086,Z6675,Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4660 u106 106),Z7331,(R (R Z482 u12 12) u26 26)⟩,⟨Z1470,Z5648,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6132,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,(R Z6812 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z706,(R Z4867 u36 36),(R Z7637 u92 92),Z706⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z5754 u36 36) u38 38) u102 102) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6284 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7062,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5169,Z7839,(R u84 Z950 84)⟩,⟨Z2107,(R Z5839 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6556,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,Z3859,Z7218,Z284⟩,⟨(R u90 Z1262 90),(R Z5404 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u76 Z2286 76),(R (R Z6019 u68 68) u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3126 63),(R Z6707 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4767,Z7361,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1503,(R (R Z5677 u38 38) u102 102),Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6167,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6830 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4884 u106 106),(R Z7674 u92 92),(R u15 Z726 15)⟩,⟨Z1797,(R (R Z5771 u36 36) u106 106),Z1797,Z1797⟩,⟨(R u49 Z2712 49),Z6328,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3489,Z6942,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R (R Z7115 u92 92) u116 116),(R u65 Z69 65)⟩,⟨Z1069,Z5191,Z1069,Z1069⟩,⟨Z2144,Z5863,Z2144,Z2144⟩,⟨(R Z2989 u26 26),(R Z6591 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z3883,Z7238,(R u79 Z341 79)⟩,⟨(R u90 Z1333 90),(R Z5469 u36 36),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2342,(R Z6056 u92 92),Z2342,Z2342⟩,⟨Z3182,(R Z6729 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z618,(R (R Z4804 u38 38) u102 102),Z7440,Z618⟩,⟨(R u90 Z1539 90),(R (R Z5710 u36 36) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2532 113),Z6200,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R Z7694 u116 116),(R u79 Z747 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5788 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2768,Z6436,Z2768,Z2768⟩,⟨Z3538,Z6983,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7144,(R u65 Z130 65)⟩,⟨(R Z1097 u24 24),(R (R Z5363 u36 36) u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2204,(R Z5955 u68 68),Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6622,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4554 u36 36) u38 38) u102 102),Z7270,(R u1 Z415 1)⟩,⟨Z1383,(R Z5613 u36 36),Z1383,Z1383⟩,⟨(R Z2369 u38 38),(R Z6092 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3213,(R Z6755 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z676,(R Z4849 u36 36),Z7583,Z676⟩,⟨(R Z1630 u24 24),Z5729,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z6228,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5128 u36 36),(R Z7727 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1920 u102 102),(R (R Z5804 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R Z6475 u92 92),Z2806,Z2806⟩,⟨Z3587,Z7008,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,Z7042,(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R Z5155 u36 36),Z7775,(R Z887 u20 20)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5826,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u40 Z2873 40),Z6534,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7191,(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2245,(R Z5995 u68 68),Z2245,Z2245⟩,⟨Z3093,Z6687,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z486 76),(R Z4752 u86 86),(R Z7341 u92 92),(R u76 Z486 76)⟩,⟨Z1481,(R (R Z5654 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6140,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6817 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,(R (R Z4871 u38 38) u102 102),(R Z7641 u92 92),Z712⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5758 u36 36) u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6292,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,Z6915,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,Z7080,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5175 u106 106),(R Z7843 u116 116),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),Z6563,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3866,(R Z7224 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),(R Z5412 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z6024 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6712,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4788 u86 86),Z7393,(R u79 Z551 79)⟩,⟨Z1510,Z5693,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6176,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6835 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4888 u106 106),(R Z7678 u92 92),(R u15 Z730 15)⟩,⟨Z1808,(R Z5775 u36 36),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6342,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z6960,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7119,Z88⟩,⟨(R Z1074 u86 86),(R Z5323 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2148,Z5869,Z2148,Z2148⟩,⟨(R u90 Z2995 90),Z6596,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z349,(R (R Z4014 u38 38) u102 102),Z7244,Z349⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5479 u38 38) u102 102),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2347,Z6064,Z2347,Z2347⟩,⟨Z3197,(R Z6737 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4829 u38 38) u102 102),Z7451,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5715 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6210,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R Z6877 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5081 u86 86) u106 106),Z7701,(R u79 Z751 79)⟩,⟨Z1886,(R (R Z5792 u38 38) u102 102),Z1886,Z1886⟩,⟨(R Z2776 u38 38),Z6444,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,Z6988,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3769,Z7159,(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,(R Z5370 u86 86),Z1129,Z1129⟩,⟨Z2215,(R Z5962 u68 68),Z2215,Z2215⟩,⟨(R u127 Z3056 127),Z6628,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4589 u38 38) u102 102),Z7282,(R u65 Z440 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2377,Z6100,Z2377,Z2377⟩,⟨Z3217,(R Z6760 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z689,Z4853,Z7595,Z689⟩,⟨(R Z1655 u92 92),(R Z5734 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2574 113),Z6244,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5135,(R Z7731 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1978 40),(R (R Z5808 u38 38) u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2820 63),Z6494,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3596,(R Z7024 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7047,(R u65 Z20 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z5159 u38 38) u102 102),(R Z7794 u116 116),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2084,Z5831,Z2084,Z2084⟩,⟨(R u88 Z2900 88),Z6539,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z255,Z3842,Z7197,Z255⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5390 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6000 u68 68),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3109,Z6695,Z3109,Z3109⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z4759 u38 38) u102 102),Z7347,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1492,Z5662,Z1492,Z1492⟩,⟨(R u40 Z2465 40),Z6152,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3242 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z716,(R (R Z4875 u38 38) u102 102),(R Z7648 u92 92),Z716⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5763 u36 36),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2669 u20 20),Z6308,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,Z6928,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7106,(R u1 Z41 1)⟩,⟨Z1026,Z5180,(R Z7849 u116 116),Z1026⟩,⟨Z2135,(R Z5852 u106 106),Z2135,Z2135⟩,⟨Z2961,Z6568,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R Z7228 u92 92),(R u15 Z309 15)⟩,⟨(R u90 Z1319 90),(R Z5417 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4792 u86 86) u106 106),(R Z7423 u92 92),(R u76 Z595 76)⟩,⟨Z1520,Z5702,Z1520,Z1520⟩,⟨(R u49 Z2524 49),Z6190,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6839 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4893,(R (R Z7682 u92 92) u116 116),(R u15 Z735 15)⟩,⟨Z1814,(R Z5780 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z6406,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,(R Z6972 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,Z7127,(R u1 Z92 1)⟩,⟨Z1083,(R Z5348 u86 86),Z1083,Z1083⟩,⟨Z2152,Z5882,Z2152,Z2152⟩,⟨(R u90 Z3009 90),Z6607,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u40 Z366 40),Z4047,Z7251,(R u40 Z366 40)⟩,⟨Z1343,Z5505,Z1343,Z1343⟩,⟨Z2352,Z6072,Z2352,Z2352⟩,⟨Z3201,(R (R Z6745 u68 68) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4837,(R Z7483 u116 116),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5719 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6218,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5087 u86 86),Z7710,(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,(R Z6452 u92 92),Z2781,Z2781⟩,⟨Z3561,Z6995,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z194,Z3794,Z7166,Z194⟩,⟨(R Z1154 u24 24),(R (R Z5374 u36 36) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,(R Z5970 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4606 u38 38) u102 102),(R Z7287 u116 116),(R u65 Z449 65)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5626,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6106,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3221,(R (R Z6767 u68 68) u92 92),Z3221,Z3221⟩⟩,⟨⟨Z694,Z4858,Z7621,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2593 u116 116),Z6255,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3328,Z6901,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5139 u38 38) u102 102),(R Z7756 u116 116),(R u79 Z794 79)⟩,⟨Z2019,(R (R Z5812 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6502,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z7029,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7052,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z5163 u38 38) u102 102),Z7833,(R Z940 u20 20)⟩,⟨Z2095,Z5835,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3848,Z7201,(R Z269 u38 38)⟩,⟨(R Z1256 u26 26),(R (R Z5398 u86 86) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2276,(R Z6012 u68 68),Z2276,Z2276⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6702 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4763,Z7351,(R u15 Z524 15)⟩,⟨Z1497,(R Z5670 u36 36),Z1497,Z1497⟩,⟨Z2493,(R Z6160 u116 116),Z2493,Z2493⟩,⟨(R u127 Z3250 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,Z4879,(R Z7655 u92 92),Z720⟩,⟨(R Z1787 u36 36),(R Z5767 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6314,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3456,Z6935,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R Z7110 u92 92),(R u1 Z45 1)⟩,⟨Z1049,Z5187,Z1049,Z1049⟩,⟨Z2140,Z5857,Z2140,Z2140⟩,⟨Z2977,Z6584,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R Z7234 u92 92),(R u79 Z328 79)⟩,⟨(R u90 Z1323 90),Z5451,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2329,Z6036,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6725 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4796 u86 86),(R Z7430 u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u90 Z1532 90),Z5706,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2528 113),Z6195,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6846 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4898,(R (R Z7686 u92 92) u116 116),(R u79 Z743 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5784 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2750,Z6414,Z2750,Z2750⟩,⟨Z3528,(R (R Z6979 u92 92) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7134 u116 116),(R u65 Z126 65)⟩,⟨Z1093,(R (R Z5356 u86 86) u106 106),Z1093,Z1093⟩,⟨Z2156,Z5922,Z2156,Z2156⟩,⟨(R u63 Z3023 63),Z6616,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4305 u86 86),Z7256,(R u88 Z393 88)⟩,⟨Z1366,Z5593,Z1366,Z1366⟩,⟨Z2360,Z6084,Z2360,Z2360⟩,⟨Z3209,(R Z6751 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),Z4845,Z7488,(R u79 Z659 79)⟩,⟨Z1606,(R (R Z5724 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z6223 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),Z6885,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5118 u38 38) u102 102),Z7723,(R u15 Z762 15)⟩,⟨Z1913,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1913,Z1913⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6460 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3581,Z7000,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3810,(R Z7170 u116 116),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),(R (R Z5378 u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2235,(R (R Z5984 u68 68) u92 92),Z2235,Z2235⟩,⟨Z3079,Z6668,Z3079,Z3079⟩⟩,⟨⟨Z466,(R (R Z4616 u38 38) u102 102),(R Z7291 u116 116),Z466⟩,⟨Z1452,Z5638,Z1452,Z1452⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6124 u92 92),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3225,(R Z6791 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z702,(R Z4863 u36 36),Z7632,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,Z6906,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5146,Z7761,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z5816 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),Z6520,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,Z7033,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33399 ok33399)
