import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 1080977173152120896) (lf 4362346521) (lf 4362346521)) (node (lf 14027366541) (lf 936857586962661446) (lf 14027366541) (lf 14027366541)) (node (lf 7986667575) (lf 882796790993518630) (lf 7986667575) (lf 7986667575))) (node (node (lf 79174032212100) (lf 100065222246416) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064422538) (lf 118760074706952) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1531287650685304852) (lf 7305541231908302716936) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105567) (lf 936849882931986480) (lf 2105567) (lf 2105567))) (node (node (lf 114908697059469) (lf 1080959578549895196) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279136281) (lf 81370840555540) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553096568988) (lf 846751503984590856) (lf 138553096568988) (lf 138553096568988)) (node (lf 3522847) (lf 9002893914660080746552) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 1080981569990737966) (lf 6107144219) (lf 6107144219)) (node (lf 141300197728441) (lf 12818677808) (lf 141300197728441) (lf 141300197728441)) (node (lf 1126030764498567338) (lf 909804097522712588) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408215) (lf 108858899759174) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 963886874932985940) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 1004418179181199434) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554777) (lf 972885282792177702) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11476885643) (lf 1080977169930895376) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 1004393985764278284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771093) (lf 6789149491433807593480) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658034785) (lf 107759119401008) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570453523) (lf 927827291588378652) (lf 5570453523) (lf 5570453523)) (node (lf 33539064422427) (lf 122610043371558) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 909801898499457032) (lf 942181) (lf 942181)) (node (lf 3309873) (lf 7453367414664683094076) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 117660227125306) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704818693) (lf 860290895269298232) (lf 5704818693) (lf 5704818693)) (node (lf 16040714415) (lf 846758097833033748) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 134148204101736) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1220741) (lf 131954483052598) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 107764958093380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16174948497) (lf 114356457824336) (lf 16174948497) (lf 16174948497)) (node (lf 8389615675) (lf 9002812842170206535722) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940485) (lf 954855485616750616) (lf 9731940485) (lf 9731940485)) (node (lf 102816619585683) (lf 909832137485139980) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 765686710423339016) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 14496366640) (lf 3285391) (lf 3285391))) (node (node (lf 10182981044251920580612) (lf 136350717116456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 1004413778987139114) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9002677717688710758412) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 1098997068951617596) (lf 3375425) (lf 3375425))) (node (node (lf 12684861589) (lf 16107814990) (lf 12684861589) (lf 12684861589)) (node (lf 1035945575395639430) (lf 118760075132988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 1135024762163740707) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 860288693024784392) (lf 11342766217) (lf 11342766217)) (node (lf 133604958691475) (lf 134154915053663) (lf 133604958691475) (lf 133604958691475)) (node (lf 14020102025499227619388) (lf 7674755355251759988778) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892706443) (lf 864791188308672536) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 1098955282677751820) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002650) (lf 801715507442368520) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277077) (lf 9002920932959310135346) (lf 3277077) (lf 3277077))) (node (node (lf 12282159251) (lf 113261375242286) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 105015306240048) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 828739304229896204) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 936856481880997956) (lf 3244363) (lf 3244363))) (node (node (lf 1269911) (lf 16644964472) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 945863680263340100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905641320661) (lf 9002902902068126203924) (lf 136905641320661) (lf 136905641320661)) (lf 3408255)))) (node (node (node (node (lf 548869) (lf 11677319203) (lf 548869) (lf 548869)) (node (lf 6510092321) (lf 131954281021504) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 122610043633734) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 91266444820518) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 116557896908816) (lf 1138699) (lf 1138699)) (node (lf 1548429) (lf 74773770788872) (lf 1548429) (lf 1548429)) (node (lf 134704738771155) (lf 6272559592575707807752) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056415) (lf 101162317971504) (lf 2056415) (lf 2056415))) (node (node (lf 114909770817677) (lf 105563585773596) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279021593) (lf 1098959680724262932) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 7674728314962298044424) (lf 778327) (lf 778327)) (node (lf 3424553) (lf 972888582535069752) (lf 3424553) (lf 3424553))) (node (node (lf 85232590957988797898440714) (lf 102266795671606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1153027620231151776) (lf 882810542271004722) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 200119438647396) (lf 76973062553612) (lf 200119438647396) (lf 200119438647396)) (node (lf 3359067) (lf 111057923014730) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 1117009263874277460) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125297806) (lf 111063493050442) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956283577) (lf 945847188192903206) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1155085) (lf 1080983767000760336) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 122604942131212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 7453232278088559411208) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249050865) (lf 118760543928368) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161191059) (lf 131951865102364) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 1098969576328912934) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 945830695518486536) (lf 1892581) (lf 1892581)) (node (lf 3326259) (lf 882808888037507132) (lf 3326259) (lf 3326259))) (node (node (lf 33537050976269) (lf 136351925076026) (lf 33537050976269) (lf 33537050976269)) (node (lf 5839118407) (lf 1004413779926663224) (lf 5839118407) (lf 5839118407)) (node (lf 16175186128) (lf 118757188304916) (lf 16175186128) (lf 16175186128)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 954876383787122766) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 860264503768612872) (lf 31339370061863) (lf 31339370061863)) (node (lf 63228026200147) (lf 122610043732050) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980599003) (lf 828755796904312874) (lf 16980599003) (lf 16980599003))) (node (node (lf 1155205) (lf 1135002771930857496) (lf 1155205) (lf 1155205)) (node (lf 102266796662930) (lf 945832893937762316) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798002144061571222) (lf 882780298319101960) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 134148204068912) (lf 3211529) (lf 3211529))) (node (node (lf 85771907383428) (lf 9150404808059149271080) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311901) (lf 945860936517435434) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 7453250294686092181516) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 7453376426261984362564) (lf 3547567) (lf 3547567))) (node (node (lf 778273) (lf 14227865684) (lf 778273) (lf 778273)) (node (lf 4765294601) (lf 122608163815484) (lf 4765294601) (lf 4765294601)) (node (lf 16846315699) (lf 7674692292762348781588) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 22541129293831) (lf 131951059206160) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400875) (lf 1004410478170505224) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 14966161512) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249050869) (lf 936842187961401386) (lf 17249050869) (lf 17249050869))) (node (node (lf 1187857) (lf 131954280759320) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 860290892853379092) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846119123) (lf 7305739390291907379208) (lf 16846119123) (lf 16846119123)) (node (lf 3408153) (lf 7231970454783723536440) (lf 3408153) (lf 3408153))) (node (node (lf 14429905047) (lf 16107552814) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 107758515421232) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 7674692288364302270476) (lf 8121032745) (lf 8121032745)) (node (lf 3440975) (lf 118760409989188) (lf 3440975) (lf 3440975))) (node (node (lf 1237135) (lf 1080969475899523126) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 107764958167108) (lf 13893197963) (lf 13893197963)) (node (lf 136905641205973) (lf 972892978165727252) (lf 136905641205973) (lf 136905641205973)) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 878304193596047406) (lf 1106053) (lf 1106053)) (node (lf 105563922071696) (lf 954876377143345230) (lf 105563922071696) (lf 105563922071696)) (node (lf 100948774286038799349235726) (lf 108858899685446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 9002812839971183280166) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885804043) (lf 136349106503696) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060971) (lf 122604674187272) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 7231790284410349322248) (lf 14295916693) (lf 14295916693)) (node (lf 2023615) (lf 945859281344233520) (lf 2023615) (lf 2023615))) (node (node (lf 936836693155233932) (lf 10469769244) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136901614297257) (lf 1004403883113906214) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 882780301003620360) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 9002947957855609290808) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 117659958689846) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 936846585403932722) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 747678908983590932) (lf 16175194347) (lf 16175194347)) (node (lf 3539291) (lf 1098997070293794896) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 1966147) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 1117010363385905238) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223439) (lf 1099000918181838922) (lf 6510223439) (lf 6510223439)) (node (lf 1153058410315284664) (lf 1098969576328986662) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206973497100812292) (lf 783712100156669976) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416572945) (lf 846753702135431180) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 747672311913824264) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952513) (lf 118760812396592) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 860288695306485802) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 74774039298056) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 972886383780216892) (lf 3522871) (lf 3522871))) (node (node (lf 10478020865789331144716) (lf 117660629778496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217821735768159698950) (lf 105015709368376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990771) (lf 7231952420594004721684) (lf 1990771) (lf 1990771)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 131955221356622) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 666607518017028104) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222141603906) (lf 1098993765584724050) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 7453367404769078444074) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 13825064984) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 122610043158540) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354006221012) (lf 945830694041813000) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260685) (lf 846774593460338738) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 9150449844055423057960) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 122610043404330) (lf 12685107357) (lf 12685107357)) (node (lf 1876165) (lf 118756651433996) (lf 1876165) (lf 1876165)) (node (lf 3260741) (lf 891820485607211076) (lf 3260741) (lf 3260741))) (node (node (lf 188431) (lf 16107880534) (lf 188431) (lf 188431)) (node (lf 7047094341) (lf 891820484734795844) (lf 7047094341) (lf 7047094341)) (node (lf 68727597867123) (lf 7305793440084505690132) (lf 68727597867123) (lf 68727597867123)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 9150287701274697891856) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 909832137216704520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 134153237332076) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056863) (lf 882803388063301680) (lf 1056863) (lf 1056863))) (node (node (lf 18143082815497) (lf 981901273039798296) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 1004411578487455764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 828737105475076104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 846777891995222072) (lf 3391773) (lf 3391773))) (node (node (lf 31337759285257) (lf 7084369475098456277038) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 122609103093808) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 7674728317161321299980) (lf 8255283307) (lf 8255283307)) (node (lf 3260753) (lf 1098986069003403332) (lf 3260753) (lf 3260753))) (node (node (lf 1826959) (lf 1080981570527608886) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 107759388057668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982863572) (lf 81371109064724) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 286744)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 1384581) (lf 131955220545614) (lf 1384581) (lf 1384581)) (node (lf 131405666967751) (lf 936859785985917002) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077753) (lf 828753597881057318) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 864770299735310352) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 860268902083624972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449557) (lf 666607518889443336) (lf 16443449557) (lf 16443449557)) (node (lf 2105473) (lf 909834881834975280) (lf 2105473) (lf 2105473))) (node (node (lf 1543675923) (lf 1080963976596471836) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475176) (lf 1004411579695415334) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450596896) (lf 972886380290555912) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3506479) (lf 101162318364728) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 136351656640566) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 97863514972210) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 7231889370199221420052) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 1098993765584797778) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 136355548954720) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513262256791076880) (lf 122610043715664) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153058410180837560) (lf 909820588183650346) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731940491) (lf 131951864545304) (lf 9731940491) (lf 9731940491)) (node (lf 1369129474381381648) (lf 1004410478438940684) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 135804250415315) (lf 6789167505832317108232) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195139) (lf 114356189265968) (lf 3195139) (lf 3195139))) (node (node (lf 15944596496403) (lf 116559507521576) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029098) (lf 1004410480452206634) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 6789068428839538032652) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 936852083566051388) (lf 3440955) (lf 3440955))) (node (node (lf 12684861595) (lf 136352327729216) (lf 12684861595) (lf 12684861595)) (node (lf 127008023044231) (lf 1004410481660166204) (lf 127008023044231) (lf 127008023044231)) (node (lf 7718199347) (lf 7748461254658811691028) (lf 7718199347) (lf 7718199347)) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1135023662652096547) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 1004393985495842824) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 14497079404) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 882798992701292586) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 786456) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 105012756578316) (lf 65424767508519) (lf 65424767508519)) (node (lf 16644776148) (lf 1098953083654111240) (lf 16644776148) (lf 16644776148)) (node (lf 3457297) (lf 882803390747803698) (lf 3457297) (lf 3457297))) (node (node (lf 1677910023) (lf 1135039058768003112) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472861) (lf 93465736896554) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719)) (node (lf 3211591) (lf 909834884116725828) (lf 3211591) (lf 3211591))) (node (node (lf 1319063) (lf 136354072559706) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 1004413780731969604) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 882786897804951572) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 756683908678221840) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 936823495659749384) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 630578717843881992) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138689183988937637950) (lf 1098976173398310960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44533509398537) (lf 138554572242968) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 118760074805268) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794205) (lf 7674692286165279014920) (lf 1794205) (lf 1794205)) (node (lf 3359007) (lf 7748515317645549535288) (lf 3359007) (lf 3359007))) (node (node (lf 10330428900450345598984) (lf 1080969475362652206) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 115461539381296) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 882782500026875916) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 972891882009526342) (lf 3227987) (lf 3227987))) (node (node (lf 2214830097) (lf 864793389479493690) (lf 2214830097) (lf 2214830097)) (node (lf 1663173) (lf 1099000917779185732) (lf 1663173) (lf 1663173)) (node (lf 8121147495) (lf 765703203097755686) (lf 8121147495) (lf 8121147495)) (lf 13087014936))))) (node (node (node (node (node (lf 90117) (lf 11274616867) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 1080980471687053376) (lf 6509830169) (lf 6509830169)) (node (lf 1712269) (lf 936857580520210502) (lf 1712269) (lf 1712269)) (node (lf 16712130803) (lf 936839987327270950) (lf 16712130803) (lf 16712130803))) (node (node (lf 92368171745412) (lf 102264245534736) (lf 92368171745412) (lf 92368171745412)) (node (lf 1548459) (lf 118756383383560) (lf 1548459) (lf 1548459)) (node (lf 1531287650685190164) (lf 972854494452875272) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105535) (lf 945857082320945200) (lf 2105535) (lf 2105535))) (node (node (lf 114908697059465) (lf 9150368772665060474908) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953443865) (lf 122605479460884) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 9002857859474782650376) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7674737348549831868472) (lf 3162407) (lf 3162407))) (node (node (lf 6107127827) (lf 1080983769014026286) (lf 6107127827) (lf 6107127827)) (node (lf 869299194305118368) (lf 134153237332016) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 200118431989860) (lf 972891878117212172) (lf 200118431989860) (lf 200118431989860)) (node (lf 3424599) (lf 1098987168515031110) (lf 3424599) (lf 3424599)))) (node (node (node (lf 873778601320824964) (lf 13825065027) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 56628540203047) (lf 1080981572540874836) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 118760813355082) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554745) (lf 882796793409601574) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624369291) (lf 9150512881256066826256) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 860280996711710732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416773) (lf 6936723444023752441864) (lf 16443416773) (lf 16443416773)) (node (lf 8658034753) (lf 107759387836464) (lf 8658034753) (lf 8658034753))) (node (node (lf 10134659219) (lf 9150512887853136592924) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 91266445205542) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 9002920909869565952008) (lf 876647) (lf 876647)) (node (lf 3326257) (lf 7674728343549600366652) (lf 3326257) (lf 3326257))) (node (node (lf 33537051025429) (lf 119859250413626) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940565910645915652) (lf 882810542673657912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 882786895388868628) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 927848738104918074) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999046) (lf 14497079391) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131955422773392) (lf 1098992666073096272) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255135803) (lf 7231952432688632627242) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 1116985074618007576) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 909804096918732812) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 801715503818473480) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 14496399408) (lf 3293443) (lf 3293443))) (node (node (lf 10182981046450943836164) (lf 138549740404776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 936853737262678058) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 747674507178983436) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 103361341620284) (lf 3440961) (lf 3440961))) (node (node (lf 6936696433977169445004) (lf 136353267253326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 118759873044540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 7231970434992514236436) (lf 16577880275) (lf 16577880275)) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 1135026961187029027) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 860290892048072712) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361377491) (lf 134155385634932) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227553852) (lf 972888581595545642) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11745222791) (lf 954863182198259736) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 1099000914021089292) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844702937114) (lf 9002812823478508863496) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293461) (lf 9002947954557074407474) (lf 3293461) (lf 3293461))) (node (node (lf 14429642899) (lf 116559910174766) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 105015708942384) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 828739304498331660) (lf 16577781927) (lf 16577781927)) (node (lf 3260747) (lf 972892981386952772) (lf 3260747) (lf 3260747))) (node (node (lf 1269903) (lf 16913399932) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1004418178778546244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104664576213) (lf 9002920916466635718676) (lf 139104664576213) (lf 139104664576213)) (lf 3506559)))) (node (node (node (node (lf 90119) (lf 11677491246) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 1135012667535917120) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 108864469794886) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 91266713255974) (lf 16577880279) (lf 16577880279))) (node (node (lf 1006739467) (lf 117657408552976) (lf 1006739467) (lf 1006739467)) (node (lf 12617859212) (lf 122604674154504) (lf 12617859212) (lf 12617859212)) (node (lf 119311307530389) (lf 666607514862911496) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056383) (lf 1098979471933243440) (lf 2056383) (lf 2056383))) (node (node (lf 114909770817673) (lf 113260167282716) (lf 114909770817673) (lf 114909770817673)) (node (lf 11511308769138242404392) (lf 105014500917286) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778319) (lf 7748515291257270468616) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 7748569360841078079544) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 105565330604086) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 1004410480989077554) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 1098955282677858316) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 1098989367538286666) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 14631329882) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1135039061720793172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 111057654505546) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641107641) (lf 118758396723238) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15944059559947) (lf 131951059795984) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416622121) (lf 1004400582834143244) (lf 35737416622121) (lf 35737416622121)) (node (lf 9002984002601856041108) (lf 7674593206973476683784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249050817) (lf 108858631045168) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013723795) (lf 1134992876326617116) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 1099000915765919782) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 9002956938666584981512) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 882808888305942588) (lf 3359031) (lf 3359031))) (node (node (lf 10477894764999764770828) (lf 138550948364346) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6912860231) (lf 118760075100216) (lf 6912860231) (lf 6912860231)) (node (lf 140753663541456) (lf 81370840170516) (lf 140753663541456) (lf 140753663541456)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 963883583041880142) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 630578720997998600) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033483997203) (lf 115455701016658) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980598971) (lf 7231970447087142141994) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286285) (lf 12214255640) (lf 1286285) (lf 1286285)) (node (lf 133053390700723) (lf 1004418175020449804) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798002144061472918) (lf 891787497708060680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 134148204101680) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 1080966176425066536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 1004418177033715754) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 828739301008605196) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821))) (node (node (lf 221207) (lf 16107864148) (lf 221207) (lf 221207)) (node (lf 7047094343) (lf 105015977803836) (lf 7047094343) (lf 7047094343)) (node (lf 16309182643) (lf 846758100785922068) (lf 16309182643) (lf 16309182643)) (lf 3342709))) (node (node (node (lf 22541666164743) (lf 85771570872336) (lf 22541666164743) (lf 22541666164743)) (node (lf 58827831894059) (lf 891817738707189768) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056162730178) (lf 134153237332072) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17249050813) (lf 118758665158698) (lf 17249050813) (lf 17249050813))) (node (node (lf 26939175854093) (lf 1116998268757737496) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010591510958326464662) (lf 882810540257738772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569883) (lf 7453313342881852227592) (lf 14698569883) (lf 14698569883)) (node (lf 3424537) (lf 7305757431078695960632) (lf 3424537) (lf 3424537))) (node (node (lf 963870385950048390) (lf 136351119769646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 122608700391472) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 846753702739410956) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457359) (lf 118760410021956) (lf 3457359) (lf 3457359))) (node (node (lf 1564823) (lf 9150449851752004452406) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 107759119622212) (lf 14698504331) (lf 14698504331)) (node (lf 139104664461525) (lf 945837292588253204) (lf 139104664461525) (lf 139104664461525)) (lf 13087408144)))) (node (node (node (node (lf 1138821) (lf 12214255651) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 1080980472626577486) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 122608834936902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 7231952430489609371686) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033385995) (lf 138548129792016) (lf 5033385995) (lf 5033385995)) (node (lf 26941189316623) (lf 1098983321566609416) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319301) (lf 7305577260705321746440) (lf 134704470319301) (lf 134704470319301)) (node (lf 1958111) (lf 103361072824368) (lf 1958111) (lf 1958111))) (node (node (lf 936836693155233928) (lf 16107405340) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136902151184553) (lf 860290894061338662) (lf 136902151184553) (lf 136902151184553)) (node (lf 1585337444088922192) (lf 9002893888271801679880) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3326251) (lf 9002956965054864048184) (lf 3326251) (lf 3326251))) (node (node (lf 12550627475) (lf 119858981978166) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 118760075051058) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 9002758786880050085908) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 114356457898064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 1966275) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 1135024762163822678) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 945870277333106768) (lf 5436465169) (lf 5436465169)) (node (lf 9445854497302812229816) (lf 1098969576329019430) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1206980094371930122) (lf 10469212184) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11215908654132681310224) (lf 1004406080392364044) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856248672278) (lf 747672312182259720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1157563659344281792) (lf 111057654333488) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14161436819) (lf 102265856147496) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 860290894329774122) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1098953083654569992) (lf 1990887) (lf 1990887)) (node (lf 3309881) (lf 891816087292264508) (lf 3309881) (lf 3309881))) (node (node (lf 10478020867438799912972) (lf 119859653066816) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127008023109831) (lf 1098983324787834936) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679251) (lf 7305739396888977145876) (lf 7852679251) (lf 7852679251)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 116561319559252) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 1004384089891045384) (lf 57727112241161) (lf 57727112241161)) (node (lf 102157552558725185994768402) (lf 14497079400) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250171) (lf 7674728333653995716650) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 14227767320) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 105012756545548) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 118756382998536) (lf 14564376788) (lf 14564376788)) (node (lf 3293453) (lf 9002857882564526833714) (lf 3293453) (lf 3293453))) (node (node (lf 116558702747780) (lf 1080980470076440616) (lf 116558702747780) (lf 116558702747780)) (node (lf 16980091067) (lf 105014769811498) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 76972793659404) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 9002902928456405270596) (lf 3293509) (lf 3293509))) (node (node (lf 778263) (lf 138552827412566) (lf 778263) (lf 778263)) (node (lf 5436383241) (lf 1004411581708681284) (lf 5436383241) (lf 5436383241)) (node (lf 68727597867109) (lf 7453367392674450538516) (lf 68727597867109) (lf 68727597867109)) (lf 3449251))) (node (node (node (lf 1677860873) (lf 9297861653864642740240) (lf 1677860873) (lf 1677860873)) (node (lf 12550791339) (lf 909801897895477256) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 134148204101727) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007735) (lf 936846584397054000) (lf 1007735) (lf 1007735))) (node (node (lf 26939175837705) (lf 116554675683352) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 909808494965243924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794261) (lf 7231970428395444469768) (lf 1794261) (lf 1794261)) (node (lf 3440925) (lf 846777892263657528) (lf 3440925) (lf 3440925))) (node (node (lf 10330320810210796666888) (lf 819750796135940142) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222010417) (lf 114362027737136) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742795) (lf 7748515293456293724172) (lf 7315742795) (lf 7315742795)) (node (lf 3293521) (lf 1098986069003436100) (lf 3293521) (lf 3293521))) (node (node (lf 8191210140627507527822) (lf 131953609932854) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027415749) (lf 122608700719172) (lf 14027415749) (lf 14027415749)) (node (lf 1117027414004498644) (lf 1098959680724336660) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 548888)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (node (lf 1876137) (lf 1117024662808625230) (lf 1876137) (lf 1876137)) (node (lf 114912858267791) (lf 936859779543466058) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926621024313) (lf 7231970444888118886438) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11476770955) (lf 1080969473349386256) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 666609717040283660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564368533) (lf 9002677715489687502856) (lf 14564368533) (lf 14564368533)) (node (lf 8658067577) (lf 936856480001851440) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422724115) (lf 837755299040804892) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261800) (lf 909818390569893926) (lf 136352328261800) (lf 136352328261800)) (node (lf 12987084341976450596896) (lf 891787499989942280) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178801) (lf 1098979471933636664) (lf 3178801) (lf 3178801))) (node (node (lf 14698373275) (lf 138550679928886) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 122607492726834) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 9002776801278559600660) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 14496399464) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 138554572243040) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948559) (lf 114362027933776) (lf 16174948559) (lf 16174948559)) (node (lf 8389615731) (lf 945849385739485226) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537246859) (lf 11274616856) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 891817738975625228) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 7231889363602151653384) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 1098992666072973360) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496389) (lf 117659019165736) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029082) (lf 891817740988891178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 6936642381429482881036) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 945859282820808764) (lf 3506491) (lf 3506491))) (node (node (lf 10805813397) (lf 138551351017536) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575865442498) (lf 1004413780195098684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577896691) (lf 972878684514353172) (lf 16577896691) (lf 16577896691)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 981902379597906006) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 1004396184519131144) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 14496399455) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 7453376411968333201450) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745239183) (lf 1966104) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 76973062479884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 6936777487219280986120) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 9002893911361545863218) (lf 3490065) (lf 3490065))) (node (node (lf 3691192343) (lf 100067235512366) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 1098983323848310826) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 7305739392490930634764) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 9002920942854914785348) (lf 3227975) (lf 3227975))) (node (node (lf 1319055) (lf 1966176) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 936856481008582724) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724918087124272316500) (lf 882786898073387028) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1080956279209656336) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 1004417075240370184) (lf 15772115115) (lf 15772115115)) (node (lf 64327135158293) (lf 6789032397843495747592) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105595) (lf 846777889042399280) (lf 2105595) (lf 2105595))) (node (node (lf 82209907356971112272592904) (lf 92369446043676) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023607) (lf 118757188689940) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072789) (lf 7748479262460251439112) (lf 2072789) (lf 2072789)) (node (lf 3408159) (lf 972885284000137272) (lf 3408159) (lf 3408159))) (node (node (lf 10330428900450345582600) (lf 927837187193028654) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 96718788228421268288176160) (lf 122609640030256) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943787) (lf 9002893890470824935436) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 936857581124190278) (lf 3277139) (lf 3277139))) (node (node (lf 4362346525) (lf 131953878368314) (lf 4362346525) (lf 4362346525)) (node (lf 13624713357) (lf 909835989198389318) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 801731996492890150) (lf 8121147479) (lf 8121147479)) (lf 16107724824))))) (node (node (node (node (node (lf 155653) (lf 11274838056) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 1080981571198697536) (lf 4362346513) (lf 4362346513)) (node (lf 1613965) (lf 1004417079401119814) (lf 1613965) (lf 1613965)) (node (lf 16712130791) (lf 945847186716229670) (lf 16712130791) (lf 16712130791))) (node (node (lf 92368641532038) (lf 105562780467216) (lf 92368641532038) (lf 92368641532038)) (node (lf 1400973) (lf 122610043125768) (lf 1400973) (lf 1400973)) (node (lf 14564368595) (lf 630578721601978376) (lf 14564368595) (lf 14564368595)) (node (lf 2056439) (lf 118759604289584) (lf 2056439) (lf 2056439))) (node (node (lf 88520417976457) (lf 100066027552796) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023593) (lf 81371108990996) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 7305793433487435923464) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 972886383511781432) (lf 3211559) (lf 3211559))) (node (node (lf 6107127819) (lf 131953073061934) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231151800) (lf 134148203995184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 200119438647402) (lf 9002956940865608237068) (lf 200119438647402) (lf 200119438647402)) (node (lf 3473751) (lf 1098987168515063878) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 13826023502) (lf 1089541) (lf 1089541)) (node (lf 56628003266567) (lf 981901273442500692) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297862) (lf 118760812568650) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775325369) (lf 882796793678037030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13624500363) (lf 1080980468465827856) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1004396184787566604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295802005) (lf 7231871349203642138632) (lf 14295802005) (lf 14295802005)) (node (lf 8657838145) (lf 1098986069003108400) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403094675) (lf 954848889352650780) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 122606687420454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 972891877848776712) (lf 942187) (lf 942187)) (node (lf 3162419) (lf 7748515319844572790844) (lf 3162419) (lf 3162419))) (node (node (lf 33537051025421) (lf 12483035194) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276495052932) (lf 882806688410271800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140753663541456) (lf 936830091722620948) (lf 140753663541456) (lf 140753663541456)) (lf 3309923))) (node (node (node (lf 1613957) (lf 107214866743354) (lf 1613957) (lf 1613957)) (node (lf 1035927981531652230) (lf 14966128703) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 118761350226002) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 7453313361573549899818) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537279629) (lf 11677319192) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 1004413776973873164) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 828737101985349640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 134154915053616) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 7084369471799921393704) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723839311931) (lf 936842187357421610) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 6789149493632830849036) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 1098981670956892220) (lf 3506497) (lf 3506497))) (node (node (lf 270363) (lf 138552290541646) (lf 270363) (lf 270363)) (node (lf 5436399685) (lf 103361072848956) (lf 5436399685) (lf 5436399685)) (node (lf 16577880243) (lf 7305757411287486660628) (lf 16577880243) (lf 16577880243)) (lf 3228021))) (node (node (node (lf 1122313) (lf 9663873040) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 882810539452432392) (lf 12416524425) (lf 12416524425)) (node (lf 120410953375891) (lf 12818677864) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599029) (lf 909820590197129258) (lf 16980599029) (lf 16980599029))) (node (node (lf 13892706439) (lf 1116992771199516696) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 860280997248581652) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 6936804508817045258248) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326229) (lf 1098976173398753330) (lf 3326229) (lf 3326229))) (node (node (lf 12282159239) (lf 117659421818926) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 105015977410608) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 7231970430594467725324) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 945863680867319876) (lf 3293515) (lf 3293515))) (node (node (lf 1564827) (lf 138555109113976) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 118760409915460) (lf 14698537163) (lf 14698537163)) (node (lf 139104933028069) (lf 972891878654083092) (lf 139104933028069) (lf 139104933028069)) (lf 1597475)))) (node (node (node (node (lf 155659) (lf 13087653934) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 1117024661869101120) (lf 12953329821) (lf 12953329821)) (node (lf 61028197556295) (lf 108858631249990) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 1098969576328527910) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 9664462864) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 105012488142856) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 6789068426640514777096) (lf 14295916741) (lf 14295916741)) (node (lf 2023663) (lf 882808885621522480) (lf 2023663) (lf 2023663))) (node (node (lf 720655664502898824) (lf 116558702215196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115288719529) (lf 1004400584578973734) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 972885280778911752) (lf 1827035) (lf 1827035)) (node (lf 3195179) (lf 972891881070002232) (lf 3195179) (lf 3195179))) (node (node (lf 10537361547) (lf 113261912113206) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 1004411580500721714) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 747678905225494548) (lf 7449927727) (lf 7449927727)) (node (lf 3440987) (lf 118761215295568) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 1597536) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 981902372954128470) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 111057922941002) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956054201) (lf 1098997067475222566) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944059559941) (lf 1117024658647875600) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189333009) (lf 860288693293219852) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 7748380183268449107976) (lf 1761367) (lf 1761367)) (node (lf 17249018097) (lf 108858899480624) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 95668786282536) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 105014769352746) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 118756383457288) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 9002893916859104002108) (lf 3424567) (lf 3424567))) (node (node (lf 10478020867438799962132) (lf 113262583201856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5839052807) (lf 122610043519032) (lf 5839052807) (lf 5839052807)) (node (lf 140753663541456) (lf 1098959680723877908) (lf 140753663541456) (lf 140753663541456)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 981897981551394894) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 1004379691844468744) (lf 57727649128487) (lf 57727649128487)) (node (lf 63228026216531) (lf 122609640210514) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 846770195413827626) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 12482723864) (lf 1171471) (lf 1171471)) (node (lf 133053122240658) (lf 118760074739724) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798001593970114710) (lf 909801896485978120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 828760194950823986) (lf 3195149) (lf 3195149))) (node (node (lf 116558702747794) (lf 7822284270745919422504) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115557187741) (lf 118760074985514) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 846753699786522636) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 972886384317087812) (lf 3195205) (lf 3195205))) (node (node (lf 221199) (lf 136353669906516) (lf 221199) (lf 221199)) (node (lf 5436399625) (lf 1098983325056270396) (lf 5436399625) (lf 5436399625)) (node (lf 9224480056519836713138) (lf 846758101054357524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619))) (node (node (node (lf 1677795335) (lf 6862891436130552741904) (lf 1677795335) (lf 1677795335)) (node (lf 10994520702000933650442) (lf 891787499385962504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043744303020015894674) (lf 134148204068959) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549821) (lf 1098997067743658026) (lf 16980549821) (lf 16980549821))) (node (node (lf 26939175854089) (lf 1135012667535654936) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 882786897200971796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698504347) (lf 972878683709046792) (lf 14698504347) (lf 14698504347)) (node (lf 3490073) (lf 7674692312553558081592) (lf 3490073) (lf 3490073))) (node (node (lf 31337759301653) (lf 138550143057966) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564855) (lf 108864469516336) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 9002857861673805905932) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 1098997069488488516) (lf 3490127) (lf 3490127))) (node (node (lf 1826967) (lf 954863183003811894) (lf 1826967) (lf 1826967)) (node (lf 15772246155) (lf 122608700686404) (lf 15772246155) (lf 15772246155)) (node (lf 9298276040563618513108) (lf 118757188763668) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878301992559493136)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 963883576398102606) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 1098987168514957382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150697582724241866934) (lf 7674674288259443916838) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033517067) (lf 7084387473004291375120) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 1098953083654496264) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470319253) (lf 7748299118475156291592) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958079) (lf 1098981670956531760) (lf 1958079) (lf 1958079))) (node (node (lf 936836693155217544) (lf 136349911810076) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105565532897448) (lf 882796792805621798) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585320401457250336) (lf 7453376393276635529224) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359023) (lf 118759604682808) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 12214599734) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 118759201955890) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 765693303735009300) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 118761349513298) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 16643981347) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 131956025851994) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 1004418179583852624) (lf 53331750412305) (lf 53331750412305)) (node (lf 1121531563521802424) (lf 828755793683021866) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1206980094170578948) (lf 864776894657298456) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381430824) (lf 882810539720867852) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12618104422856248573974) (lf 9002758780282980319240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162371) (lf 945870276460675120) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 1004406082405629994) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 1098953083654602760) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 909830485801779260) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186389) (lf 12885688384) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 1098979471933562936) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679219) (lf 7453313349478921994260) (lf 7852679219) (lf 7852679219)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 131955623100451) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 860278797419986952) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 14496366687) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846119099) (lf 972885283060613162) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 14362001432) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 76972794044428) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221012) (lf 74773770403848) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326221) (lf 7305793456577180106802) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 131952670408744) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 122606955855914) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 9002812825677532119052) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661))) (node (node (lf 86441664369572614215221262) (lf 14630518874) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7046995977) (lf 909834889686761540) (lf 7046995977) (lf 7046995977)) (node (lf 68727597867093) (lf 7674728321559367811092) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (node (lf 11745452171) (lf 1004413776705437704) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 1007727) (lf 945853783786012720) (lf 1007727) (lf 1007727))) (node (node (lf 44531361882121) (lf 131955623100440) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 936830092729516052) (lf 1515577) (lf 1515577)) (node (lf 14698586269) (lf 7305757404690416893960) (lf 14698586269) (lf 14698586269)) (node (lf 3490077) (lf 7305793459875714990136) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345598996) (lf 9297978763947629002798) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221944865) (lf 114355585286192) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315742763) (lf 972885281047347212) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 972888583474593862) (lf 3162451) (lf 3162451))) (node (node (lf 1318945) (lf 1117024661198012470) (lf 1318945) (lf 1318945)) (node (lf 1712331) (lf 1098986074036666436) (lf 1712331) (lf 1712331)) (node (lf 1135041812513980628) (lf 1098959680724369428) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1597464)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (node (lf 1876101) (lf 1135039061318139982) (lf 1876101) (lf 1876101)) (node (lf 131405666967695) (lf 1004417079669555274) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872528070710259515448) (lf 846767996390572070) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624254603) (lf 9298023783451228373008) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1004384090159480844) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771141) (lf 6272640657369000624136) (lf 134704738771141) (lf 134704738771141)) (node (lf 8658067553) (lf 945863679390810160) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 864776896805077020) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1004413778718703654) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 891787500258377736) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 1098979471933669432) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 105565599039546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1098976173398417458) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 801722100888240148) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 134154915053672) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 927848737836482614) (lf 1155205) (lf 1155205)) (node (lf 819750800968704134) (lf 122604673818632) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448465) (lf 114356189388880) (lf 14027448465) (lf 14027448465)) (node (lf 8389615723) (lf 93465468076074) (lf 8389615723) (lf 8389615723))) (node (node (lf 1155211) (lf 819747494782369816) (lf 1155211) (lf 1155211)) (node (lf 11289920813158002606098) (lf 891789698409218060) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415303) (lf 7305676339897124077576) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 115455700910128) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 11275075624) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 909832139498405930) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1089999768121016514) (lf 7231790286609372577804) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522875) (lf 9002956967253887303740) (lf 3522875) (lf 3522875))) (node (node (lf 12684894365) (lf 117661569302606) (lf 12684894365) (lf 12684894365)) (node (lf 963883583311200390) (lf 936852082962071612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846332147) (lf 828743702276407316) (lf 16846332147) (lf 16846332147)) (lf 3342701))) (node (node (node (lf 11208417415) (lf 117660831187030) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786848227336) (lf 105012487651336) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 133605092925651) (lf 14967046252) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926889558125) (lf 7674737340853250474026) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 16643981336) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 122604942622732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 7231925392399170682888) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178773) (lf 891810589734125618) (lf 3178773) (lf 3178773))) (node (node (lf 5838675991) (lf 102266258800686) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730652) (lf 1098971775352168490) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 972891881875308612) (lf 3162443) (lf 3162443))) (node (node (lf 1564833) (lf 16643981408) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 1004417079266902084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936101522781798484) (lf 9002893894868871446548) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 95667175669776) (lf 92918464454789) (lf 92918464454789)) (node (lf 15771984011) (lf 945830694914506760) (lf 15771984011) (lf 15771984011)) (node (lf 64327135043605) (lf 6936606350433440595976) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105591) (lf 882806686598234160) (lf 2105591) (lf 2105591))) (node (node (lf 82209907429036952849072140) (lf 1080956280014962716) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772715033) (lf 122610043224084) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745053) (lf 972880882732335112) (lf 1745053) (lf 1745053)) (node (lf 3440927) (lf 882806689014251576) (lf 3440927) (lf 3440927))) (node (node (lf 1946378251) (lf 1080977171944161326) (lf 1946378251) (lf 1946378251)) (node (lf 96718788228421268019740704) (lf 14497079344) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 972886380558991372) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 118760544206918) (lf 3424597) (lf 3424597))) (node (node (lf 6509830173) (lf 1135009369001033786) (lf 6509830173) (lf 6509830173)) (node (lf 1663117) (lf 909835982755938374) (lf 1663117) (lf 1663117)) (node (lf 8121147447) (lf 828753594659766310) (lf 8121147447) (lf 8121147447)) (lf 10469269532))))) (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 1080983770221985856) (lf 6509830161) (lf 6509830161)) (node (lf 114362766885004) (lf 1004418178912763974) (lf 114362766885004) (lf 114362766885004)) (node (lf 16712130775) (lf 118758396264486) (lf 16712130775) (lf 16712130775))) (node (node (lf 92368641532036) (lf 113259361976336) (lf 92368641532036) (lf 92368641532036)) (node (lf 12684976269) (lf 105012488110088) (lf 12684976269) (lf 12684976269)) (node (lf 119311307530437) (lf 6124985639985762959368) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056431) (lf 101162049536048) (lf 2056431) (lf 2056431))) (node (node (lf 114908697043081) (lf 102265050841116) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023577) (lf 122605479493652) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 7453367386077380771848) (lf 778331) (lf 778331)) (node (lf 3227943) (lf 891813888269008952) (lf 3227943) (lf 3227943))) (node (node (lf 6107389979) (lf 1135039059170656302) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 860288695843356722) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 118756651892748) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490135) (lf 118760812642378) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 14362001443) (lf 872488965) (lf 872488965)) (node (lf 56628540137479) (lf 131955623198804) (lf 56628540137479) (lf 56628540137479)) (node (lf 8191291231262545068174) (lf 122610043666506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956283609) (lf 972891879862042662) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7453250302387237781643) (lf 1080981567977472016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 105012756086796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 7305658325498614562824) (lf 16443416725) (lf 16443416725)) (node (lf 17249050873) (lf 936857579513495600) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 1080980469271134236) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 91266713640998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 936823496263729160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 972885284268572732) (lf 3309875) (lf 3309875))) (node (node (lf 33537319477261) (lf 16107651130) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 1004411580903374904) (lf 1630279) (lf 1630279)) (node (lf 17181843694) (lf 945837291111579668) (lf 17181843694) (lf 17181843694)) (lf 3342691))) (node (node (node (lf 1105927) (lf 131954483134528) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 12818645087) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 118761349439570) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599019) (lf 7674674290458467172394) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187981) (lf 927837185984806936) (lf 1187981) (lf 1187981)) (node (lf 133603213598867) (lf 936825694683004940) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 846751500763267080) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326211) (lf 7248609328) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 7822239234749645635624) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723570860061) (lf 1004417077522071594) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 747674510937079820) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 1098981670956924988) (lf 3522881) (lf 3522881))) (node (node (lf 270359) (lf 117661971955796) (lf 270359) (lf 270359)) (node (lf 7047012421) (lf 105015977771068) (lf 7047012421) (lf 7047012421)) (node (lf 16846315731) (lf 7453331363877431509012) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 13745036271623) (lf 79171279847440) (lf 13745036271623) (lf 13745036271623)) (node (lf 101166412513416) (lf 882780300131205128) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 7248609375) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598973) (lf 972891880130478122) (lf 16980598973) (lf 16980598973))) (node (node (lf 13892968591) (lf 105559559241752) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 105013292957716) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569931) (lf 7231952413996934955016) (lf 14698569931) (lf 14698569931)) (node (lf 3375385) (lf 1098976173398786098) (lf 3375385) (lf 3375385))) (node (node (lf 14429642887) (lf 11677728814) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 107764957872176) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 7305757406889440149516) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359055) (lf 945863681135755332) (lf 3359055) (lf 3359055))) (node (node (lf 1826971) (lf 7822284278442500816950) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 122610043617348) (lf 15772278987) (lf 15772278987)) (node (lf 139104933028053) (lf 9002947938064399990804) (lf 139104933028053) (lf 139104933028053)) (lf 9663963152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301994572759086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1135039060378615872) (lf 12953329809) (lf 12953329809)) (node (lf 43435743043599) (lf 108864469827654) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781975) (lf 801732000116785190) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033271307) (lf 16107307024) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 74774039224328) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 6936642379230459625480) (lf 16443416787) (lf 16443416787)) (node (lf 2023647) (lf 936852081955274800) (lf 2023647) (lf 2023647))) (node (node (lf 936828446616682632) (lf 117658213859356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136902151184567) (lf 860288695038050342) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 882780300735184904) (lf 1827031) (lf 1827031)) (node (lf 3244331) (lf 936849884542795832) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 116560447045686) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 936853737799548978) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 118761215328336) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 1966115) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 131955757416534) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 1098989367538212938) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284696) (lf 91266713714726) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9887580933094851559428) (lf 9298275985030361579536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 1004403881369075724) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426781003847) (lf 972868788104249352) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018049) (lf 1098987168514752560) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013756563) (lf 1080959579355201576) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 860285396771553322) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1098997065461956616) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 7674737350748855124028) (lf 3506487) (lf 3506487))) (node (node (lf 10478020867438799962124) (lf 116561118134336) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 47834057990151) (lf 122607895380024) (lf 47834057990151) (lf 47834057990151)) (node (lf 17181843664) (lf 6936804515414115024916) (lf 17181843664) (lf 17181843664)) (lf 3260777))) (node (node (node (lf 4765048839) (lf 113262784675918) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 860268901815189512) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 115455969452114) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 7305793452179133595690) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973575) (lf 12885426200) (lf 1140973575) (lf 1140973575)) (node (lf 133053390676114) (lf 118756651819020) (lf 133053390676114) (lf 133053390676114)) (node (lf 136903762043093) (lf 936823494652854280) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 1080969474959999016) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472891) (lf 118758665084970) (lf 139101174472891) (lf 139101174472891)) (node (lf 2007269) (lf 882782497342357516) (lf 2007269) (lf 2007269)) (node (lf 3227973) (lf 891820485338775620) (lf 3227973) (lf 3227973))) (node (node (lf 778267) (lf 14362083414) (lf 778267) (lf 778267)) (node (lf 7047012361) (lf 891820491177246788) (lf 7047012361) (lf 7047012361)) (node (lf 2007157) (lf 9002857866071852417044) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 13745036271621) (lf 7084252365015470014480) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 1004411577682149384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 134155384815720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060609606975676) (lf 1098971775352274986) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 44533509398543) (lf 113256140750872) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925142) (lf 1004410478975811604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 828737105206640648) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326235) (lf 972880885953560632) (lf 3326235) (lf 3326235))) (node (node (lf 31337759301641) (lf 6863008546213539004462) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564847) (lf 111063492804656) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 107759388131396) (lf 3211601) (lf 3211601))) (node (node (lf 1564815) (lf 1080980471015964726) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 107764958199876) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135043461982863588) (lf 1098997066267262996) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 131954482741264)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 981897974907617358) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 1099000917913403462) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 972878685722312742) (lf 2039929) (lf 2039929))) (node (node (lf 9597722763) (lf 9297996761853464100880) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 1099000913752653832) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564368581) (lf 666607518621007880) (lf 14564368581) (lf 14564368581)) (node (lf 9445859000902036996286) (lf 891820483057057840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1004410480183771174) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585337444088922144) (lf 7674737322161552801800) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408175) (lf 118759604715576) (lf 3408175) (lf 3408175))) (node (node (lf 12550627467) (lf 16107618358) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 105015306682418) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 6936741465019331723284) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 1098997070428012626) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122437) (lf 16643981379) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 1135039062123446362) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223377) (lf 118761215221840) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410315055288) (lf 882798990016774186) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1206980094371930116) (lf 85768349646872) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1369121227842846736) (lf 882782499154460684) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441748167) (lf 765686706665242632) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 118761215098928) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 113260972589096) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 882810541734133802) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 666609713886167052) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 972891881338437692) (lf 3391803) (lf 3391803))) (node (node (lf 10537361557) (lf 16107700288) (lf 10537361557) (lf 10537361557)) (node (lf 127007486173319) (lf 882810542942093372) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255332403) (lf 7674674278363839266836) (lf 8255332403) (lf 8255332403)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 131955624009812) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 747672311309844488) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 14967046248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298289549712696230074) (lf 882798992432857130) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 14630469656) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 122604942589964) (lf 31339772698647) (lf 31339772698647)) (node (lf 16644776150) (lf 74774038839304) (lf 16644776150) (lf 16644776150)) (node (lf 3408145) (lf 882803390479368242) (lf 3408145) (lf 3408145))) (node (node (lf 1677910035) (lf 1117024660258488360) (lf 1677910035) (lf 1677910035)) (node (lf 16980123837) (lf 105014769844266) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 6936804511016068513804) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 909834883848290372) (lf 3162439) (lf 3162439))) (node (node (lf 1319067) (lf 16107913306) (lf 1319067) (lf 1319067)) (node (lf 7047094281) (lf 909834883244310596) (lf 7047094281) (lf 7047094281)) (node (lf 112434676557187077582389332) (lf 972885281584218132) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3219847))) (node (node (node (lf 2751668233) (lf 7084306408210998558736) (lf 2751668233) (lf 2751668233)) (node (lf 15772016811) (lf 936853734980976648) (lf 15772016811) (lf 15772016811)) (node (lf 64327135158341) (lf 6124949611188743929864) (lf 64327135158341) (lf 64327135158341)) (node (lf 974959) (lf 97863514603568) (lf 974959) (lf 974959))) (node (node (lf 44533509398541) (lf 16106913816) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558569) (lf 1004417076045676564) (lf 35737953558569) (lf 35737953558569)) (node (lf 2072795) (lf 7453331357280361742344) (lf 2072795) (lf 2072795)) (node (lf 3522845) (lf 7674728341350577111096) (lf 3522845) (lf 3522845))) (node (node (lf 10330428896601853558792) (lf 1080966176827719726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 70922862567473) (lf 122609505796144) (lf 70922862567473) (lf 70922862567473)) (node (lf 7181262891) (lf 882782499758440460) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 909835983359918150) (lf 3195219) (lf 3195219))) (node (node (lf 2214830105) (lf 1135039059707527222) (lf 2214830105) (lf 2214830105)) (node (lf 14027415693) (lf 1098986069003329604) (lf 14027415693) (lf 14027415693)) (node (lf 1135043461982748884) (lf 765703199339659302) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 113262784528408)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 15302197380) (lf 8043744303011894837332) (lf 15302197380) (lf 15302197380)) (node (lf 131405532717255) (lf 945866978798223434) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710259417144) (lf 7674728331454972461094) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476787339) (lf 927820694518611984) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 860278797688422412) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307415701) (lf 747672308155727880) (lf 119311307415701) (lf 119311307415701)) (node (lf 8658067521) (lf 118760409694256) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422773267) (lf 1080969474154692636) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 936839988334166054) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 9002902895471056437256) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 7305793462074738245692) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 113262180548666) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1098976173398679602) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 828743699055116308) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 134154915053676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 107214598307894) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531660455) (lf 122604942254092) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132505178595473) (lf 114362027966544) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389615707) (lf 1098971775351783466) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720901) (lf 864783491727163416) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357025861650) (lf 1004411577950584844) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441649815) (lf 7453250292487068925960) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 1098993765584617520) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 16107503656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 909820589593149482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 7748299120674179547148) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 118759873118268) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 13825212494) (lf 10537312397) (lf 10537312397)) (node (lf 1035941177349128326) (lf 945860937725395004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662547) (lf 828743702544842772) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 131955757334563) (lf 13355901063) (lf 13355901063)) (node (lf 12416524455) (lf 860285394489851912) (lf 12416524455) (lf 12416524455)) (node (lf 118211795902611) (lf 134154915668084) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329366077) (lf 891806191687614506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222795) (lf 16912449560) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 1098983321835044876) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 7305712368694143107080) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 9002902918560800620594) (lf 3227925) (lf 3227925))) (node (node (lf 5838921751) (lf 105564793733166) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 1099000916034355242) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 972878683977482252) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 936856481612562500) (lf 3195211) (lf 3195211))) (node (node (lf 1826977) (lf 16912449632) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 945863686705791044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104933028083) (lf 891794097059708948) (lf 139104933028083) (lf 139104933028083)) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 1080959577744588816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649227) (lf 1004418174752014344) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531270608053633044) (lf 7231754255613330292744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105583) (lf 891813885987192880) (lf 2105583) (lf 2105583))) (node (node (lf 82209907429036952849072136) (lf 95667980976156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136297) (lf 105013293416468) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072733) (lf 846751503716155400) (lf 2072733) (lf 2072733)) (node (lf 3490079) (lf 882806689282687032) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 1080980470479093806) (lf 3959660571) (lf 3959660571)) (node (lf 106115557171361) (lf 12818645040) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772246187) (lf 891789699013197836) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 118760544239686) (lf 3359063) (lf 3359063))) (node (node (lf 2214797329) (lf 7822347334334842257472) (lf 2214797329) (lf 2214797329)) (node (lf 1712325) (lf 1004413780866187334) (lf 1712325) (lf 1712325)) (node (lf 7986798647) (lf 846767993437683750) (lf 7986798647) (lf 7986798647)) (lf 10469531676))))))
set_option maxRecDepth 524288 in
private def p28200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x984475507386d641ca83dc39d20f50df6352837ca09315dc824503b841e40ea816c5cb20593fae1c78fea82a70dbc0a942a386de0a8a154c36f055110b6288842c87e30e6c1f844278a22109a212c511084910ae288842a85db0db417642f186da0bc2179c36d05e511ae1ce846a867f0dac19f433986d60ce219bc36b066d11ce1ce847288db0e7423643c187320f02266c50f0999132e28784ca8993143c26442eb86da0baa177c36d05dd0d361b5834c87870e641e143bf87320efa1ddc39907750ef61cc83bc88e30e7423844c58a1e1312263c50f098d0e161b48384870f0da41c3438386d20e0a278c50d09e1420e1cc9082a14b153c8175039841a40e27f3c50f1fcd3fce1b68ff2a1470d2c4d450a18f86176a84fc175213b1e64375c7d30dd5426e0948150854b0ab44b589e10b2e0a9284cc2a101c6036c03f46fb8df6075284bc5330bdd1c263e987088f0f1e7c3c3472d8fa61cb284ac5970b4d424e1398336a123063c0e1508f847a08fc846c0110a52087a845c7530f9142261068388a10f1b8c3e450858ac618c214fc697053e07ca841c0610aca0f0a7d4c0e301be008a7b1c5050d4a145a6f4c1971f51375e6f4847b08ee375a6f4cde908fa3d8a237c39d08dd3d9623e847b1ec91e06350850920fe111c3c4878b0fbe1f6c3ca87810a2e071c259508183fa1bde3d081ad0e921bda4a8c20912a141fe0c38643088e138228dc5050a350e9601c83a4928b164c2c8853c91c31e643e8c7d30fa122fe28281fd0a2d22f64708945117e0bec45e4945860e0c044a248e186120bfc18288e091cb23945014a0599fe32140d48c9691cb28142238a0688df172c23748c391ca230a83ec18d0176070a79ec6a90cdd3afe6e78f3d08f23cb24f5cea51b5a11e475f446f826611ba4a8c5050d4a145c80f837a92930e6c2bf853c86770dac19d48eb806e015403f47138aea0234293826f0f4e1cfc38948e591ca0c0c17c894891cb254417e89ea9187239446182f711d541ee0948470a0f3143c26a507780aa090a83ac5630abe1a5a15ec217057941ce325833aa0e315d410a9004a0331aa480c506f873a11ba836c2f102ca020a19ec36b067941ae1b5864b067941a610580c302210a9e1b782a6a0cf0da41068382a0b7416c830426d842a023413650658546418e2cf859b0a79418610a808d04e1417e82f8f69079e3d3282fc3d507923df282ec25f05de091282dcfcd0d95416682c905b13160c1c4cc505b85f20c044dc505991ba232c17d88cea0af01040a450558d0a19ec31b505384b2092c6a350519966335c1268d30a09f38041298ea09f930e4c2bb8fc9209141360179046a0970dac2de85c10671412610a809504e1411e2a483a28e1715242ba838f042a023401782710e160e8a3a9c7930ea541162a88045043d410e2a785ee8dc71e4c37150418612176a81fc4990be11b9639f86e48caf14c42998656a07b14ac29686569f6715947d9503b81b6044281cc359206f1aac1c450358d3e0de2819c20f07111dee2a3877aa0630e64288850f07851c9604a826e822b1f54392410f822a076c087502f8082087a816c13308e50b6e1b282da86fb0d841be502b8732016c07383c2858b008c7db82c505dd1c563ef8714a0531e5c378c7db0de1409e32386450a7915e62bc85a287170da4357830f071540961b4838aa047060427144298a22039c214502181b6043a28cc50504120df428c901f8e8a1e763cf879ca03b0d5c337437d84120df280dc03b1fae008a80cc5910d2d405e286836b0caa1a5a80ac5cb02660b32809c0db2023083c08650058a4e40142c3500f88fa046c0a1500d814214d429882810326008a364c7d70d9118e62cb85aa8c6b18e433e8634a0171dfc3ef86e6a0130f5477d50078a4e40163da87d50f45400e0748080a00315cc2c14fff8aea160a7fec65f0a3d3fee01b80809ff30f1c77d4ff78e061ed27fac74f0f731f343dc4fef8cbe1772385cfef0e153fce309816905dd3fc678683d11e291d763ae8fef8faa1d2a7f6c019002602027f5c54b006211f41d14fe988f604740a14fe78c2605a42644fe583fa075428b86f90fbe1e52370c7bf0dc13f8e3ae87d50d953f8625080869fbf10ec7eec5950b5516260ed81d9054e1a3417841538b2e0a9a0a6c36502b617f416e861f0e561f7c3e7408782a600540a64085810e0044042458585ca0174121451f8b12147c2c245af9fae05222d4c5a90cfe16ba7edc5730b0d3f6629e85a30b7a1a5a7ebc125024607ca7eac7250faa1f0a214c5a108513f4e1b782a49fa314442d0842c9f9f14442144fc19f821c2a3abc7d50eb91ade35b87569f9b1f5438547ab800e000c2ba826e8ef7197c2c346c18d821dea35dc6bb0f551d6635d87589f971d843e687789f930f7c7e3c6c50e213f162c38fc38eba3f063ea87b48e0b1f5c38247658aa23dba150c36f05411b1636287649f7f127c7de47038faa1c0a7dec39707491c3e3e6870e9f771e6c36cc7c10db13ee60b1816700453ede0b2816100450e261b483889f6b034415780fe9f670184121434d869a08341c4437b86c20dea7d8c127059917de03d807d004517c62fb852d0be13ebe0938fad8b820b3268cc3c707aa34627d5c533058609127d4c6830cf609e419e4fa780b201740f94fa5807605427d1c20906f1) (q (ReplayFast.packedGroup 6 0x5fc193c641064d046608c90b286b315347de411993c211044ee90cb112227742ff835913720abc4b5820713c226e435281190682146c3d087470e920bd482c90b7a16e19f484a50b7845e0bc40f481528bff0d644dc86a5040e42da1acc9e10bfe04641ac86b1041a40944f282f5061a237434e90e4a1d31e0c25a50e791ba1b6c03980fea1cb26640ad90e3840e01cc870c51b213a05e286ec6bb0f6d42d60ad8998a15f3eec28d45ff8bfe42d444845ff93ba17fc4f086a9215e17fc4f086a906ae26e486e90df855e42544b550dd8bfe0d5c4dc86a5122a07ec85bc341216d436e20a858f12d50a961bc82a502f143667db82f0a1ab1e7428d50d381aa1052867c65509e117fe4f085ff0cc711042d4463b818202e401145ff93c224544f289dd03fa22442ff835d13721a7408c8341086e146c85c87a1055e1d1c4b587c10b2e09cc86782a28bff278434e81fd068220dc41a86b1069626a431d858d8c8205fc1b1869d03fa14143ca87970e6a1bc43d38327064a06b40d786630cc21f8c04685750b6a046c2c187b51f9a0454293826f057a17fc2c68700a19f08bc82c50c98c9e064c163833ea18b036c851c2731fa51bee37886fa830f061c32183268233278485186a90231428e85190cf13ba43244dc820913c225041a090d306f61d1436d90d51122431486bc43b138601d480c50d5928226e486984412189434e15890d308822242851d0cf13ba43244dc820912820d041ae90a32171138e0c384e2a1a70aac158896b1122434606d9068a19f10bc85950cd80aa09024ecc6410d3a13e44ec8187064e1cec3ce90a6a19710dc44850c993c21ac408c50c5937243144a046e98dd205ca863c07501fd431646e831b06063a02861c1ff11b9430609e81ac869f031c088411982320d6c1a750bf81b63f4a1bdc6a506f542f601b821ea17740a40d750af886a42ba85cc6a5216f0dec384d01f0a350d3e4a08119216a224446e89dd122a07f41a789e10a2a10d438450b5a16242ce2d489e0a16311044f050af93c21c267ef89c2869f07f41a087970f421bc43a3825d13720d3c4d4817f035a04f427d89cc84bb1a9412e46e98de21ba2152c6ed0e89046646e89e512820d044ee869d0406429c3d08747023226e412ec3030e9104661aa8119054a250446e8077122a07dc4f2834113720d7418187c10e861c24851825d198a411401b8e7d01060f1c02b8e7ea1470ac415589e1112225ac06d82730b2e3f4a152c94111ba01dc48a81f70232279415289dd0d3a429c3cd86d9204a076c1078891086e03fc06980d10506270c4b586bf8b423f4a08cc119063518ee28d842f086227847ee89c282330bd44a088dd00ee24540fb89e50682277434e90a70f321e543cb86eb0e6a1e2437887a702f205ec0e5811902b204ec09e81af0d7e0d0431d86610b6a0c9485150ad806e020a3cfc6c10ea11afe4e6869d106e20d427989d90c7e1e7c33087e3011e176c3d286bea1431dd485050aba14e198c854c7a70f2d424e7dd80fe8dfb1d4c37e507f8936021a836c6c70f2941961069024a0bb014402981f2a08f1b0c37e503583aa1e8a7dac595085518e600c807e854b0da41a0902503ea076c10789dd11221a7415682a512d62784134834b135218e40bf8641085e3ed2811c63f0f3d406606980fea01f1a748534fe588ee368a7e4c59705453ed628d83271f471cf43d048c38266172c16748bd8022006c0a847e38cc2151c331429f86de0a7a389c2150e251f8682e8240858b0db416247df8a0a3f923c0c5fb0f011f761b6906c8fb70dbc83247d99bae3db228bc6a10a2d14661b08518829b0c040a647d786d6424a3eac50720fd1f4e32390188f9b02547e447c7917a230a3e0c36120691efe1c790468e4b15dc392479f8a0e408a2c4c1dd0b111e4e018900e85330d9c14c4271842a09c2137c21504dd0f8e1c983e28edb08147da42dd86ca0b72116c213045908a610982288457084c115429786ce0a5a1efc39307bd0a6e1b3829a857f085c15f474986c23e8a1bcc36106f10e8e1c783a288ab0e5422a43b187220ec2228c39508a111661ca845888a70e5422944e38a0e138a209c50b08251be63a486f88e8f1d243a3473d8e921cf2398c7490e6107563cf81d48deb1e7c37a473f8f3e1db236dc79f0db51bb63cf86ec83131cfc0c4400f8e7e003a391c73f0e451b5639f86d48e531cfc39446c38f261b0a3b9c7930ee51b4e3c986d28ed71f043b5477d8fa61df23c1c7d30f051e9e3ed87d88f171f6c3c547378fb61cda380c7df0e011b1e3ef86c68f131f7c3c4477f8fbe1dfa3b3c7df0ecd1cd63ef87348e571f7c39547a58f7e1f1a3b0c7cd0ec11c7e3e6871e8d9f1f34367476f8fae1dba38ec7d70e39149e3ea85268d6b1f5435a47758faa1dd233cc7e10cf11e8e3f186788e031f7433c45278f46149a37fc7a70a4d1bf63d2852683ab1bfc0ea46f98e020752377c6fd03a91b1e37c81d483131bbc0c4400f8d8e003a361c6c3001d1afe35f800e8d7b1af400746b98d72003a35ac6b5001d0c961b18324864f0d8c19344e58a0e1392270c50709c112ce28484b2896b142425a44118a16104220ac50b08290f761c983dc87c30e4c1f043db87260f6a22bc39508ad429e28285168a27141428945158a0a14527b1c2091ec50e961cb83a491d7) (ReplayFast.packedGroup 6 0x472630c81188bdf14dc2f751c7950e0f1c53551c58022006c0a742d186d60db41b7823d047e006c16851c386d60db45fa918f1711470604d8280a37f023405851bd86d60dbc8ddc57f014a0a023c3c7870f4546e62ba8526a36f1b8c0a151b58aee0f7a8d9c25f205d435686a872e85a314cc16851b18a1603540ea51af86da0dbc8d6c56500c209128d5c057078146a604a857707c1469e04780b4a34b12dc26951a38b7e17b28d0c36b06da467e09985cb05a146763dc8586a33701148ccc5511f7945960228fbc96270bec17c8b128e4f16d408d9165057a1c9c08a86e30f8641068208140a2cb0bf417f8b138282421c2ed4b0b8882044252ac36b0d2a1a0c1b49165162629542d38b0b136e269c061834312252c2e58591978d2a1a0c1b783690b4e45fa8b2c28914a92c3e4db82af12d1295652a8b0f0d2a1a0c1b683690b4e2a7e4cb89b705f2236a52aca9f1616459434a81ef0d0607741328a55021a46562d3919381e6223a8c8c5410b05463e2e082caa31b0d0c4d5518b890602d28c4c08d0169461e0df8086a30b007c0a75183863e41862ba90608953010c254518186da0da431583169f4b06fc7d2517f936e25a4157888ea2fb070c0d4917b9212241c1a28916a2f316e40908454a2ef12548bac129029d45ce2a6849d074912a62a684a8a2e319640cf835ca2db010c7de5165a2da0db41b78369131624c48b2895aa2db0db41b4831522d945be2da85daa2db0da48b58b0ea0f716fc83d516ba2d60bdc17e88cea2d722ec17c8934a2d30db41b48314a2cf1a0c1b6869106d20c54318516585562c2a8b1c03722c3153c10f515f86d60db416582c90a5a005410f4fb586da0dbc02a823c887f10fc7da474186c61904380472b8e561d028aec533077e119e23384cc8b931ab42d345c58b921712881c0231f52440a8adcfd3054e09dc119853ca1d7035487551598cfa1a342d3511b840e034c88d851a8eff1a743bf5157840601cc21b89a8a2ab035c06c8022a2a705fc3208324a0d70d4c83551518c220bca8a7c6a5229145360fc87950f361b1c36c81a101f5452e1aa8388a293081c21b851aa28f083c8a2c313228112ce0ae85fb0965450e75583c91d41450635790248e631cc43d0501b8136406a89fc1fd030242ee85d90a683170c040c5513d8602056c2fe82dca27705a42665139840605e289bc5fb0c39062e0ad912e8263062c0e1412d826204b40f951358072020a899c035029544c60098019010544be35090e184064382896c36b031e07ca895c18f067944a63588fdea24f01cc4e14a1b8862286a885c5a101ce10aa321c15f22150dee104837a89c7190c27148a3886e10c445151258b8217ca891c15f0c02075439782da8473038c11c82a6a243081c85780fea0db14140ae906d0a35447e024822ca21f168488746ed82f21bb43975109a21206b288ec03501010bae0b082eaa237104c88cc76b0f35445e101877ea22b049c16450a982d2132a38bc7a70e2d1dfe85390a90cc119de3b3877f0cee1052889c2690d7d44467d482a6a21f039c153510d83a203fa885c60105b543a600d81488ed343a43b442c5858a14f287fc30d204a19f433f90fea2131bd439d51078dd61bba882c0490aae411a881c2751fa543f611782a305421a3487e510187ea13c287fc22f054e43f60f482f0a1f7159403083c0a1870d2c86146bf81ce1afa87cc0b121ef1b543aa50f580ca0884133506981ba41a286dc36b21b5278601a905d004504664f0811912d710bc2d448bf83fa04f44b588be895312a47de50b9841242e2879c127029d43c629585370be540de13c9036a1df04f40d5478b8f161e5a872c07101fd04664f081190b51430e41a82730712075c0ed90b2a163076c1c44119a162046281bc2c1004527960c5818d0bed0c9e0bf832693bb062c0c68022864f0d1c19349c382b605e24dcc20f206d19de33b84b49353146c4b5d09d02f522462c384838daa1ef208cc9c31122430c241811913ba278487289b9055e25ac2cb811901960a2c1348273135227944ecc6a90b4d26a64d4811921ca26e41a289d89387120c06589c2a1db182c34b50eb8b1e104a86dc64f067617162e286969387277408c848313c243944dc88912186270c4b590db13ca439e3549094a1cb083486f49c382320a2c13488910876270c06990c30532439c38c50df8d620e2214cc58f0531436e08c90b905160d1413989a8a1af00bc05a50cb80ae020285ac57d0501428e329833c939b16ec2f9494183f226642c6c3470b19245606882af01f9120e4ee8915090622440fc89e112821b643cd851493331a7428d49419282435c15882ad137225ac46ec6b1212920d6139867b0cfe0cf40f190a28907277444888dd13721a940fc8119106a27944f0843b0d52270c069851b0f321e543cd90b50efa1d9c36c89a90c9619bc2e784fb139a432c85c80fd01fe06a424189990792436a865c119055e26644b550b5868620d44f286a903f21e843a390df06f52666139883788060a2a41ac6a503f2046441b8835069242e428d89e1055e16344b589a90b2e09cc85181e3067a19ec84a48dd83f2046446e90b513ca1aac1c282f5061a26640ad807302f21bac3cc8514a16b23740fc81190d3a146c3cc86eb13c21ac41c2807305ea0c3485a8178a167428c343833c8bff))) (q (q (ReplayFast.packedGroup 6 0x43dc5b74c718d9e1af261fcc57150a0f5c1ea8c3907fe2f9a61dc05501053066287850d0b6216cc565812908e51ebe3d287ae9817143c2868c0a981f049c82b4c0b825211b25fdc39d20592f3e02b83bc979b143c28883c7157e0f541de805714992f2e32a819b06792efe2b98ac18a922b022dbc5b70c820afa5d9c5050baa145c470861c97071ab431b4b7383523fa25b7c08f01612d6e26c8a610d5a1a5a5abc19109e1298626c860709a50f7e047857307bd1b8e53081a90f921b8c7f44b4985be090a5a1c557223d1ae638286b896770b7c1664b338dca0502589c61322752ba604785731f8a0f7a573c279032e0cda572c22b056e1c7e38f870695b30dac1b481c115b12b7e1478b7c95b319b41ae4aa7a3621e8a551c00d057d2a662ba8586952718ac2f94a77a00e160a111c04504261a2c341836d06de173c32f866f12da4014111899a94ab0afc048c7290dfd01360a186e10ea20e8a007c213012201340074a4986d60db41b4898913160d0c48249878d6a1b724a5ca770f76161a2ecc04506d60db41b78a6b05920b2c8af801f0a6e0a042ec8a5515be2d6c1448bcd17060a3c41c8bb304ca2a4c1ea8c6a90730dbc1b48b428bb30dac1b682c9059614dc1b7801f050216c408b894b14d6293c59d8045130e29242ec8289156a2a8c553828f107117665278a6b12960db41b582cb0a6e0dbc164801f0502261c52485b1022e2cec8d0868b0d0619bc2ec8b3716922b6459945d9808a15d42ec865f176e20e41478b64907311f4018836d06de0da44ad8b1312bd1766022821306da0dbc1b4896d1376266c41c822305f6149c3e185d894930114345868306de2a6457282890cde2ba45b68ae6930f0dac1b682c9059614dc1b7801f0502252c5358a4f008a1a2c34a868314922a6457282890cde2ba457385a70cbe0a3c4c34a4986d60db416482cb0a6e0dbc00f8281022e457c4a58a6b16764684022868b0d06292455a8b37051219bc5db8b6d16cd2926022868b0d060dbc52482890cde2d5c5bc8bbf16922db6147865f12d929265248aac96af1a2c341866f15b22e841328a6307aa2f1a56cc47d00620dac1b4865f14c226ac4dd87c9068646da4a5cbef15b22dbc5d8804506d60db41b78369059614dc4a5828916ae2f2c5b68b8096df457c1328a8d07aa3192524c26514920f545694b6d851e2d0e1b9895e96772cec2a5854717dd2cee1b5836d14aa15248c78c7095830e8c55dcff50b052a1e23b83a294ef1d4c7f54a6b86d60db48c74a6188f616cc7f74a558576470a527c36b06da445215ac28f0569252e1b5836f23811f3623b85da8f0b18642ed42d188f20e8a089c3c716d9011652a804502260b445698785004e2a1a168ca550f0a01140898a55235e0b440138aba85a32954022811318021544524802d149e46cc8d78a6b073e1f34012869503de1a0c0ee810d0b4e29748f18a610f5a1ee48c8857317f5044e0228a55235e2dbc089802b238d044e5b782d103de07745f4840102262b045bf42d196de1f3452a91af0d2a07bc34181dd14ee2f3c53584010b4a0b44089894b16d929de5b78a7692972cec4a54a7794aa46bc8ea83cf0796100453b42d183de07740898b7316760b441428b4296df1e1452a47cd808a29543c287cd16dd3006600802b004e2ad2600ca65005e29225b7cad9004e2a323e6ca55235e1f342008c3f18ca0f2c60747cd94aa1e143e6802b15191f366008a54808b29548f080450f9a2e045b78c01a3a62fa25b7ca550f0a1a540f7868303ba10042d28c3f02262a3407c888e8f9b29548d787cd0f0a47945bf47cd808a1f348f08a55235e07bc0ee87851676044c20091d517d12cee34a86830b4e29543c28ac11676223c2ba857323ae10041fd8c1901f229c2560cbe915820fec6144b3b807a295412f87850d2a1a0c2d38247235e150444785830f6e1aec8e985510802298460080f914d52b0634a8a55235e07bc1ec842d0d06169c5f48c0b150e100461d840b01f22282022c7cd23c2295434a81ef0d0607743c2810d0b4e01145438b7f23262b4a022c6950d0629542d381ef03ba1e140868b3b008a15d42b98ac117f62cb48de8b6e95832a8c8de8ac097f729543c2888f01e603dc5328a7707e629c259dca55235e303c1e78a8c808b01148c84a618a822982022ca5504be1e1412391af0f761edc36986bb23a601142a88abb223a47942a08b3b14c315542b58a611f792cee52a91af14d62cec07991bd0162023c5fd4a61879e298424e8a80a23b1eec36987b51f9a29543c291af011a09bc058911d23cb2db41e78a5ca23b0da415789b694bf297c3dd4fb589063f6a5c7c05522392aee52483cf1575297e36991be929703e48f247cd94aa0dbc1b6908e85a329541688fb5235e1a5434180c70512169c4a58a6b14ca297c531840107f60c7c53b8a7108161f324a5c94b17122d8420091e501f22e3a4a5c36b080a2d9c5db8259063e252a8f2c25910f5478652a878514aa46bc8f091c6a3c70db41b78247211d478652a91af07aa0f2460551df8b7e41ba8eec4a1029d476e24c84d8a3b3023404791d7966e46f45ea51d3a35e2f3c3c291d2a3ab2f3c8e9c3cf14c91e161308fb48ddf1cb4377476b8ed61e128e8c1c10295473e35d856aa39b1e942ed51cb89ce11aa8b5d16b12612986549861914c1) (ReplayFast.packedGroup 6 0x15041bb84df8382021a1bbcadd15c62aac60c8af115960e5434486810a1e14343379071154a47545628573200a218c430844710b10dd62eb8abf12ae2bc45658a3f0d2607c4340850f03be140c28685110a9e42942538af72366099455983891552169c153810d0516239445391d506ea0ddc1578ac512fa26044c184df09ba12ba2ebc95715ba2bc456584570d2607c4340850f03be1434288908312ee175c57190a515ee09941c48aa90b4e0a9c08688e5114e0abc4c0897f088e260a2ebc5110a1e420c55089770a822bc456583950082306453b89930f862aac2eb861723ce2b42555c50d0cb2197c28081c11565264e2ab82130a822aaa4abc45703da1a043478aaf12ae0bc455089930c6247245714aab8a4e29542b98aa523aa2b1253bc47723322ae24c9caf11596143c28684a71f5e2aac16a89931322111c4c74977894a2f3455c49578a22143c8418abf155e115c34986810d1e2aa412b85a712ee0984852863115c618644ab4a55842a15048dc4977879e293242fc31f051e25da226c1210b722952003c00708ae11341fc8c56889b115c2268007150e2bc453b8abb10be312255dd1d50b662aec42f8c6294ef2bc42a091d5163a2ce45e48be3042a15d41ca8a76963b475459a8b51163a126c30b9078966b0e3c578854123aa08542ba885f18922aec6318477209a1d2c5838526957702a455d4b1d8a8202a45a8849b163a2aec5af4b1d95e22d2c1c7850d08ee41343a887a50bae196432f850103822cd2583c5570aaa2e6a543c4a5150d2aee57b828a94470a3c572444d88ae1134003444f803e0542226cb0722be304c1e38c5d163a2fca004c1270291001e529844f08ae1a4c34085a7004e00bc0128af11576001c5f18a7f23ae0ffc60383cb1869001e5a08541005e002400180070a1e2f645e485730b061ed43ab852707c216cc226844917f2129c5114b41894a00948cc48a78a1e14344534abb97e612948cc444f94a6113c62e885f8936470242ac3a321ee02d2227ca5308ae1a4c34085a7089e215423a84a5094e30c45df8bf890ab2bc442a885f0ae615042888b7b0b061eec3698b6f01d203dc2218c3490bf15cc04785410a1e160c3da875707c2272c22389d090ab2bc405481f10d02143c0ef850d18422dc46188af7214a0e245dd88e506e62ea4132810d14ea03cc453444f8d261a042d384570a82294c5788abb10be308422783950b6630741ff8bd908ee0e8c42a874b0e9e149c3dc85750a3e2d0432f8283177530765b880a903e2143c0ef850d183a044407b88a690bf115c2a08af1184e217c543c0432331217e2b9808f0726173c34986810b4e115c2a0850f150e2f8c5e485b30b061ed43ab852707c22154223885e984f15cc047850d0eaa1d3c36a8c4c9577294c24d8abb0ae6309a55dca53094a11d422b854115e231a46108bd9072a2aec8264c6994a6126c2528475177e2f9a626c7b9016a161c0cf8c0b8cb21402454c5570092094c11548a7914a22a422388a695ef070428684a7238d29ee1ea83c707a230148eb8a7a95e312446054a878d02143c3478a8709a618ba543c3a308ea41e45f38c63150e3122529ca5315e22bbc1e3845695e30ffc22b83cb15ed294e22b8af123ae294c62683d515dd31361ff8c4c98af2bbc62b8af123ae0f545294c57878e2bba626caf707962bc48eb83d714a52ffe631861917592c7624f91c0889f143c28885570aaa2c748418bfe875f113c1d786b497db10d406991209793143c28885570aaa2ebe58b908317a52e6e28785111642420c6044b2b8a1e14445959083182d2d562b9919096671704581c127059d115e7f791b108ad2b5e13290bc9517462487b87be948b15242c347c58b66421c7f445ff892e134a22bc45717da315c8e0849718ad115e637845708ea46da22bcc6f0a96115c017803115ae2c0c62b91e9189a16cc5228baf0bfe0a2430b8c6917920a1432f8b550bae15d48ce87c4948b315c340850f0d1e0bd488a45ff80562a2c0178ad70d02077c132828907120c6a22bcc6f0a960e8c3a887a508ae16cc2ff85da91c3080c35090a70f1b238430f45ff8c2e143c88e45b789fa053a22bc45718de152c1d187510f4a1d2c08a87551666291428785030a1a31341ce902d173616dc58191e918ad16de2da86e50a960e3c3c9811b0bba176c0fb81810b6e0afc15e84e1068e056c3c687910e5a1cf437c913d001e17fa22bcc6f0a960e8c22b91e5189947a62458c0aa3cb31bc3a887a50eaa1b942a591e50cb247a42428c56a3d3143c286839d205a2e6c60585011606067c3c951e598de143c286839d205a2e6c2da85dc88af31bc2a583a30ea21e943a587750b66114422b811d160647ac8f285d70c2e47a28f5c6810d1e0bd431891e998ae479e24d9078a3cb2ccc28689d523c70574101869d213e429a8f0c75d0f7d40c602b9030a36f11f423b91b71605475e2878511179d4756286851123a702942bf83f0a38f19b428051c38b820b3a599cc571fde11d424d8497090a12645818bed189a31bc08e84b180623fac5998754895f12c4257840f081a40d28e0c50f09a546de6058c4ca363126462b51af8a1e14345fd515f8a1e143428883bb077a14c400c83f0a2770bcc18b5087a10e177288ec4d718ad445631884d68533035414c4fef8a1e134c62b4fc58f7e)) (q (ReplayFast.packedGroup 6 0x133290cc13d11fd485e101815b213d180606a815f82be180283cc5d511a51da618390788c030ea43008768980b135c60284d8a42b056c909c69d21c13c0e7878f03078e3bda908c4870999301622d8b12976715442a78f728ce7080c5d985d50ce63012638cc710169483e101920b0f321f4435082f5061a22040c583cf016548362fe8740a4171a8428d5209a3622d2a37bc6f70a29427e84f8514a40f05a41795205922604f44e5520382b61bac3e8817904b202ca840d0810a3548061878630a3ff276c0c58996a3fb015c21351fb8cfe1a3418986308ed31da420a51f982b647928fbc20b157d47d60ae91e72017402c0bc51f386921d228f8c16308e1397672e83c71ca547be0ad90e0a3cf05748f351ed82b60b6a8f5c2bb05b547a6350905ea3cf0ea425ac5fb0969417e101905ea1ab056c0ba505fa1aa44f268cd05f1a31441e8838174a3cb1a9487051db825e07ca8e8c4d908b6135a8e3c55b0761448e0cd819308e140e60b482f09f773f345bd4f818dd62f3226fd0390be1071e24d84de838b34c47b783c91f0106ce103851b1f7603ea0d8c12f224505ee0d881c5036505de0bd81c702ed41360e581ac9be341346f851b9973640a40d9502ba10640ac15051b7877e038c1504c4da296018462651b389e214028d8c4d909ae1214266519d832617da152c6a30549457e63d8d6107aa35628aec119132e0c0446d4ca1a2ba33bc1268ca0a2bb09641258e1899e333c478c42b385662b8a152c2010549456e02984cca2a7066c19f514b80c20902395c6a304021caa89bca0320e2289a699c9b720e2276a697cd2f1f3a0f547b64d199a5a34646864d1f9a3e34cc1e38d12a24f017c25f83c0a2470ca4167511d88860f3288dc69b0bfa056c81a5117840210c438450e380aa014c17950a98d42421e101851a8e3f3fd43df42b38e3e0aca83dc41900c20efa395d13d0e560de283cc2010e1141de84f851aa0e30824384506d83d204327a8c3cf07aa3d423a4cf63203e1d22384c6a50e121d22828c20f204933c677f83d519e1358e67880f31ac5413664c83d51bb540c612c90508f1b1e3428d502d845e0bc2802c62b23b502de31584d8816717f430f4003816e000c0594fc5805e3f127f7c3d31e713f6e10580c5021938c6718824b1a653dee201810c9e97036c1504d27936e046468dc30711b5345e14e85a2930f261c0a14c6f83ae078c0864c698416070a62ec057077d315e2da811b057d31362d08b16987f106458b4c35805e2efa618c20b0219309e08d8a6e914f0b7c4538b48889b0e5422647c588f61f12610d06322b5307628491229353080c4d44c19840641b23c2c5430f090b4601882d097671a6c5d946e38a8e1b8a609c4352235301634e9116979b07fc8934bc9886e438a565c12f15952dce0168b72977700bc1d14baf8a923f6a48ac2051229145e282851697531ac48124af782ca2bda5a1c2531685119e3058466974f0d1c8a94b9b83fa2662592c38f20991c9610a87248e931a943a44007826e001a24ac49520f510fe06e843e94a7294c5924b8d83ae078c0884b7b811a2dc62ba826e96bf01048e841519fae05425a8c035029d2d2e30990a8968308348a542db8bfa0b6a59ac27317952cae28d911908292c8634686870b9a251258ec05f077922ae00d816322b9228645088ab08662862455c8ab114310dc21888a0963313f427c8470962f15741df4b118d2a1a34287816709962c3602d81f295ef08d4178441181a610d42084af195e203d407c8d5095e3320c07b8cd295bb34940798d8295a3082c06c81f2879b2bc45688add079e0f32568caf115a234241e58d0e95e32bc457b4b0784ca0212578cadd15e20f3257bcad11a092bc656e83d71e950f361e68f5e95bb0f4c56e4ae38aae08aa56ec3d507923dea1e6c3d7079a3d3a568cad11a4e0f1c68b4ad187a20f1468d4acb83ce0794562c5c5059d2afe28880dd03e52aee1cc8565204d28c6282850914612ace48489af027a233a557c34312212aae1ab89b89553166429e4aa58d0e3f3a28cc6a50a311f56353862e869f10f406e820f069d1e2e3ea878b0a292a860fe81ac953b081c21a8998952707f40d74a778d4244da537c5b505792966350913e94a7098c5298b21092e47045904a53878e2c5a51fc2650105264e139906a930714b410f49778a9e2a4a431c4752335098e4bb8263092e2e6a131c26310c60f5443049778a1e134c5cd48618a1e14445d74263a3ae098a42cc43113b5098e58c82630a52098485e42638d021a3c8188b1912ee2184131885911ca2cac31891c892fb11ec2ed4977a0622c6402a81ed0d1e0aec4bb82ef04c2090a4bbd03112ed23961309162914f006c16648618a1e144447245538aae1554453897d1792154c4308b191303097c822497d8aaa155c45385530a1e14441ea83bb10c625de58c895784ca00dc61d4263a3ae2c641318055169123965c690831619229e58386810a1e1a3c88a850f0932134a431c50f0a2229bc8418a5890c3143c28883ba90b3143c2888ba721062c423d7c26320ed175e16f82ca894b001c52943778bb61ebc2b54007800e06fc04380070806129422b83770bae30141e88bd28baf126c2878511077a015c61f4377893612941bac457078e2f9a003c00708ae2a744bb837508ae175c55f855515ba) (ReplayFast.packedGroup 6 0xde408c88b525461a8440f895f01a226b421a8b2b074e1da42ca858b252a2d2c0b4926a90e31a8493b81a922ad1da618b90f513150de64469293116a2194442928b0d4a0de43a2879d10e225ac3b4487190e222bc4518b9a81df19fc0778b41161d03be33f80ef161e0c341c2902506960d5c0fa89130232278c4ed89a7105e20c42c6886f8d36429a436c86d10de0d1c44a40ef854a03bc587834b06ae223c08c88db132e056c1b2891312d2269c4f180d102fe1a6c3ef89da81df19fc07782f5070a4162077c9db11b6427c08c8b0f01de081c90587990e5a1e5433f838903ae1a842828687132e244c4b4836502b6062c8f680d120ee03cc15d86c70676068c85d40ef81de03e435088be9193232415788eca56326d4157896692f7034c068897aa49b4a7c926486d868a0d2443652ada55a280a957c20103ee21ba926d24d13b54ab6157897ea5573c347c886191f194aa641188210b1a267a5e6c99b179a237a906c905241a241a951d29b25454a9e4c5920d13394a9647f880b101225044ae52a3855e23fc8f9896c8e13081c157870912ba0d144b652a184121c2444983451105493694f924ca53b063c1a8833aa49b19fc587929d161e427c17a830d11b619fc5a081190d421a1c95080f901de22fe4b4899712260d9c0ad88bf249a272c27989d6a543081c90587990e5a1e542828969132e244c1b380d102b647b43638289050a0aec0bf8339134d2c3e587909f854a223a0d5c2030a2a06ac84f529f880616a294ec289070942ee35089a72176244a3c6c6a10bf61e3294dc30725330abc4625297826611c294ac9b512be26c44d686a1040e48fa92ac119111a221443e888711161a8492a5293823222141838864a523016c26651c7809e471a947c03301014a3634e8b2aa517224c1a4886aa5130abc10286a311620d2446452778d4201cc21b8bc903a206ca937c6870cfe4072918c4f308e612aa915c4d724f5486e27d85f2a3f30c5c3468b111f6e0b0c93751e5a04a46760ec82f095e310c44434add95e22b727fcc88f086e276a572c4d71a312a9e24d81c294371a1c346921a94173c147fc8f14854b198c15249f7878e36c24fac2f520a2416229cc04f15c90a9629c867f054a099482849f19222259c4ef89bf132a27dc4d242a591b614e41528d2700ca1a344f8922b13f227d44ed89c1132e10c40c549f59472283450d91f913e927c629c80c71a4e01940aa9233085e27c489789da93e328e48f28a0c93d309e405348f9832e4672152cd27054a26dc3a4c74913b50a96346853902320a9469386870cfe0d0433788db136e49dc4ed85cf00ca3d8c3cc86eb0fa205dc0bc8a77240a05540ad848f093227e426489f0854b349c91889b7054a23e447b42a5936e0194152815502b627a44fcc26504c20bc24fbc1f706ce05fc32085fd0a162a9a351c6a306f1247648e89f9068e282a47cc8b923e623e24f4c9e913ee24648f989f2a50f03742135285a4b626da941c0d900c542ee0bf90baa5031a1c143833b1621494e02e9252a4eb117c26445398a72499a45ac20903fa080c45a453987fe031c29c5231922626dc1a489e2a0f73cfc79383d519f92c462bd82808a7314e45888d18934706040bf89a2962331bc21785392462162c1d3855d08320efc83d83bb0b46099c588857b05ea07d410792749a4b34947ae83d51f1949fe140801f059d49f62ae83baa0db076483652638a52498a93dc3ff1a3149e609e8a02a4ef07ec10088b88a73031c29c521f8d1a487a29cc4d72462086410d927b0a7249e4086820f24ed49e606c80d7162e49e293dc10f0d1a037420c810d03b2487e266921f073a2aa293bd23104321a3429c927724f2035c08681d9236149e626b868d1f7246c293bd231021e10bc2c583a70aba2c5c030805b0b46099c086857b05ea07d493ac28b0682276c83885150f2a1d9c93652739e7e3cc41e78cfc858b2bdc162521da4424872938c8e703ee2472937d237062d49b64d690d312bd49ae26b868d24d3487c10d8944a4cf031c087526585160cec140525d824e4972918c0c7246146e60fe91b8a4c714ac2d1526193c60d24489525da4ba455292fc96d21a6271292ec53b0599496e4898343134d14e629a8538a4a71a5434386930cfe494a92cc33f06b9495e2e09042a4ab082491f40998132025c0f94329825e0ca4164405b80b60efa929d0750489320e1ea8c82a467076491952519fe6230c266524f874e1332926c1810fbd492e180895a83571e5c0e586f10355492609e8938a48f13f426c521fa43e13328f5c15b23d549162df85e309b2488a921c6870cfe19ba920c68d15ee3fcc0b48b1721fe133291fc4310752146c88c90d282bf0354218815ea47b081c21a851aa47710bc83852398a6614dc2d1523784be0bca91ac2ef05da0594120523383d2044290fd21f099548c6220810ea1eb1a8487a522f88ba132229cc5390b4548b61df8b12a457082c06e80c5087a0442914c03b029141360fb90a70f321e5c37586f1209a05d2884cba7068e05fc8844aa98b3a2aa2913d09d02e54896117831104cd488e26484c502ce0efa910c39d0732131287fc39d0b9614f22c4c30d21fe08bc2c450f5a0be43d40c5521f88ba136290ecfb909951bde21881fd0ded47c626591f109893de67c68f5d078e3de290dc4f103c2)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac0ce49eb9e7e0f4479349df80ae2c5a4e9c3c507a23cca4e2c55d083e31724d5c47b1ae522c67cc84791be5190e458864313d5268e155897e9343036c086499f9e2a093470b498d8abe08fa4c2ca09055626124bdc55f1a2d25ae6628e8704a637f24b0ccc104a232724adcc8504a231da495c92b1a620944659492b84b6093c71745a38aba10642d1491b9d0e39f41ea8cc4921f32041e38c8492170f541e48f82920f02548da48ed809e411a474c02b177d23266d88dc108ee36e2463c8c708fa11e478948c79e0211ec77c48bf917e324464a8477193522fe45f847d08f234aa45fcd1308f6342a45bcec508fa36a245ac03b0922426a458c9eb08f611f474e48af8b66177244ecea919a60f3c760489599a63b041298e0691232c4c26b4823904621c66678eb907aa3a6a411c82307a20f5c664482399aa0f4c75048139026335466583c71991204e8a183cf07aa3a5a3ffc7ff19fe33cc1e88cf88fff1ffc1eb83d51e451ffe7f78f288af3107c2bc47fda4722c5c397801b08e11fce2e592968e7f15d404688910161113610a831f089918f639f863d1d420f14755473f9d363a9c1e38eb883f707ec39f47f189b2484426b47699e060f441e58ef48e7f22d4938472f8d1a1574911927c8e133aa476083c71d3d1bde37b88e924f2247a37fc18115411bde48f8a01140e28240c086f68c873f946d3463d87960f4474b461d9d0a3b0430c8ec48a730f246bf437ba03e0dea270c3e5084d07ee45a820103f622da20ac415068a0d2448d441593fa0d0c495437989b2117c26b4325826612aa152c63f030213820c4cb9b1f460c9a0aac55b0a7103be436889c8167006c0ce4093812613fc049867f168205541928155012619fc5a092b102aa10dc08c815503fe482c3ca87670d4214140c480ef012619fc5a085950b161a341bc80b313764a54953926d02d20e9c934418982aa024c33f8b412562055421b811902aa02cc0c44155854a2194152867f01262d0444282a502322234077896b04020a9433f809316824a4c343920b25421e640c7835106761cb415d91ed02a9062618387088167024c1a8867f168202ca0aac09306a219fc5a082a50fd60554440409381de16542c9867f0d1a024c0c4835724de0e1410d82650b5213ec1ff84d90be6491493e8d1881674ac41bc80b302aa1da487a82af12b50de640682c5855e207a0c4c189058a0c9646282af119d0b160c480ef0b2a164c2c8858b0232086c16282f5253641649209294858b03bc049818902320b1448482af11fd0b1695886a10b2a0b148ab84fb15650b16157896110e2445a0c4c2a510ca062415280ef25261654446886b110e220c4428343222d062607780930d0e0d4c79e821b054a16542c985910b161a343f59255248a14f20aac0ef0b261644926868d051602cc10c821b04f20b12059c0ef0b261644926828b0432086c13c91f90a79024e04988d9012603bc2ca80b302aa10cc4df4155812624440778379012602cc2ca897b13be04640ff867f0b161a340aa82f506020e1481289bf12ce26541a0834b03b2142c1b3818882ab03bc1bc80930166277c2ca897b023207fc4df850b0d3619fc2c5868d12ce0d9c0aa830d070a40941a0834b03b206264d282ef02fe190415d88c3064a1cec39f81d5082a05741d38b13139d05564b383670a161a1c33f858b132a056c4f8834b0712075c19d82bb202a47b4397873f03aa104c0c083d909e2275208fc2bb221102ce04982a51119024e1bc80ef012602cc46f84370b2a22cc5cd87990e5a1a74103867f0d0e162c34688d10fe21fcc2c680d3165623341d3834b070a0e2417a830d03ae0764465833b0576405432184cd11a902ce152886481270de444a8119115e10dc077859502aa080c90587950ece1a84282858b11fe242c1b380d1182610541d380b3120a0c0404940b38cfe162c346830d070a40941a581d9120e0bbc3a088c30bf62c4c48740938ffe1ff4101920b0f321f4439687950d421414482920d0bfa056c82f91ed01660c74380861d0d8e155c2da811f0c7e18f42e9809303121bfa0aac20324161e543b387350d4219fc07785950d0e162c346815505ea0c041c290250696075c0ec92a506ce03449548c13082a0f641c983a7102622c41774813902616344c441558406482c3ca87670e6a1a8433f80ef0d0e162c346882301a6304c20a83d9074e05541868385204a0d2c0eb81d9254a0bbc1b388b18576230c5d38b1309e226844d18c1882ab1a84101868d1162205c03991f5179226440aa926891633e043cc48238f321cb433f85950d0e2084411858d133e0d2c1c28389061a075c4c691eb067522be44a8437122e046444a837901de080c90587950ece1a8433f85950b161a3492f89c512da0e9c0698367115e0bd41808385204a266c1a581d913560bbc0bf88c318322c4c4e948af8b2a2714101920b0f321bac35082030cfe1a345e6807323ea2f2418689d302aa0e147f984cd0696230a44ac379054a046444980ef054a165443e888708620354101858b251a0e9c35082030cfe162c346920f247e0e1481290f511160d2c0ec925111011d164618b1286f30a94077859506f24ac415280ef0b2a0de408c889511921d1446748a3809e08b23a2d29b055e4a2445888c70e8a10d43ce8b9a912b162c15280ef0b2a) (ReplayFast.packedGroup 6 0x153429e4b4f8b3a0ecc21547738ee60f448994aa58a0e14144ea43e388ea13621eec0990b7e17042d885070a1230ac5cc8c4b024211643bc876107b6319a082c0990a16141c284842f154a315434685a11f9616c42e085bf020a132420f81e1184a311c5ca812108b21de43b083e307ba291c5a7808925022b3a7e5c68d0b3211d404c91f116d2153448e4c558132140c2178fcf085631541d98fcb16d1047e1cd811e9f970e6c2a6811e954b10bc552843898ab407c2df85bb03d61322552cbd1013210bc55285bf0d1a48845544bd181322e962a68b6997ca0f4462a4aa58d1a0414264841f091928ce29983b30ee127ee0ca80228ee32aa4212842b07de07a482f853c891b07840f48aa509e110e61f28fce8843078c21084f0820b131c26281e90d1a10aa064c0c9080d026604c810518a9047e1f3853c8133142c28385090a0a10bc21c811f145a285c04c84b7084a165451a4099974a041404c877108ea312c23b847b0919273e21284270d1a07a4266411f981a10e404c85090a0a047c4fd839d139e13dc5e88a32939f1424282842f084a12dc4e749fb823e303421c8099085e27ec576839916d230342ca811f0a0a13dc51d49fb8a1214144e7c4f71465047e2848505139e10e47e5842f01323034576839916d202645d28c0d085e10e47e58bfd15da0e6425e868716ae165434381c90a0a27ec4948aa911ee173409e811e9f9710bc04c8439181a0e747e584b708c62aa42124fcb8a1214144e74c0d8a1614144df4bfd8336433a5d2c5070a0a27542858505137e10bc04c8439174a2ff4212839916d12ff627985950a0a289a5e8c46315512e9628485051443288428485050a0e13cc5164b69884a3f3c25b83b303c628fc2784aed9436109251fc64d0ca214f23d8c5951f9d1dce60683c517d51dbe06e842a891b2fac8b68b008873141421c850713a9113e28585070a0a285a21cc50b0a0a0f944df43a58026113a082c48d074a2ff41e88105156e2bb41e8850b0a0a0f6c3af83d70ede299c21c80570066400a082c48d074a1dc41e885430a1614141eb8a6700ae28c451f8ba50c321dcc2b581050f611dce12b8b68820b1dcc0828438891b123404c849722c92a0e01c90ca874b12341e8809907960f5c5e88a6d092e0e92246c3d117ca12345fe80990ee20f5c5418c47074a0fe423a8c2514823f2c1ed448d87a22f9404c83d7150612341d24bfd97fa0f445f8513387962f425fec40515b62ff452383f918592ff68998c5b01321dc43b186c11482313c2438bfca29700fc7de5133813211d45fec3a507ae2a3a2bbc4b717f90f8e2858507012a15dc1f14a3f806e015c2ab8b1504c2020a518c037147d02662a880988b5b142c2848505142a28c42ca85ac97c31ab4584c6070c5d2bb61fe8bd6813302643b84a478a16141c5844a418a0e14242d98450813314bc29f85290a0e140c2848a4107a60f441e28a89148e31546068c5d224e015c8d584b7189611dc2d984510d821d4457680dd07463fac012802f16022b5404c914a95db020401283a294832fac1e583d717a2299c02b8ffb17d60f2c5e883d714ce2f9429491ab096e2f842d98c5d00ae449c285850501d203745208aed0eee1dbc21c4aed8a0e142422c8451022e047423a913315d92906520852f0a06082c0f9803713b9041607b8b6881330264082928e813b141c28484770b6602743df514b804604147eb409d8f3e114204bc097013a3f3a1edc50b0a0e15cc1ed4b09811e0f723b8c77122b62fda3b8c77122962a523b8d1eb161200e43b88ae118c21544639850b0a0e3ef41fd8475090e30bc628857307b646667e591ec8ee300e48cc91eb161247d43b8850b0a0a46d28fac4750d8247b42468c50a3db141c284811d08a547ae8f5915b17ee010c7de849f18c147ae8ad855117ed46d621c80f71709456e1e88c6ca2970f5c63651438b720af2884c6ab070943d62b983e0a1a742f429490cca18f177c2f28aa8a1770db43048696a13f018484f4fa78c0e18c2727cfa7048932ee7278e57079e32ea6becd751afa0f1c6c350a790ea01cc45d509f8aca0efa84dc07700ea219282fc60f0995411e2e282ca8bab175408c50398b8e170c34b501f8b7a16ec34b4fef8a9e17d27f2c2b1040a10cc8634bad86921bfa5d5cbad175607ca7d1c6050c0614f27ccc5970b913e0e2fd861e9f03181c267862e9e272dbc7f183de896b057425a4f038d5e4142780c607099511a623484f0925f334c76083d51d3d21ee497887b055e253a77cd2ad11493aa61dd927d1d2f158434b4e1784ca4112703d0fb054e168493e4dfd80463ea402a82a69b733c9479d83d519f5369e29985f2916322c47b848b7916e3a7a6bfc53300b5044e5b3811316fd35ce75e8ea108f236aa6adc35520652c3e343867b0b4d16b635685ac923b0e645874415882a2472507c69d141d26164c289548ed33c0c3b48efd078a3c1a371c02d0dc525ee2bd897a916b06fc45a4d2b83fe4aba68bc60b245d344e18091ec999f163c86948ab8c1622aa665c613207133162b2914a88cf058c23342238a8e088a257c50b095d0ebe1c883ae992b35846ad83c71ab132067438e7d078e39fa626c05722b5157e2af8c4c9833015c0298bcd899a135a587c55d0a79281e12482571c552806101922693fb005400d808293e3)) (q (ReplayFast.packedGroup 6 0x2b7c4ae41eb959a00bc05a8b4d0a9207ac0cf828b008a0dac1b4835d0cb22a645be87b5051e3eea0f5c04523121b2c7e68adf16f502d60078c5f0a9201140f5836b03de07740f2836d0d220dbc8dd8c230ae6088c1688225033e0a1456681c3011e02d436586d5214a1d5c3aa83e10746136c11384951756132462282d5088e2642168c02f050a2b32112c2231782003c62f804503d607bc0ee81e5044a42941138bab057f0b54524422784ca2a041ea8c52844b088c5e0836f06d646ec6118af902360a142b98acd011e06a405a86cb0da21b543ab86e10f7a0f840a18baf09b611d46054223801e317c1b7836b2376308c022821304462be42b98549044a0b4462285bf091e19b47f7422584462be408d8287159a0d040078c5f008a19b415f819f075e089c112835e875f0dbc1b591bb1846023c017838f008a084c638435f86d60db41b7836912de25d44b8864112e608243bf42bf86d60da41ae4223801e2b6462f400f801e11dc622847d15f204a423a82231f4a2b32111c00f08fa2be423b8c45025211d45af8bc10cbe46845c985490446308c8de8b4d15323f048c14223801e11f457c8477188a04a423a8b5f178246845c985b5071e15cc111400f8a920e3c1b5836f001e2d348dd8c230ae60a14566802f164a023c3a587550ea21d5c37287a507c20f7c15f8af90eea15cc022821314860d7c1918b93234231142d9811d08aa22bc26e83af0a4e176c0a085fb096a19742ac87868647045410985b50236149c35a822714dd0afe0228213149e2e4c2da85270aae314a007c00f0f562edc622400f8aea1524521804506be2be415f8b25001e2c2c5c942bf95f215d42a4839f148601141af85d917263fac007c11b0b6a00c41c782130e961d543a881150a4e1b9400787a514de0afc2ac87930282176c2ee817f064607dc88d47ab974a1eac5664ba5825246845c9870b063e12445af8bc08f5715240228ba50f6a1eec5be8fcd0ea60a3c3d583a2976f2c2c5c985b50a9201140908bb707462c945668b7d051e1eac7e687b517492ede2ba8549071e0114109874b0e9e3f3429387b9174a2b340468b7b044a00bc35a4ba58aea1dec1448bc0961715d42a4839f071e01141098a4f2342176457c8c45005e0234592811d0b661d2c35a8fcd0a4e08945bd46fd8a1e43b237ac0db041603145854189864e05fc0c4873b085e1bd408880a915250e1e106838685a30e3c16885b90df92e8e1b2815b0df12e663588384972b0d5c8844b89a13e2d2a5b4ccd91d920f547524b678d5e2d02464c5290a6617d2274c4e908d5231e46388c896af1fcc5894b378242450a576cf291e460f2c78f4aeba44213240f9812922a92b2e87b8002956b15242a2854b1f412a967f38fb294cb0db40b091db0c120bba519c9dd038528864a285a68d731ae411549cf96ce28844e786950d060dbc2d38968945f03cc0584a2186de0dac8dd8bd517de0a1455a91d90ae60e4c5b38a2101e629941418bb714662e2451787bb0da629ac5528aea94d700b40d480b4945f2fbc1b7836b23762f542b9919117d128861b7836b23762f545f78285156a15cc1418bb714662e245178c0114422dbc5fa86d50f7a1dea519c36b06da467c5358a4f17be2fd43718aea945f28bc1418bb706de0dac8dd8bd517de15cc1c98a33154b2a945fa85b504452a965b386950d060da485282650b4e2e8c1b989b694670dbc1b591bb17aa2fbc1428ab50ae62bac0168b6f0daa1ef42c14a2f97de15045f44a2186de0dac8dd8bd517de0a1455a91d9072601141098a65180201245b786cb0eae1ad487a81210236136c5ef849515d527ee00f80130291273e022828f166d219e7eb8b50840b0804102886686670ccc56546018b1e1802476c1f103be144408888a08ee7085404686b48ee3084c476465188ee2eec84588ae8b5b1a4c34085a68a071ac42d344e1998a039c84f448d83fa1dfa211c5e90bc214f2210c36f0b3e1a5a0ccc19913f5026604c8c0c870f0d5486f40c98a16141c28284f9142d02662108bd101922a941c380990cd213cc2fa44218192026431383ef8cd240fa1eec20f07050e1e55280990b7e032433f867b085e0f9421284211f9d032604c8505085e03241ee83870b7a16fc2dd83ef139e108c246842109923f3c24c8595144d0fbe283850507ca27521c3c505019202641c38499085e3f74513438797a210bc1ee84e107de140c1c343ef873a0e6c1cc8aec870f2aa45198771147e14f41f78fcf03de0e1c34b44e18192108e04c85070a0a2894251849916d10f762848505144203261ee861708ea02642f885070a0a142406484f71459107e0cd865506750f7606485090a0a10bc2d68a2e8193032428385051fbe28d21c3c68509821082082c7b51ffd032608280c909ee07bc2818099203e11d41c385ed09b22e921c3c105085e0f9421280c909ee07bc2818099203e039406e81e903b6141430390170d2e19441c384e909910e1e1d98399172a0f9431584f9080e4a3c1c387ff204a0d721c3c341070e1052082c0c903d20264346859d0b32108c266839d0b7e2e543b940c9954a10bc21c8aa50d0e041423a84e1096e107c2788195033210bc5ab85950b320ed41cc8b4f0132141401180c922e62e5402183dd07ae23dc9028a5081930e64011842f0191138621784e0972b) (ReplayFast.packedGroup 6 0xeae34684cc86fb0df426c83aa8f9701cc3f647c1840641da3d1c3c91ead145e84e85168e830d8c1b388108e531aac828461f8416030c4d0437d89f60df441d44b393ee36ca1bec11907560e641ce87f506fa052c40684b30602224440b44b38fea046441684d70a0a12cc34d87cb07320e6c1ce8b13102e056c5e487eb0c3e1ca438087410c7e20645fe882a8e530e642c78833087e209230fc6e70f2a1f3c5b690a907ae187a259c399073a17ec2fe872886fb046434d87cb08ea14ec0108399073a0c1c100882d0a0a47cc7b188010f321e843ce84f50dd61e0c39687d10e8e20ac3e0837d0c7e0d041a28819031e12cc4148b13059a205c3eb85fd227a203414a87a289671a6c0ae8a7723c612cc7c191390ba21fe2424c3090231125606d8494908b163c91f47fb8a12141c42d41f987320e6c0fc47f9805204747f486dd0eea11541e784b48f9b0ea466746618c7e1a7c33047cb86c20d9c0a5880c8ee3079c34b4729902e2c4c414444b8a9616d459b87290f961f32224c60905d90eae3fd83970756402c1328f691df611247b68635239111261d583970ff6402c1308e2104ca3bec7b48e9f108a11247b5828305f63952224c39707561fec80582651df63a7c29d8f270ff20dcc22443ab87320e6c1d58f75078e3e1a224c81f2212410a1d5c3ab0a9215147cd43ab8ff6007400b8849201609848018573108a023c017838d07320e740588f130d961b543ab87550f7a43d45dd91911f2a3df4715844908960eac3b8484987323dfc1e38f9a8ff30e5c3fc484590920e5c6ba8f69108a0e5c1cc8f4d0ff6041c1e58f5c90932124422484b9e620f1c79f48498ff60e5c1cc8d7d020e0f167bc83c507a23df2423c5090a0e11623fccf270ff23a7a422cfc10ff5210e3579032907b315462947fb872e0e6468c47f986820dcc40f87f78d5e0e123f7c54920011ebe13990fc8f17156c45146fb9bde11e47cb46f58c620e2e342866e850f0a0414541f9887a4a1a0a5c14b03f21bd440f80db041e430c14383890cfe42fc1348801107620644168189868e0622143c017041e007429a86fb228a0e2c1218f4b050e020c80946fb8232031c3fa801d002e404c81d8065085e020c41685890316205a37ac14b1556207a297c4d314c213320fcc14b03f2211c37a814a83f314bc00b90830a6a036c6ad8fdb149e19fc3d782a68297207c0a58833070e20020d5c2e70485052e40f814b03f206ac40b41f98fea430c3f78fcb107620640fc817f104a142c0698ba30f422a7441641ab8b12402a0a5c81f0d56425440f8b9505ea430c3f78fcb029602a427d86fb10a21fec42b813d03551bee0fc884f108a1fe4429850b01a60d8c0bf87f70df643ba0a5c81f172a0bd486187ef03f23f2c1cb839b09ee13ec203842f0f16142c069814b108a1fe4429836302fe04f488387f787320e740ad815d107e2c4c42e414b90ae00840cf801702961fec17a81f90a760e5c1ce813d0a2a06ac3cc86eb02ee03cc32189771b511e2e1cc839d1086213c42687f710921e2c09e884b242e2c4c41e47ef91ba1fba841c589043d42061069140a0bf136468c4851886a2142805c52f002e087a7e8c58d17353f2e2d083990736039c2164fc1803a005c0404fbb81ce3f427d2c30f07093e46187860905de07641c54de58a5214cc5104731840621bc3988d1298bf3ecc8874c598d5a1ac418d44e189c23f4a62ac34922f5314e8c6917a989710ec84f4c45934e26dc4f1834520e1308e107838a981b40e42384c0186a242425fac2f117df158430991aa93d3065c4f44be99eba3e4423e8de497bf07f48404bd58d4e18c431b85e709a52f4621e8bce9783158430391aa865b15f41968280976f015c89a4ba58b1e2caa5c9c59513bd2df602b90ac96db056c1809138969b24d443a8b0b855e24b257cc5bf0be929264db8a49111d28ae90288da924f249c5018a2723e628aa571c67b0b992b7e353863695b3139c28045ef8a5617ba566c1db0cfe3f4a552cfff1f821c92551c5bf08e12a1e303927495031a3433f863694df177c2f2853c949f0d548334a49856224fa452c8a512a60ac45014a4386ba0a2a4e1c2650c6909be147857515c6002c13749a384ca458a4c8cb25005e43e24bac0f70352000a4b9c28f12d125c64d18a028e1b14dc386489b92e20ab4155889a92e321fc1588978874b02ec1d2496f8b2e024a138c31f154609c2457c8c31fe522a60ae900b09691eae06d82a68f27108c7c047878c26481a3bfc4e70fe51d1613d8653067d1c3613b87da8e0b2a9484144dd891e1372377c41716391b46386871d056d0bee12685570a82088c147870d0e0a1aec38e82290ad60bec15a4587851a2dea2acc417213d13762df84e708e1125611782a6875f056c3778d1286bf161c7e09048835f05fc1a381ae85a31d147f942278a5614dc2fa40b585f2270a007c00f17820a245668c5905062d340228b7d051e2dec7e687b5016a46446294223851e2dea05ac36b06de15d42b98b4d2376308a007c00f139e02d40f5c4a3233502d662f83410d161a0c337804506de02d41428c59169a2db45be40b5816a2be41a0836b03ba07941b4917d159902d60078a87139d003e62c836b06da003c62f80b5231e2e4a05ac0b5169a088c0f54225851e22a2111c28917820c7c022836b06de))) (q (q (ReplayFast.packedGroup 6 0x22a20a0c26302821a0434985a703e2077c202810d07fe306c5bb41418b5a154c205814103e21a4c12f82a70d02077c1428283021a304a2a9c68102821a4c2d3825f14a60a3c0f882a712d1102e34986810b4e07c40ef840507fe043460d8b4684c705045b581f10d26097c1538a530d02102c2d38969051e0a1459c414184c60504822840b94d22ae434981f10d02077c086919516d5098e0a084570d261a243408511007a1014144916117e62ee4534866f17f2197c20183fd0b4a2f745ec8959081628720a0cc5519d2470422b814107aa29320a0c47508ae098c3aa86e50282475422b838f19d21264242847504c61d2c1ea8553152e29fc5488a5b095f16cc52a426387aa2c945484141894a115c23a8ce9093212bc08e854500620e3c2a9850f0a22050c0a081f703420f5454b8a3d152229d42d98b250ae619443a585270cba196c109882704c62082257cce9090a115c1ea8a7e84c712bc131440b84a6102c4304ce9a08a33a45f34de581e6288a6ebc38f07222f4a6bec4972335356e0f881df0a223dec2214ce99716115a62ac457080629ea629c49909462f9a5e4cbc9152d1b4614786d0988700448744bab89362d420f6c1f103da077c0f38baa988301c40014c3d9fd61d2c08a811b0b6a309c2a58feb09621d4418091cc986f031c0424afd83e207b40ef81e715f930ce01a814898430b7c18c4c1d8ea62ef260dc5111141304e1c4917e98072f648ea8b3897b71774292877a97930f545fc4bbd8a8a00c41d14b91818e40425c5c3d515092bf65d58a8502e22bf25bac5b30b6a2f8c8d78b8a96db1a342e44b458d3a2f2231cc0130c712cde2da85470cbe15d42ee87c31f9a04541384b21a14245e258fc11d08f21152554caa902c6131a586d01517f92bd61ef8fc320012b1e10380fc80bf017c58640e581ca008a05fc0bf18d103160628c68955313145a5860b05991b463688b7a953b19243374a8785a2427c6654a798d1a19fc3184a6f8aba3a5a00bc01714dd29de00b8de4947f005c888470d802e1c323c9c0170f25108e00b84229467005c51f4a21802e28820ccc0170331283e00b8a3293ef005c6fe49dd802e27724f2c0171f45278600b90d89343005c8634945802e40da47cc01711f1228e00b89e49137005c5544891802e2c8243dc017220521be00b915490bb005c610485b802e406a42bc01720c5214e00b89e08c77005c31d4851802e25123edc0170fb5213e00b9026909b005c7ec4841802e3eda41fc0171f7117de00b85f68047005c011453d802e14f2370c7a50dc241023cec79d080d1dc60f28770907b0dc441e483b81a63f9204dc09b25011f6622e87d89067133c54344e98d5e3e92104c5c709d10816104820488d309848694195832a11a2416c6a5141d026604c8af4905702645ba482981322f6a412c09914f1207e04c8c3c9033026458f481781322e42408c0991689203e04c8ac6901b026462048078132306a400c09918651fee04c8c428ff3026460147f5813230da3f6c0171f511fae17e92028567093415947e583ee43023ecc53324591f461b28c1c8f9707dc437472b85f21caa3d7c6bf20551e7627c83f08e8303747e7472781322ef238cc3130fed1bee33f90b08cef182418a458f875219da29dc4b721f514d6018854b0e4d110631086270d2d0e76346867f0c5d0e663028566872f375c37d87d886fb0d1c4dd42c5913621ea0c1c1690c26482206ac0d519e60f3c79440d587920f1c67f401d86262e5200bc833002e0074518900b06fa005c189839707320f3440980d50882207c40682af0fd5057e1058aa68043163c0af4017803a005c0108663010100861cc8021072e060c14ccef51dfa0f3c6734183873200840c181f999d20f1c677418380420e640a5c3c907aa3c1a06acf9906f900863fa818301aa0bd41be853b004214d416781f90c120a640a5881f228e48d214cc2f50a76035401082cf06fa07e42248399073a2c4c0c182010606201c416822f0d4a0b120fcc18306fa07e48a38298887f1ab431842c5873220cc4168829101a10fc422882485331fe440f41f9900e0bf440b4183a016035417a81f902960be41be818306fa14ec010822f053107e640681f9003a005c04083970732204c06a837d0a76008416787eb1f220b121cdc757120d0dee1bd914e871b0f5472f4299859e11220fcc7eb101a03540fc881f102e056c1be86af0e820bd483280d105ea20644008b9502fe20b441d869d0fbd07e600e801701020e5c1cc82f90f961fb440781f90eda10bc1e641f98db21e6c8a7883e83073e6442040d58fa20be440b87d106060bd406a87eb100e07e43d7882507320e7458988290402203441686a5108903563e8830301aa03a400e8017100e0204912837c81ab204406a87d1101a060c352882c83070e741cd8bfd07322c4c3fd82af10520574415884f030606141c682990e321e74426438d863a0e343cd884c871b163c3f2838d0db220b4609843520921db4388806700de1b0a427c20106c21b1c3ca884da47a20b2408c7d11022203415780e9003a0e5c00b83990102204a408cfcb1049035606a87d10ff30be440b40d58fa20c0c06a82f50f5e201a06ac0d501a2203206ac7eb101a03540fc88248fa30bd41be881f0d5e1f441c247d78c120bc23e8c34b103d1f3e32583531e79) (ReplayFast.packedGroup 6 0x3db667e8f3f07ae3cda52fca5f1ffd3d8e23e847b1e490fb61f6853c9ebb088411f83a9808a0ea27a6cb1d1e993d463c38cc516253d36662915107753d060f080a710813cf66b785009e6311bc1cb450f867a064c28783389e5f0db4420802303da04bc179494d8d3a42aa4a3c94d05f2251a0b5c40b02d50f167bc83c51e9a0f2c7b44305860a0462307c60f0acd0c161848305119d3bd61b581ec8ecb1d941eb83d51ec11d967c983d30ec933be67783d707a63bf2677cce707a233ba756c63122e618da754c18309ad17b629485330bd913b627683f09cd3028c0cc83f097c3125c7de493b8d5a18bc3488be0804324ec498892d127a008449b4ad1800e2b440f64be18d5a18bc5f08e689d2f3cac68083d51e8539a634285ae97132e243c34e5f87aa335a72ece93198e0f547464dff9d26331c1298dfe9cab3b041e88e9e9c9f15142a08ea29c4321bc6184dfd8b3e0bba243c487233512c623e84b093a308345d4460192d2265c4e0860113a1377e90c88c49baf17142ed84aa9aeb1a146ba4dd193ca18ba3cfc79f1099361684286310c1209126bac5810b3d35be32a91529ad301ec5184d5b832607b4095833e9a7f0fa47e741ef83ba07bc08648af915e3f9a69ec31315dd34762e290428f0b1abc3c24cf580ba08f2674c68506560bca65ed0151ecd32ee020925c97f3199c5fc4c93821204040f64c558b3e07c257cc03700fd243e00c8af88a73315448783d50a71320e00383bc8087010c7df4c63896e49f262acd6f1aee0f3c63f4aa9a02a2aa2629c13500452be60088af88dfb1bf4307853c9893006c7fd4c3989b23e9c2694c1ba17e19fc8284c17802e29e2609c48912ed303627391d2981313dc8e94c0788f211f46c24c03825a41ba5ffcd3d1a8211dc69f4bf98cd607c256ccad9080d27be50188f505f227ba5f9c781077d18463088dd9192e0f246ef46118c220f541e38c928c2332441e78dd08b3f1844306853c8b37167c2cd84230739280650090868c53188c31481f0964316d45904be78c4a18b40f84be3897a07c25eed09f01a92f661de8c5d097e40340f64bd38bee21bc0534bcd9dde3cfc30c8f4097930f447744bb98d061a542d34aed8c323cb24e9caed13a63ce41e38f2e971720fc58e4b7791f20cf25bace5d1cd107160e28f511a220f1c68e438d99762dd41c68cbc96eb0f1c1e48cc096d70de45e64b5b9de233941eb8eec95df279431840d581aa2bbc78f4b479b0e320c6ba4b3998de31a22b1c5631ad12c7e53c85c88ac703dc0798cf88357158c0d54afd8d4e19ba57cc01b13ed2bc6342867b0c6105ae0b581ec95df3ccc1ea8cf4858f0b1c29e4aeb8b8a14f2568c4bf07792b161078110957312842f84a979aca31f41ea8d6a952310dc4da4a8580ae4a3a53fc127004529ee02891fc94eb15342498af891132224432813d10d529be82d91be94d3135c665905894cb046492588c494b720fc2664a53814607b2526c1dd03de044251ec27b0b0122a602988a9010128ee0ce81ec945f278482c4a1d855a0ac44af48d5842623524accaf720b11dce8df87730d952526578888c886310c450e450f8a1e0b32218c4311475216642c89c089df13bc3b8435f8aea0d7a476c335050123562b983930a8e16cc803900087d706641f580a6919b065c0c980229153031c9194867804e28ba430c63d13be208a42dcbcb0fe5214e4a4840684ff09fc0cb90b280bb017402c81ec826704cc2e58b3a909b16cc58f4827893a466a2afcccb08dd13862af84e1198920862648163029d1f4e01a82628f8702840f647858c124802246c641068e123202fcec71d460f541e38cd713be3ab2003c00700bd1e060038a6e8883001c2204697800e411a349c00718191a3e0038aea8843001c2104689800e219a340c00714c919460038ac48bb7001c81c45c5800e407a2d7c0071d5116b60038e4e8b4b001c85d4151800e05422a9c00715a114460038b5a8a1f001c2e2450d800e44b2252c00710b504b6003812c88af001c4294447800e436a205c00720b90a7e003829e875b001c3e943a9800e41d21bac0071099098e00385ae83e7001c7eb41f1800e1a5a0f6c00703e5077e003805f077d001e0f8850f09a607b422b85110a1e001c5e783c70a8a129401881f100ca11d424c8485177a305c603874b0eaa1d442d9811d0eea1b943d2878509622c7c7f481df0bb507c60f6839f0a22143c0038bcf06ea30220f6c1ed07fe1a4c34085ab03da07c420283ff11d907c60f681f107fe30e20f8cd7d03db001c5f391d717a6375c0f88bf916ea143c28884d709a6185c23a849b090a2bbc5f1811d08ae150c1e585db17ba1f0c2018775157211540f6802d07520eb441086b483e307ac2878c5304c507b6047808d180505060c08bde800f05040f880070d02143c347911503d9079e2da82d5184e3f543c2400783e20504340868f000e18cc08c8bff08ad001e0f881410d021a3c3188007092e07c408c84570c322f22003c0070a1e134c0a081f10d121a0428781e70d1e1434319811918c62bf483c88d311ae236446a840b11be1e0462488cd235e0d4c19d440b8a1e143446988d7088e23520f8c45703e2314c0f8850f2336098e2698be683e3143c13183d503e1098e24c8b8a83e3134c54241418282115c349868114f6169c6ad41df83ee)) (q (ReplayFast.packedGroup 6 0x42f48b18c3b0a7e14ac2968ccb059a28c44c284b30e260a0c1408eeb180223f40d48c948e270a2c1a09071129e35847838e191c923b3478d87131e3128c689884d7006e20fc4fe8b7d13ee27c634691b0929f40dc4a744b3896636f2205c9fd2262187403f80850216003c518830507ba00dc8b18083149e0d2c25589f1081528c65be8a0a91832df41828a0a8c3b2df418c8ea90c391a4e04790f91775187618d8369063201fc042810b02062df45a590bd134614b4239c4ab025a13cc23945cb927a22ec0c589308a6b375c9184333a2620ccc4fe80850a6a18745d585ca8c3b30cc0e083dc8b9714d484e8535060a3a1229ac33313fa30cc03f80850206042c01a808300a614342e58369081606d41c4867d0d5e14d418c45cb866627f4619807f010a040c08580350106014c286831b062a182429ac83321c50cce822833289d724d428c893c8667458c275861d010a01fc4fe843d066614d453084d30b963c0c3498643217a18c429686830d4e2c648134693895a34dc4608e891b3e3a2c73e87bf0e961dd44268e83096e32022e5c4eb010a01fc30e843d0a6a134c5308333021618b418a8369071213be03f810b02063f5401b90bd14620a0c61d8c4d0816426493184ee8a6b0ccc45b85351e062304742453586660c543578b090d250cce03f836d0a6a134c0b48f750666332c7f9909f0b962c4a199c36d00fe14d426981691eea18243168333187b438c518433386da172c6268b13187e0ccc5f9453580fe14d4349cbcf0e1113be277869297130c0c469453586da05a47f38b890b963dd2275d16300fe13ac4fe861d099e11d4042843d179e00dc85e8083187614b402981b1059a260c7818c81187a14d48b5498380fe00dc041805313fa042c081862d062a0e241aa84f3130506c6085810306da18247978f7503620b3c197828a89d7458c4fe861d00fe021408584ab0c6a45a485e8a310a5a015c029840b1e0213aa30ec61d09b23f54650461da2c61872650ca4d1d8128ee7d685c1025f04bc0958ef505951876822807f010a042c51d83190c3a00dc56c8305203d2b661b483dd20a2293c1a5867d1941187618c861d023128ee51d80370106015c7544a4d823215a449f4a3b86da01fc042810b020612ac0968037217a020c296805708162d2c275c4eb08e5260e1b4837f069628ea276c9831c6901fe822808520ca42f429580371faa401c5be904900fe29345c69233208244c4041855309da442c31cd05b127d13b61f88fb709ee298456c407fa17a14ac01b90071faa18e4162909100fe0dbc3ce84ed20ed42ce3538630a00f00dc8038082a1631a3433f8eaca15b17042fa50ab935e234c1818938a143108c00b8500a13b42f42a78634a1232df488582c4a10b17d4841d2390b8941e606e8ac4a0ef0844205500780ae18f2236c4e708d934de8038031005e34da83ac57514dd40fe315903ea0cb27f401b8e94a0c7108c53c505d8416300282dc9b7055625a2824d045080d10862108585053d0c1618288bb126a411e1838118a0832df41e24e559caa3ada192c127064940ee49f888f055a25a27e5c6af0c123f2a81cc57d0af618a217fc2ff119540de2b48a0c95df1a9c5774c5586da315262fcc5f221530f67508ec91b5630f473b4ad9a4663edc56c502b88fa30f27f2c2771fc9214e298852b10a5407e5be8c808a6b09446fd8e011b1a14d47064a1b8d2a0fd4280901f14352b662698ad9099925c64b88952866b0a041b581f1066a3dd2813c4750c86134c280901f897613ac7ba501b80ae30fa48fc6850cf618ba47ec8fd123d3a564378ac4981b3a546d0847d1d19279e7db8ad891c7303420348c19182238c4f382fd11a5403e80782511ae5403e6c68e0108f23812503c1dd0385267e503899ea017215c15350079a9e00b46d14eeb9dd63bc41e38ee8a0071a143438566920308e443d48fd91fa0aac4804fe98cae0ea23eecc3b0fb93f9611d853c9fb310f43a04fd78b3e27823d7ccc50aca1eba7eac66301093cc623a8f309f8f1c947e391a89f970c3c8f24a8b83b2070a29ac47d0a691c36295870c930700bc54548338082260a13fc1fd201d037e06f827e8c9b058c41941958c9a06521d4c22107511ae610986b8875f0d941d74aa58a922a927e0c849127d3efe23a8a2a9f7b12248d14fb985621462163c193058d1c4e14783910ab616d438948538a6e214a276c4ed080d3ede20384f307e11b9e2e086e69e5f438c7974b0390820bba4c1c9831605172e2e5912311851f6626b87d909b10de626b837916253ea62cf82f09f4f26b4875895e9f4b0a0c92c4fa384f20cfa5e4cbc91de10b1e163833c928f04bc0f648c1928e23027cbc02f1f2b2dbc241900091c70c0c17b88e29f273bc473d825919c93e0e02485571445328689889fd0106135c2058c4d23a206724cfc99f1d0925ae650896a88bb11746264aaf936a2abc4d24f7f859222ac165492391f22ee22f5c5eb10a1240e4818ccf12450b1e13d82c706750df61be899c9efb20fc2644f7b850a412c7f74f7980fa17dc41f812d099929de3548a770b4e164400b839c977302841404693825a1a4a1d6c6a91772456453b8b1f075a005a0aac28f02a93dd6085810303d91bf637e81f08f1b1ab453b46e78b7e04d22c7c05d048105e6101878c82bb05740bc858f0dcd) (ReplayFast.packedGroup 6 0xa8437d82a28ac7158c3e142cb961a0b2a41ec2c315cd11863ed84610fd9119e3ed84670fdb1fb4150429d853a21ea19bc24d04b232d2092cc6f107a31a2004c03b245200240928336987b236c90b89969877370c6e58c3787aa323a61ac6bf213e1f6c6bf82a0986701048794c2387ca195a573cae71771167e2cf898d981e415c09182f292330914188824091730ce41be483d828a051c710423d9802053c420812705e50166662823d131a0164216437d907a0df48bd40e59172344c48c40e181c2039260bc3b30c1d302659584c8980f065416441bb837606dc0f64c03861e1362600c01323092ffe053883e9773210417946fd9fd2090220ec2c90d2e0b2c041841d2471171e33e86fc86732f2c3f98339066e171c89146fd8d0a1a3437e4ba5859648e434b4b2b8d0a1a3434886fc825f04bc166485b90b6467a58ec91313c60d1c4d348b191623d946f584771bb1242e68f890b1ea60f3c7b84b1999ee0f5479a49ab97fe301c4d58d7a95b31a845954a8b9dee11dc785498381a62e924b0c0f31e2505063528140925739ec67280f31aad07e6223898503f1246e7fb878a919700c40158c8e90ef213c33745638ac603dc07c8c7c8f87353474780f5198d1c7e00a82ce85331c7c28f409f813e1f0a0fcc4471181067645581df077e00640ce414b8532052c0fc42fd9236099c43b86ad0f1a45642d388cb0c62164421182fd12560bda17ec2fd04ce21dc35690950cc6246c4b58b4c9257332c269491b90ee1e3435691590c62169c2c884230b2a099c4658b0f204a07645cc835706d2153c10f8fef002216fc2698bf309990bf643b82fd0892332c35686090c62170431b8a210bd2134a17ec267163221dc3c686ad22b218c42d3859108462b641338b9906962d04043891b13fa260c495828305123fbc4b082fd0b7e15d48078a8a96330bdc48d4a9195222212584cee919ca0f547784ad98b22164c60b4a4580e6081c849908693fb250c499893d1006201448788fa90ef21dc13389fd1752076417f915905e127f63e38ccb09ae232a4cfcd5307aa31e243cc99f0f7d21de2d4842f04ce232c4b58a450cc6136423a891b253e2b641a08cf122be21dc0798ce7050627f243bc87720e221e256cd29f04ce16a44b588cb0cc6246c26c847508760a2c43a915f15b213cc8e94ad99ac603cc6738c7b186a33aa522cb9904ce25ac46584d908ea4a7c48d8cf122be0a0c4fe8efd19ce384c72180f31f0523562ab88d493fb29144fe4a8b805e2b02522c02f146315d456049fd9c920f5465c49f783d23d024f3c47719f525864b0825b049e37e24e3c6850acd267e7fa8a44919716a44658c4b1a31232e8ac8b830b52232c17f8ccb05e2346421d8b1c8bb7112417b446b8bb611aa480c5971201261613d853c9307260c12482551949260e664824f1c01256e21d88fc85ef0bdc8b547c58cbe1f124a3c3a90b1d23f684f88fc921f163413f48fd99960eec58e856105e10aa62d082a887a734941e98d2d07a234321e9c3d707a63da2465cced20123c52154c0e705512306851853c85fb0bf44ad825b049e351a3eec59f05d90bf66b08c7b04a6351217bc2fd119e0bdc46542fd86060bf44c5471381060b3a328cdcb0c3b0f2c6e2459b8f3a279a29acf3d06b914364f4802289df302420341bd83c22a2a0dcc1bd037207b203fcc3700fd12ce0cc84f085d70db404182ea88e31a346ba44578a52425a17fc11905fe046449883011175102e4f082878cfa0e120dac2cf247219420d8c4990be505e601180838256251a03fc08306d205e403f8085226227f40858457036e30ca041d04502f200d414381b100fe0214085810302f200d489889fd010630cc029850d08164274250916714f23dd448781b5217a0a2c2958280881714d40d843338b361eaa0d8c179006a06c4143c9fd029d06c6182831b00fe0214085810302f200d41998b7d085e3f544fe8c3b010630cc029850d217a4294419853f0a5612cc24584d7189a1a3434887ab1eea26145dc871282f341148b1840b02f201fc26c8a6109a6021408581b106d23c0c3578389087a13ba0d8c40b02f201fc26c89fd22622984269808516fa1f7401b90bd036220fc295852d062a1334318861d08e21a9c7ba819122460d7414347dd881605e426c89fd2262021401b81b113ee0c5453c4309926a41c449e4179a2c60c240bc840b00fe021408581031faa18d418a83690d5e18bc30186071806172e1cb89ca86133f5404281791846102c1998b7d1696182431a839d187a0b7c79887ab12e105e60bc831900fe0ccc2178065006e30ec4cf830882f3458c04284b302f2414433e80370fb905e67ea807f085e102c5be8b4b05ea04645268ded1ed23e7423e88d3139205e44e344b386362302205d163081612cc7ea8333010a3c0c2e586388c3b1a4434186308b97102c25989fd14f244c401b89f68967102c04284b32262172c61189828b97102c29ac085062a06c64fe913100fe00dc85e8c3b036112ce20584b30d5e27f41b485cb22c60e7429a45cb8d5e458c7c044b38816021403f8315226227f42598037217a11a40d8c8410a5a06c2259c59b121e00dc43d440b8816187403f8085021612cc01b8ad88613172c08c42ff86120bfa259c40b00fe135c4fe91310c3a3f54042810b06662df42178305006e))))) (q (q (q (ReplayFast.packedGroup 6 0x6060fc811911b226544ea81f7030107e633181fd0a2a1e643ca872d0ece04640fc8d13132d07e64628ccf11a104d620e84f3065613ec09a84ab024a41b4637825f04360864145907b06fa09e413d81f9064a2fec87f802307722aa20fcc33b0d0a247c89d4135883a121408783f50656049421e84fb08ea10bc8368c6f04be198c10d8219051619141be827904f609cc09a833103f2168c0e285391216245c30841f98cc62f9c18b86b318a904d61be8663026a0cec01186850cf61a1c94182f303f20ee4300464581d22a5c74b8db91bee19147968f291c362354790464591961a4c58c45cb835235e22b6cb431c490cae20e84fd0655013e1c8828f009e1ae2195c32b08cb0ffc08744618f72147a195c41d06560e04230820f021a0364637906d157e13ec2798d1917e60efc1a5865688c30cac1c0830d083a083c0868c6f20da404c242820f157e198c10c834b10de2e9409a432b883a11942558c6f06560c4448f9015067f13ec7d2432b883a1194255906d18de097c33183170cd613ec1ae821b04320a0c674846106560cfa29ac4b71025119612f82831e9610740878465099e0c44278c42f0cc610f43004465883a121412f846505063d2c1ae831d043611d4836866301d20c5c62684d719d23aa425684bd0f0e1e040f882c30a7a024c2b68d3709e2358c55a83a3133e1d2c53787751b2a213471d44f19c6e29bc6a7446589f61076637841d18d20d54637841d18d2337c1ad810f085e0bd43318c4513b5107620e853520da31bc2e5820f13720e240868abf01b219ec087919b18de0864437850107ea13c42328625877a34622e5c41d0a6a172c188919b123e2bf40878c6f0a020fd42789015083e0df483d45cb883a14d412f919b062e086c2e586630d660c5c8cd850120f60df44978d43166a024a2e5c28b20da490c3d586250cfa41b4179866309ee1fcc2e546258cde21dc32386450c9649fc8a8441d8a6a1074188914704360a0c48f810f18de18941ae8fa5202a3922312c39d123e1a9c6f68dd0883b14d4087919b20da31bc12f866304320a0c7a58625041e2aac186901107020d2c55f841d01b221bc68c8bf3077e04d46a684650cad189618b810f2336097c29a82831e96086c83686630cd610f41fa847105e618941ae832b8656024c49746258cc613dc5fc87fd1c15185626085610b86185229ac4d90c5a1894188825f05ea14d408784d3228e466c637821b138e12dc61d85010caa0df46044c3b8cc62bf432592851813302461d49c7a0da198c2669015138e140420f8e12938f490c4e3453589b2189418882f5228e466c141810f09a631bc29a84b7197239241ae4cb9821e0d042178659197203a44d588bf1162009c1ea8d9f181237c439f8d989813198c6044535a0da133480a8d470cb214d26a3c0e91a8d32e6331913698131d245594adf8c6a2b7c2fa49558a6230221e1c78722a20f0a335c66b1899112e16a844a91db36ac65c8c8a8ee302843b8857d11d9253e1de908d077515a64a7856912a9245e0d4865f122d392632a85009c87197c71ac5751295388629892649c330df406a4e13a50a0352705c5010cb203a41418d478c2214e40168d469c0f368474884791d1938166c88e2908f2388a5abcb571fe537ee03080229bef2ad42a085471ee137b61fa85809b4f14a46d346558caa44026f5cb2b099937a6698824d1965347e68f8cd69bb32ad46cfc5431ee2151c7b745438a82150c7b94d8d966e33826bfd0fb01a935ee7638d31049638ba6bacdab07aa322a6b1ccd907aa3b224a5c5471295358661f88129a9b07bc6378c809a8f07144858547038a14e439f838c99eb197c0e24cb5936e14644ed4a0d86d231bc8098cf48ad315a45064ca78c7641b24aac51912a9239e2aa8ca6912f0cec3a28cb4840b081444b4899840a239c0ff88989a8b3a9471b8e71166e3a8a50ecdfb1c16383459b8df6855728741554d43a02e0b8c20f4d3f807a087a69ec2531d91239e102889711cd271e33789c710ed34962c687ca9a3f32dc6638cd9166e330a68dce59011a35e222fc01f08be3df2554cb4b155134564d78519139134361298e049a0f31e41298d4299e30e3c1c88f48942b1414284850b14290b1e00f82c70501314e0ff80fa93bb27746294ceb912e26d25a6ccff0496387250eca1d16990aae43a8885055621f2673c96d055e26ea5a4c2c1169109be126826e982f167460b4cdf818641725ecc05717b12f4e03e8bd286ef150c1bb4bff85123dea566c6af1a790ebe1c28acd070506060c083ae954f07840f48bfe831b30040c68aa6828f051c0a2802295db2bb47944a8b95163c42506ca390a322832595c67d1655225e103888490e7052400f8b0282a301040a8486d9a3626da1a1c083059103be077886d112e0d0c43940a7831a029a213cfcf084e16741e04cb984a6363202ccfb31f7601625a4cde900450a76118829c90f708c443d460b8c162082122c87b0489212e4258f269677005459d8533169132d6801853c86570b8c19581f0994303842154c9584ea1fb2641c02301c234fa344c6890385320655f8c82933f267c6a74c7b80120df2626c3810d6530d607391ac961b0f1c66f47db9a2a34841e38d068df71e1c7a640e78d7e1bea071ce0701c6039c1de47c38fb643243f646fb986a427c29491b68547) (q (ReplayFast.packedGroup 6 0x1d2c3818b4314a51c1614483a50b0a02ec043904500fe126c83d40bb850a0a2401d80bb2112210433e867b05e644ac419458581960a142268289074a13a469f85290f5e3084173858518861f8435f808720ae04a4822849b08061c141e247af949e0e141d78c0f0cfa48d21d2d045214a0a14144803b0f5e0e941828ae30196303c4394ae380fe0e2c065898d98f62c221d2c7af214a18d4304849b007643cc1d28b028f5f0c6c8c3898d09f61eba4c6c31b0c12032c4c647afa08a01fc14282890196415c63d864d0f5e0352529ce771d8e38f459b8ec8932b10ec2d4497d96d6346245ac3170636097c11e485f8cfa1a1434689c6889b0a24226849b001d113645a81bf089a1a2c34181e507fa19bc8d94855863e25723d9c49f23351c86635865f18c9113634a86830b4e0a14144803b0e42268c22680c31fc2003a226c36d1f5e01141b5836f22ee1ecc2268b871662217c5b1444d808a1a0c1b6869106de0da482c917f1d5a2dfc5b08b2d17022de4727855708991ece1b7836922fe2d92390d0a5008a08841339181001d0d6e4dd835b121103065dc82f3018241b230dc2ab0b97198c49f418f93b6198c446415186d6075c0f1818f02a1171e0178854809b00c4026458781961e722b8d001011e462a286cf671ee611ec6ed44c581ca0c6a255c5cb1bb5111e466844682f346f4052817888e312642fa42e981060ba4286871285d3020c1748a5300450bc692488fa85db3e4c12b825519fd0b662d9897c85af171c26242958a9a12748a5406180c232fc16b82950aa209947228261006e198c06382d90b3e451c8ae42d993ee11c4178429580c232fc7328e5105b23524083829485b3018465f8e6505ae09841328e45006e02a41e38e5b1cc60b642cf89f717e90b66132914720a2296c33e84ab13f10b5e030807f197d0a4e063828a80c33994030904505ad01860308065167a099c1498aa885af0f54728406180c2396c1e78e6480c315940308e65077e10f41eb8e60852b0f4473042939cca0f547288e63093a02da0d3c1711165002e5f782ec8003000414482831dce355473c8e410aea002c671802701e646fc36a87bd23223b92005c0011dce0a0c72085750512355473c8ae31d9e3b9417d91911c221ed42348fcd0b0d00067728ed315c63b3c0008d551cf20dcc1428e410016069c76d83d507a20f1c6718ee31dbe041c47580e71c220a3c4af41a7800210146aa400b97320e0c3fb838503b219f4177915c800300045758ce301d239e407b8ee31dca0ffc76d83c7132a3b7a000cee515c63b3c00082571cf100065758ce31dca3b4c5718ecf173e2e74000800b04c2186c73c8e110e361c8439185570e061b4c3d987bd045608b4149829505ae0b6477385412322000c2b58571034a069a005caeb00fe338a000ced30016000405886cd0e3a186e5718ecf1cf20dcc15c41a7834e186c81a4aeb95d63b6c1ea8ee495d739e47698ae31d9e0dcc12a80f3004e0ae439086d316de0fe47704ae39dca2b1c67183d507ae3b6c1ff8ee2958f099403f45238a46473a04bc26700f600dc2948531012e296c7eb8fa9003e18ec91940978a6214a41338037228e29e41cc859f0fae3f5c47e809724652aa613280e493df198c6658a5b228e133c4f74a5b8cc64572503c8fb069224d219bc3371c6127364618b131efd271e0f884411399265602b8ffa92ab12845a84929808219aa48bc04122e9240e0478baf0906435a46acccb198a0b42468cc0120f9232e4698119060e26ba462d24313b103f607e8ac711310e2e33e838a914f0794503444d8aea113242dcda70a9e2baa154cfbb055216845f190fa89db3a246a584ed1cf920861e78f488ffb18ac89247cd8a5a14a445344af872a12ba3b5c69d168a0744890474586063ee2397c31307591bee3b587cc8d73021c6d446938b7e1cba28bc66310b1080e03f810e82eb056c101851702e919ae24591748c8f0efc68c46458916021a26fcfe10942137a307c49122e9176e2ed83048b3f198c54f45798c0e296a213cd17084d157e33188748abb07c417186968a27157c42d44bfa21e110a0d5c4b70c1d017602e81aa895712fc26b4465a06235ea227cb4d04b209346514147998a1bea072c0c7021e03940a38311085e04dc17a8663187a276a19fc67d15c5051e07280c7067e051c04384d9041e41b46378b410082466c33e91751042320468c4147818e0cfc087820f021a037406b8c6f20260c340728cbb028e40cc33d9265093614c40ef927a883b397c751414781ca031c19f820f18de41b40a3821b20ae0e042328129089e107468c444fa0fe039220ec10d01ba41b46a6895500b50cfe06380e5021e41b421e825f00820c5c19f84d92336471487983c31a310cfe072831704be031c087843d20da31bc0a3821b181e310c4c6859f0f0e0f0c3a284d7067e13ec1be9272867f1a1419f41478aa63f6c06b8146866330d4409432b8aba15e2192c2df025d07e606d8b908303181c3ea413587fe12aa072c0c708ca0392092cd751b450396195841d026a083c8a2830d20260e2434c867d0cf6043c21e84f301ca12ac80a8c6f021a035c932853103be3462072c10d01ae0334092810f085e41b463791b1089e0e9c0ef853101ca0aec93240e58302198c07285131251039633187990f2a1cb43b380e51205) (ReplayFast.packedGroup 6 0xdf44e780f102ea2d4c632854906de0dac8dd8c29050a2b4c0478bc703ba067c48185c70e4211d411388d1050106fe078817506de0dac5a991bb18520a145698bc7139e0da40db8aff03523194481865906f906de06588a682eb09a4078804506d60dbc5bf8bc7051e05d405485d910aa2e5a0d0c045051e0dac1b7883910aa2e1a0bac28b01e3273c078802f16fe01141b58369050631945a9854904461c447e686d30f6a46248b88a9881e30a2456940cf88fa079a057c96f0a0501b62f9891d0c5101a646690c9118100a61298175034206dc0148069225619ec66f8ea3069a2c3c5244069805201a40658d7880d3068472c82531e560bd40ba81b7005206fc76c88c300d601b41908f731ece16cc6ed811d0a1a067c10a8f6f011a00b45b981d50dba1b7c02387030eea1b3c22a80af01d2033c57c8d1100d203c416e87d1126106fe01481a11cb205d41298f2b063e01b64998ea300da0a2c061888280db0ab4158895d133a23744d3406ba2c200548e14029844a344401482531e5605d40db8f6f00d612ac01e8ea304b224cc1a3894322c2231449f406b91f60964751402982ea01fc0db82531e5601b425588b3036e094c795806d0956068468d856d1bb634440148e59042a05d47b5862b037e23ec486848500d60752036c56d0c2e06dc6ed8d110052068412981751cb208547b7803d1a7e3a8c8b0853f176609640df880511f624e445d81391ed612147b382d9094a01b43e483f70d8602547ac456d84a605d40db8d1106363dbc861856d0cc629322b6cf2b0ada12ac751929f207515b645988fb00e221aa19ccd3f05150b7616982df0ad906fe23a83390a1906de0db81a104a606fc14542438176030c607422582ea01fa0d0cf6b158e05d41428f6f038a06846ed902f0a52449c112819f20fd08966888d791d4603cc12c8529139e23ec43a8c3118de47dc02d41a19a220a146bc8ea301e635e41298f2b035204dc68881751ede09640d0417584863964112826502ea097c712824704a60a1416e44e189321ff216ec1371e5612ac6bc8d1100523dbc2ab804904260f5c7b080030d961c0c88f82d307ea3d641c9808f0d6a046c08e8cbd1db1090e11282651a223dbc12f8e250aae01247518247144508967b7825f1c4a09946888ea301e603e46bc8f61050a396414782250e0e1c3c16e41759bb6086c0ba89cf04863daa26fc0c7050d090e020862b0942137c42f88b482eb376c0ba81b7a0fe3daa0bac4ff04ca34447518ddb139e2aa41438d7901e6094c14580411e560bd42708893036e15bc12187191102219408c8175111915be442834511060cec1398b0f22fd138602081270b6d094e1418253158e3442129c2531c4a097c03284e10389094e1448d791d463dbc12985570092379472c42dd8e4a0fdc7ac41d59ece14341ca811d130d068647d8b3910e9022e23e8031071e16d408d85dd164a12c4026865d0cb61d2c3a881f7034204543d28c2718ae45bc0ad83270bfa1ce439d87370e5a075433c82dd011615bc19144838ae6023c3bd848314d52cf60798f94966b00b4014803118fd2cb67b18ebe9657197c2a38bda913312cc28046fb8bba14944a545dd8a8e17748458b2484e3197c2a3857515321ed47e6811504e10d7e18f835e84e316d413843298df6479a164c48909b104ae33182c906522e940958abe8ecb11d48d286428d230dac6ad405d8d22017222fc01508bd12962a88764889b113425245438a8a150a0cbc1971f450816102889896330e4c6784a1ba036286a0cec5330339143e1b5850e87d700641f54b0987ca3f62575c8a318dd2b8e4bd8266940f039418a45698ad23a1a25ec4bd01c50b365038942846f3eac29e82370599297e59589e509ad283e06d900a898f226c3a0442981b6217220ac4c9098e15841df43d3840e42bc07e40ef81de10dc20a43b3941e16a42ce8741076610a413283d2885316743a084250aca0edc56e43b38b3a10941d984d70b3a3f3c3a0842914bd2b767fd826694bf076c8a2917e87a70f4c2028add111d283e2948d3f209125260168a6b0352003409f40979292377404b8c9b07aa37ca4a4c949012e326a4a4cdad1be625246a083d70802379a4a4cdf31bea150407980271f2a378c1f9894893df152452f439b88120e6a04bc0970cc600dc57190cb1bc1025e6f9807f04ca09846e08ae31bc2015c7fd8a0f1bce0f4404b8ddd1bde0f048cd847513dd283e03f82611b5a2b8c6f080571ff6040c80d82a71b26283c4b98d9a941f01fc132826115c6378402b8ffb0216041c6e080370506373c1ee8a0f153e4a144a2800a95c737cc1e583c71bce0ffc6ee4a1d848e01fa4c6c26100fd25361fa8fba92930f5c6f342cba02a0b2c5fe8c0690e7165428847e1868a1f82420cce711251f864ae82af11051ebe6248baa8e0b18fc4a64433929210cc21b89be816f128405b458584e645fa1d2c83f1bd50a1e2029187037e126c201905718920f4a121c30d20ce27ec607830d050e2c0a05dc1bf1a7e14b405d8fb10a52411403f90a5253e0a1414480871886090c27d83a51cba1614151903a8b0b01fc18a82f713190e9604384fb08ea01fc63d82a32076347c6a283d514a502ee69f853f208a01fc852929f050a0a2416983a50b0a0a8c05d8c0f010e11d4382903b1a3e351450e802b0746))) (q (q (ReplayFast.packedGroup 6 0xcdc8528c8712ea0fd4655400d846a02ec00480c1004a088c6f4844f005e02a41238b250eaa1b9436a8243066e429464b8a0514d600340a14243964a1d3c3dc8ffc8447009411a8cb1017600240608465164a1d2c7e682230506330211ac0bb01820024017802504b203cc125824304b2092c07982351b22113c0d48e2f15962c92124c65f0df5090e7178b250eaa1b548df82831bf108d60178247214a38bc19b8b250eaa1d3c36a87b9237e37e41418ffd089d02ee0608025048e02ec12a8259049625ac11a8d910082429419b84771c5619ac7144235873e04dc23e8e05066e094471540bb8182009405d8cb1049225ac11a8c9708fa11e419b8d2d04a234a211ac2470082429419b84771a5a19ac69440bb818200941238257049a25ac05d8c870082429419b8477195e19ac65640bb88fa11e419b8caf04a232b2004c0c1004a091c05d8235048609340048c7708fa00f48b08336848708d406080bb004a091c642803d22c20cdc26f847d192d08d606080bb004a091c8298259049600f48b0833709be11f46c840c1804a091c06082590496411471140c1804a091c060824d208a3292060c247208a343a05dc025048e08d4129844f049e00246428c97214a119419b8285048636346604009804a094c227824704ae09344b58c77190e02ec12182850cc602e406180c100124a12129c02504a609341448c7684a70a24642424f846a0094123824f190a00f42329161066e0a1432f8e351981093e11a80250a8a09345de8c770e9e1ee414284651ffe327211ac025048e414c12c824b007a0a2470e8e2f22c20a1419b8df90cbe2cdc2ba8e0f0486252c6c84025848e0094822904f049e094c12d8d5305120a1401e8ec71bfe38f48b08575046a294c32f8243129623b212dc2531d8e096c6ff8025048e4114827824f164a1d543a786e50daa1ee413788ed214a3ff411a426f929206a4620425b84a600941239045209e093c763802b050628c471e4253804a091c82283d5209d09462df8c12849f11d4012824f12d6094c476847d08f208d444a826f04a1094e01282470082429411a8477112a19ac128424f84b6093c70442519a1a3af2012c247193e3354128896b208a33241298cd9214a23b4012847508f2334c668826f8b7e25da012ccd719aa091c1298cd922c200f46838025214a23b48228cc904de37fc1418a31196d09be123904519922c943aa86d50a8a06a4535800d0099094e2e7825311da091c8228cc919ae09bc63c8285051232dc7218dfe84df091c64f8cd519ae4114664847d071e155c592874b0ea21d3c3d287b904de295465b8283165637fa137c24719ae41146648b250e961d3c3dc82bf19a214942da877b198637fc4618283063a1c2c65b4253848e33548228cc9046a01041298cd704de341c592874b0e9e1ee415f8cd10cd60ac215fccd5193e155c2578cb705063ff46ff42b1848e4114497426f850a0a241218d1e84a7332423b8cd30cd6334211accd91a7a3832114c2790045089612f87cd043d064e4a282350325079687d864d1bf505e66e581791b9207941ff8dc282f308940f28dc302f20f2c5418dc4844b0f5c64741ef9f9a1c0c13741e583ca323c6e583c71b8a00dc02b81790101079e29e82810c9e0b1a0f2c3d51b9505e60f28dc31b9630dc0078dcb1b9a36840bc809703ca370c2a48663006e01fc123821b155209846d783dd1b1e186454f855705a615ac3d487ad1f9a1c0c3dc826f04521fbc6cb828d1b8e064c8dd41799b9605e40f38c8e82f305e433189a31b5e0f7469341798cc6210c0f782191b96079c64789a311ca01ec6d78a9f0c12278422487d7003e02e406b91c303b20a2c0bc89e883df153c85e8c8f1b96079e0f283d51b8507966e580c703ce323c0f28dc90cc607bc1308265246636bc1ee8a9f17ea19420f7c1e7191e07946e48bb70c39079e0f2806524cd07960f28dc503ce0f3c64741e783ca37146e685410cc601fc1f98265048e09846e38daf07ba363c2b98a9f0b060b4c48d41e58cc60fcc6e38401087a34ec0f28c8f00fe09946d783dd11fa2a7a0f2cdcd0a82009c59e8da083bb198c93041d591be0d2445940df84e63f4c34380de837f09cc3e1419384f609e47eb40df84e6037c19e81930432008c0dbc2310fd903064219033063219f406041a19d723a048e48eba82eb003c55482668227023c2b9910481e3023c638404587e610b2007c0f1008a125c00740f1a33601160788045139e05d401b80450226015c0d08b6306da0da42cf808083432b1c02280f1139e05d61ea8a5c808b1a54341836f06d2169c8bf804505121a5434180f102ea169c56389cf06d60da406183d5250a298a0bad197008a02a42ec82850cc60a240618175037d011602281a10d2a1a0c2d39197050606fc1b4800f06d606dc94241bf86da0da454f8ba0836f0dac34181dd03ca0dbc0db815f09fe063461c822705010116563836d06d20c5c1b7836b034246ec0788045049a155c4e785450c2e0f545468a710fde43742b541a1a32e198c1b68369153e465c07481a101e201141268b31155a1b445d841a1958e1a5434185a706de0da40f7917e82eb01140d08b2f057e2cc2078c1bf139e03c40ba8b53050a2b4c1b7836b237630a4345868318ca075432c866f1206129c0cf808683ab03c41b58bc706d2) (ReplayFast.packedGroup 6 0x4568f083da813b032404e82ff08060fd456d8ab7158615cc1ed87630eae1b043a587b51fd62a6c0948a411592124408a4129813a2b6c17f847508ee2b2408ac12916be1dec55840c9813a203c06484051051032604e880f05fe203406480991fd61d2c3ab83db07fa201a064c09d09be203a04ec0c905fe203404e88010fea12140e48115233620a208ac09d10021fd424285470152141c284839f1fd611f42bf874b0ea2139c3bf86b7022a1e9450f8817096e309c8b787f9029a23c20e4c0c905fe203404e88010fea12142a380a90a16141c04c812903920104393865f15d2201c1fc84e70efe11b440b84b704e220444718ca10b2a490c51b41c982522d7a04ec09d105207241fc880683930274414850b07be1d8c360886314810276017809c81930bfc20b854701920724017809d0606073c1fa8c1e839f0bfc20b80c90392151c18183f5039e141c2828a25090a30920e7c50509e6187422d41c987fe073a0a6c3010392074c33885fd029a44f41e786ec88b7142c2828a1508b628420e7c63b05fe073c20b465b887628d2322ca110c3b10ec51341cf8a8e142c57a40c98192105c17f861d039d18ee1fa8bd68c3b18741ff8be48c3b11d42a3850b08fa2bec09483f5184a2ba432f8b5f1785073e1ff8be5005e027462340c985fe105c2a38863039e032428583f515d22f5a064c1cf05fe105c2a3850b005e027423e861d07ea03245748af28c3b142c1fa8ae9183d17f62858509238d032623a84d30976191409481bb0192010407041cf85fe105c32f850b0a0e073c0e481d30a0a17f44778a1709f2248409e81ad0de61bac0b98073113e198c50c45fd85fe105c2838505087a17f427c89d48bfb197c0e781c903a6141446c888d12221f94039813d0dd1105e20b83ff17e1105e62d82ff0a9616ac60885fd189e12dc20b8c2d060611d42694417896e105c50a45fd85fe152c23b830307ea30b22d5c3c718cd160e5f583cf14cd15fe40788071052152c23e8303948e1d745dd42ff98e61fec181840117ee0bfc243c5ab07b50c0e63687fb0a162b841818a9507aa31845fb83f3090e466c6178c5108ea126c1ef9199012d0c0e636854106061fec285803700ae01fc1328261170a2ed459482fb16ba160c5fb85dd185e105c052857f171639a42888ffa8bbb0f7c2d5cfc30fdd160e3fd850b07e62bd46174303982a31b41e38bf71afa318217fc3f7185d0186046808f00c10be627e84f916ae134a150cf0305fd0a7684790130629001e00383bc81bf25c4452828d01bd092e4b785aa83f3198c06f897e82c7058c31d40df853a036c06f807f1fb6092c0fc8663018e4084637843d13262e2447a8a271426496c88b429d81b6037c03f8fdb049607e4331837111ea0c0c493424b81be198c4a94245848a234a118c20b1146041c2c140df8bfa07e41b882310682092c1a080df0cc64a12125c0db0416187c0618aeb0b0508c62fe824b0462098430f424585f2263a118c24b04c2021c2fe824b046208bc119861d01b607e41b8821b0432097c42e8245049a031c06d821b10ba17042de821920da31bc3738fa5053a0a2a122c63514f2134c85f8245050a1774455424b8c3a17f406d82a104960a0c05d919b20f5092e3d5865b221e092c2fb80db09a622ac10d885c8cb719fc34682650c6d194614185828c3b07e41b888cb0bfa1944110822f062e466c130861d19de41c230ec61d11e519460fc85fd0cb61eac346824b06e2194418b465b8bfa036c15081f906e2232c12380e923360a0c1428e7b1de63ba46ab8b250eaa1c8c15b4651843608642d79125177118764f6872b145107e60fc85fd8cc625fa0fcc5fd0c3a07e2314c4d91ef918762fe8ac718360a0c1ee45fd8cc6280a2eec43d2041003e0078a0680db003c036412b801e04aa2ecc00f10bd171e00791f68b8b003c4394473801e11ca174c00f05d1131600784c4813f003c04f45b7801e216a2dac00f138d16be0078aa885af003c16b42a9801e0aa2072c00f01c91576007855c8687003c1a1458f801e163a2d6c00f1749160e00786888377003c0dd446b801e11aa0cec00f033915be00789468adb003c3894083801e020a0dcc00f0371154e0079038836b003c0da453f801e420a292c00f1ef114460078f7482d7003c0b5450d801e2b42257c00f17f112ae0078dd6894b003c68e449d801e324a232c00f17e511560078628889f003c5f34441801e2f621bac00f0fa5077e00781de800f003c003436f801e1e021b6c00f08810dae007869686d3003c3474359801e17121a6c00f0b5d0d1e00785ac866f003c55f4321801e154a183c00f0a2104b6007812c84c7003c1ba41fd801e098a0f9c00f03e507c600781f083db003c0f641af83fa2e6c81481ae85bb12741ac42bf83d24a42158c00f013e0a0205ac201016909be4858cf501a9096e42b90be84af4ac40c7425583ee4352125c0130495094e18386a2849f097c10d8219037d09362f285df0851037e06d80de8497007c64a4243a13e0f3211ac87b147d088e00a82c11605050e007908481830ea413340bb84ce18ac0ba402587ea10b2006c4850fe50026123807f004a0304004802f017608d4006824d0286119451882831939050e012800d049a030411a80bb001200bc123844f08ca2c945df87550e9e32a436a87b91ffa)) (q (ReplayFast.packedGroup 6 0x1fc14e909f208a447214ec30f10860a2414e4243848e1abc2289045048e01fc121800888a3414422142f988b20be417a89d1161e4164228846105a20d4413c912a88c30bd44e882f920b2256c2d4445185ea114417c845913a241647f9915915ee08642d48023058210ec543445b85ea08641308a2e88b3456417a845108b216a417c89d12456256433182f508a223ac56e4459a1f6040217cc2f522b2114422c8af70d5a169c5c185a9187e0be222cc78d05ea2c7c33186ad0b4e164421191591706114427f821b1fde08642df845904ce2e4c7f683a509a5116617a8b1f09fe1e3435685a70b22108c84a8fef0b7e45645c191ad24a61334269445185ea274427f84510d5a45643c68b1f212a169c17b8591246a108c181445185ea1142229cea91a3111464e88304882f1f5c17b441588de332c80a43db929a110a1e9c5a101ce277c57141678cda20da0b1d06d02ce058a197c4bb09a50c962bc85bf1fdd0c0e2e08fee85c3097c66242dd962e169a15fc05108590406331810115b90ac63868fd6853f0df47774295899a106c15f429387e63bea0f6c43b0f6101b62a7806c83d31444081810b11f215b2036c66d0b8207a40eb81d900da192c16785d7003e283c85a81ed093a0a2a036c06d03db2b5c933406d8b82486c0f684e103d2075c0ec85110b82179c2a9919b00da3462138c66903e107b60f481d703b21274336828a83d3170433681e9147615b4170864b03da0cbc13880c718dd09c65bb807e83d3031c06c81eb0b8219b44dc828b15ae07a4325827b0a7a09c4353862b06de3462138c317063608644a241e98cda0a2c0f485c104e20ac42a9921a84e3283c06d8324841319b414941d3803e0b0414041cf9f1a3c347138e671f1e360c17d8eb683930ea4120415181a20f4a045c3050ad10016002808a829b00145d14129800a4532090c0050d8d045600286f88223001438041098cca1152082ca7f1605040602b82668193044406e8516813b02dc250854f0bb205440f18041010e471460084d909fe189c23882270b7a027404092650206434204ec5bd010e13fc1138c0102a207a485281db03c6499414f8266813310541de403f847e0bf201dc2df1eb90016002803f013a0262002c00507aa00ec06440058192001401dc403103d001606480050fea0fdc612848718b500160028101020a29b44128a570a7600ec53e85590252294423c8a73022a2a3a082c101131a032440c8b2707ee121c58d4101819204141428100820b0324201882a82030324080881116b20fdc2438b3e82030324283828f020220341fb8fc7185904062a281ef0209027604e8295019100fe06487f508022f9201dc0c900760a1c0848101018607f2002c03f000a082201fc03f0192074c08381cf000a04845eb814d0391048601f80c903a6041c0e783c718560f6c3af87590bfa04820e9c1d3000a160a104c5ab17e1073e06483f7007f001441483c7103d0016002809d0a9a03248a5840109262002002c0c9000a00fc20087f4807f0324002803f05ba02720e4c5fd162a2fac1e788eb14cd001600280999052100c06440058192001420187f4800b001423c84750132073c3bb8759041102661e481c901920264064803304e243cc40b42718192041c62482708393032420188248133100c04c4005800a1d2c35b877523da0822002c5070a1207242298451000a14841d1427192aa0272104c3c70bfa074c0648b01103e2c8c0838b8e83a70f241e38a8883930f241e38a89078e207c1e387770eb217f40648107024323ac59140c98a0e141410481210a161414279864502420fd418180c903922bcc5828a470ae61d5c3da9191160107260e48505027a23620e4c45909e604841fa82710192074c0178505124a105c0e48479183d116604e85bf09ee13cc7f7809c84e304840cf81d30a0e142428283f509f213f45168a25082e11e422c80c903a600bc0e48c2b183e09c42bb44598192074c01781c91849105e18180c903a600bc0e48af286070c0c20b84f9010d105e253809c8607141c28282098a16285c32d812082a32ccc2e08faf0a9e42940208fef02a24494188819320d504860e9839f080e048404e82090132129c0e987f50c4e188440f827107aa1fe441289c503e20bfe1ac86651fdd04860e9809d041202642538121102e049c40f83d505fd0486064880d013a082404c81d30a92129c2858303022e048440085bf09ba201c57486591fdd0c0e406809d0412026425385070a12153c2f885f30cb216c42df880108b211843bc42ff96a22092104c7f5103e09c43fc809d0412200424781d30b7e0e7c25b91cb080d09c61e381d2841303240e9847923da1b043a88b251019074e0e9919b094602720e9cbf10192142c1048bd707be15cc3ab87b503a508261fa882883a746445f541c9948e3f8c8d340c9813a032454d81c909522ada0e7c5b90242211a0e4c80f15b6121c1fa8ac281932b6c0e48ab70062032423a809d0f7e1d2c3ba91ed1592122456741c9819211d404e8493159247b43bc876103922b0c1ed8ada83930fcc407414d8eb61d841ed40c9901e03241ff8ab68193032423c8ac9159e2b54407809d07aa0f1c5258abd203612dc104836d09a103260648ab70062203c1fa8ac3022a2b6a064c3ff101d027606483ff013904a6015803114a1) (ReplayFast.packedGroup 6 0x15462482850c7a1fb42d4917e832718f41e683c5006e020402880531892021414185a916ea06dc0dc821522fe0d5c1a581928893198c4e543c5818e0f3415f83c51e0648cc4c687d70b3e1da21f9c07f07990f161e292330ed23aa48d8867d13e90e0656383cc86d7213c355901c858714dc16182808327276c4d38913111e278c418894082bf128c7364113a2ba0a4a027c0810226110a000c07f04ca26340048ecb1c6600dc2338a7902be3c0c38c8a4f0d5e3f2c0408c4905120a0c1a5905706d6015c6c58e6f012e00047c2808d005a046c027415f88ce01fc132898d1f4200dc0af81930702332c3eb8fed017227dc91983f30dde3dcc1e38f84832701fc1328467163e2a7c78e416b91f21a440b5415f80fe09942338af1163e3c747cf82831e8e2bf454f82850506086c1328037131a0e04665844903263fb4050837d02be134a233c07f04ca3c744c680371f3e119c53442b1a1fa09d4158446784363c747658e33015e135c66583cb050639bc1478a6501ce119a283c63502311416331863889d30bdc14943bd8cc626da0d5c3bb077a14cc0d544e78cc6349a270cd7d1b0d0896112801116751376886912e84ab0c0412a44d193ca18da178c2f11175131e6ef8962897725bc4ec44a98cca1402251c575232207bc3da442193f201fa197c32f0a21105e20b8304868b26dc1a289a680bb017421044a18ca628f224fc02712c106de00881b687d700bc4f742e980260faa111c01f0445094e1008252825f0ba4097449d886e1daa0cdc19b0ca9013e2ad804e892f083c506418d831a27ea210c4210add124e17a85da892310bc7b6448b8c1a20f2243c4850a2511c692185e30bd511b634e914888c304ac828444d88862284005442d9ac2208a213d0fb1a310fee8d68d18876b2c3467042a5936626ec15289088757021c27f8226871314a4299860515bd01160228442870318244f0435989ae0a4a1a7c42f16b600e45e442e382563c0a16ac3591fdd0a762a9801683e707cc22685f70219090609583dc828f20fc01180e1076a0eac216412b841e031c1a782bf202231bc80980d901ae0b540958389108619ec18c81470012090416f8e20828f031c15f9011069e31bc80980d705aa172a095c2bf18de404c80880d705aa4114836820f0cc60d2c1c0814702560b8c0da830f002a087c29481df12f9051e1c0834b057e404406c90131556198c0a3829d06ef002449f4147a08a0afc18c814706ee1bf46028d1886ef1e1c57242d59556198c18985af24ae17bc82185bd0a7e0e0493242bf9ad201fa095c12b01b60d0a064c42f018e032201cd19b092e0ffc79b80390b52216201cc3ff0071098e82c82928073098c1fd803914f6031c0404263a336128c01c855117c216a470b8bcd0c6a15448cd8f3707f229ec51c8437115a03742639233084d06c62ab837683432a041cc41278c4e19a47de411380ae0afa022c0e10089033e01385410225002e0058eb6806b153c69f400b801621c424b81b1073e21c4005cac71afa3a0401a8da51d363ae40938e7300163aec067898d1c05002e74080351b4a049c2a78037043e23940054127806a06846d2403585aa3ae41318ebb006a122c24f8eb51d362b1c7408619131a380c2258460806b0b541318ebb1d72466c03f82651d02186474d898d1c0600d409391751ce6112c75a42638cc612842a780870bb213fc868906909b2089c464862704c50b5601a82d5010111860938e7285ab471402b849f0c79049e0d08da5024e2eac72a41a1834201fa005c00b1c0506c68cd8e9a80173ae417a8e7300163aec8e480cf0c6a35f474d400b9d6e0bd41108267036239cc16a917309323a6c1e38ea70016263a0d8c4751d6e45cc74d84791d6a469431e41a184ca3a0475b826508c206842a785c1036111866be84610a9e1704238866506da268443044619d723adc6be8e9b0a8a0984701861704ca3aec067847d1ce6118475a82d9183a1f22230c485082911660438ab300d505b60e5816d154108c64518103020e057c11843d78be2175404b43cb8fee4572149c2931fe23bec20283ca85270a4c2018d5e85273c5478b8541052603a41ff83f51df63e5c7844293852633b401b808100ae0ffc50543cb9abe0f2c78b8f0d0a2e3c5422c87bb16aa0f5a22cc4090d8a0f7c1ebc3f91e110f2e7868f15052633b41e58a831e090a4e78a83d71e2e150474283d505263bec7848401047e357a149c3d505250f5e1eb8f0c885748140438178883713fc4f1412181a604821d4d09b214d026620d80988393072400441ab803641ba0b0c161194d01ae03581aa847f009c59e41ab9b6236f41d48d39047e36dc1ea8c8d035601fa1d4c3a91b6208fc6db8dbd07aa323408383c7150a36ca1d4c23f080236da11fc23f00d636c2121d0ff1bf908fe1e88dbc83570fd41ff8db11b7a36fc0178261078e36cc80d80571b7615046da85dd177e3e54204847501d2110c62e83bd13b217240d585ed118d01ae8cd84971b75016612380590f0a3e44274834b00d5016612182470012016411f842b06ae1abc1d4834b184510ae1218009048e3ecc11f859d0d5e0e240ed842b07ea016211fc2470012090c02c823f07ea317a228c23f0011090e357824704861e3400485a7212a08fc2c887851f22153c00b84232159090e12382430012)))) (q (q (q (ReplayFast.packedGroup 6 0x7c35384fb1871022633180e9105a063a00fc07f0106451c044801f020e02842888aeb148502860418089003e01fc8a38107148601fc04180a30c6a007c03e810707ea13f455384d28113028c57883f50111027e4d384e313ad020e00f807f00fa041c081810b085e019404180a10e520e0c2308a4f06961a6433e81fd014e027c08c80e914b601ac0c780e923de44bc4c48815120a266c0ab8159031206bc09d8772813f0fd404f40a78cc6236a050c6631a4e0ef406281e1077a020c21e80650cc6411c1ac80a1022627cc05a86eb0e86029c1298a38814f007c08380a682270ef482380c5803e041c2179071014f0d0414540a191fa01fc03d8b4b1fe605a43ec81e8813f27dc4fc4089803e01fc0838103021623e43488bd2810701fc05185ae803f0ffc141809f0216040c083807f00fa01ec05183f5010627a4050827d0112086c6ec80e90482099400f818d0462029c062847509f60df40bc8eeb022604b43e4812f00620e8c3aa86d50162359c1e38d6a825f2bb416c8f24825b1b4c3a98feb1aca3c840168b6e8227028c08380e9000235b44c88f2c818b13645778af11131029e242832e803f01fc083826504c2090408180a307ea020c4f4827d043618d400f88c30841007e041807f0146041c132863504c2090404f810b02060fd44f4827d003e029c10d843d0cc60b5c06283590fba15b40da853324721acc27f84fb06ea090c465409f8216020c04f80a7087a028c03f807d020611045e784c31fce0a0c12089c3018b416418b82928107029c03f821b087a01ec03e81030216008c04180c50d0a19ec343857d065a42d43b8833504c2111c5c58896818b042c081807f00fa01ec011812d014e10f4062867d022611047be8bce8227042c03f80c50cfa040c292807d00f6008c04180a704ca2c0c27840c58216040c03f807d00f6008c04180a7018a07c42bd8b1112460a0c19d40c580fe01ec21e846508c2042c081807d07ea008c09684b3014e10bc33180c50a6209ec08984fb09fa0d74130837d04ca0bac77590590af21802089c07f0146086c0898501050621da089c07f00fa042c081807b004607cc083828302610316051843d0216040c083807f00fa01ec10d80a7004607cc041812d07ea12cc062892305020e9452f926519be0d4c2398500818b198c299853724720cfc2e681e70502297c66f835309561402053c07f0146086c21e807b00fa040c085828d04ee09d4214802303e6020c09688ab067e029c2e6868d14be12ac0fc40a788c2028c03f81030d0a1a1c153849512ae18c482c83588147143405185f10bde01fc3318499131a09942a792570fba044a051c50d00fe028c31380c509a6029c1188a1b05a9029e05180c509a61434113807f0206042c4648621020e06642928283014d031624c80a380fe01f4081810b018a1434051807b020e04bc188868120aa17dc05280a1013e05a48ef84b30ca21402097c50d018a232421e8c5d00fe451c132812e818b01fc05180c5084613f421e8c5d228e14341ff827b06ba0df442540c5958e2a04062843d179e14fa062c663018a01fc8a380a3021619342fb809f02d22a7a062cac7014601fc8a3850d00f601f44c68283066605ac80681a117a2193411484a7018a0a7a0b5c0a3158e01fc1ff807b00fa108c13e80230c9a0f0450540a380fe099428680a3119210f462e822700fe040c0859147020e04bc34080a70bed04be1ff859f1415029e1fa82e9014e4282051c07f228e198c097864d0c0e17dc0b580a30a2205a41328a9f052505ae03f807d020e2a9c24784c8825f13f42f085e900fe451c286807b00fa041c081810b02d60c443408609150241542fb854d06ba23e40cb89e90a2204bc377856707d91536083828a82d701fc132807f228e14340838103021641540b58a428a7f26341cc450d8cda041c081810b00fe01f4286898d0bca177c507866500f60a2c29f822904f223e413d808324c914fe28681030216198c27f83750bce2aac290853ba50a05e2290c6631455143627d8aab09b201fc878821b224a099410d898d0843108414941e18cc623da0ccc43d00fe01ec081810b077e14342b0843d179e078403f810715d6015c03e81990a02123c24c84c88a27192c1a98afc8a1709cc6b74243872e3cc40b488af04861dfc25042ab8c72198c15543438b5a03741a145098cfa467209ec8d9027a2442268cd5d03523bb2233c403001510863ee905888170b1400543f39a1205c46ea41f9872e07e21ebc30506b10f360438a2b00d50f260738032835712dc0d543b58cb20f5a1c0c6a70de90d2635784d085e30ed41e483d51db9092e1a4824b05e10d2649f85a9061e24c417a842f1176485c49e427f86ae2312125c387127d0806008842c832709fc3cb87a70de21e543c483490d3e08045d6863f0e0a44fc811813b0fc63e5202ac6030b9900ce2d4803322160152019c5a90066015631e8055078a45fa019c19300aa00cc1e283cd10a613bc7f6879d04e60df414189d283270fcc1e283cd189206dc7fd4055878a0f34042824b070201540c987f68497102c33e824b07021da402a83cd03260e0c1e581d90841102e1c0805503260e12125c6b1049618f202ac5a9078a3fe2019c3c5079a3fb401983810ed2119c2d4808100aa0a2420583ca88cf0f341e280330102) (ReplayFast.packedGroup 6 0xdf40bc406180c204340fd806d085e198c4ed893f077a20b428d87a10e8e01dc12e88da80ef01b40ee40618a42198c03b806113b6029c279891300da198c07489e30326275a030c10d12be04340fd842f00da198c4da882d0a361e543c4852100c2007c063906d087a13cc15289ad088a211426489b080ef1484030801f018e41b406d821b10ba345c071927a80c3198c515808900ee198c23a8499087a052409e8061213e0dda09ec0c700da043424c801f20da0ffc072813d236229e4862835d1c3105260868475087a126404480770276007c2828061027b427c0ba406187fe007c074890b038a03144c880d505060182044c13b087a148424c801f021a04f428280c707fe02240ba413d818e007c036810d07fe02247a5828304e60df454b4089a13e14e203bc663145604f4063849909e60ffc00f8c7f00da04342178089029205c46ac80e500ee0b341844149919e235c0ea88d9227e22ca09ec0c707fe007c59a806d021a03a409e8f5902923d6c29084851eaa1b8c790835d063a41d41418e508293198c24c8a2a827b04f400f83ff1a22198c0148eff02e2236a09ec08f018e0ffc00f8b3500da03a42b98b6f0d961d5c1f084db0a0212642b983ff003e2cd40748b6f0daa1ef48c88f7107fe007c59a80e90ae601b40868483027a0a0c794413d85160d7418e8a6f1cad04ee09780c700da04341ff80e91a6e05240b0813b1d32353c751808f0ae62dbc365875707c2136c280848509323a7475286e31d1a0d74141831d14de38da09dc0c7025e05240b083ff003e03a409e813b08ea11e4269853519a104f6063812f07fe34dc00f80e907aa3acc4cf813d1d8d05861ff801f0249052609783ff018e34dc0748eb11aa23b0c74f813d8a923e5209dcc7919ae3f14666412f810e01040a4907f08be310c00f83ff087a1892082c10d003e13141ac810520b104b60368fef021a007c48f8af109a6003c0728f5082573e4c49f4109a0b2052a05cc1310a322aca036c0b9027601b431583ff003e04ac68c86630212168c2a98208821302e409d810900d904ae09d806d0bbe179405c810d049a096c42b812d062901b608680b906360c5c09d806d003e05940b09236817313fc05c810d02560c140b5412b8172043427f813b085e17942f385df025e1a3442b813d0a0a04aa09ec13b0bca04bc05c810d003e198c17b866d1342058419c897b082d04ae0958519027904be09d80b9021a04bc304862109d104be27f813b0bce1a9c0b181f08173007c09d80b90bce1794353812f09fe198c31b8267087a065c4bd8166832f16d40b1c649095102e6097801f02760ffc133854f0432063405c909f08322aec13840b982c602e416484cc82c7007c0b140b9803e132c05c921c831b135c213412f8cfa04ec1ff801f087a05943108607025d059609d85bb0a9e486a09dc4fb02ca0bd4086819702760e0482c413b832e0e2c0b282f5031a1a9c28986330276134a0c6c1970716059427f808705ea04341ff801f060a232c0b082ef0332230c23787f3031a2a720ccc4d9072d065e0b2810d09ce059417a8a79095e298431a4165887a05920c6caf71fe608645a4416589f604340b284ff031a0d0427b923b0cc61bda0c6c4ff0cc613ec1e6801f09f613fc0b2810d085e198c2628513031a4a14838418d821a021c3318ab30a7505ae33184fb0799059627f816509f604f20b2c66311ee043427f801f098a144c55780e509f604c404381790cc624fc04b80c7003e19641ff80e900ee31d464c8c91005e151c39f8283191105860b28160827b021c0358131827a2722095d0b30bce13fc22c40b9817241b2086c241018e04ac1a5813120a219f4107801f021a41b417183ff0296346426b8b6b05a221bc10c82a08263083c00f906d18de0cdc0b586630261062647e91ac82d70024123820f003e04ac12084610cfa0a248368c6f2026125c177858f0a5214cc1a5871f043d057e84f814a827710f45434131a13e099c49f412f9a3241541a6412d9fca1eaa089c49b09b1042e1618985059d041e0208a7e820716a40898d71020e0a347af80330206002c08580e704ee09d4096828304ca097c7918d091c3e443c079804909de161c94582b2825b041c0198f5f01ce042c1418ef700163c8c1b989b70b120f2a089c2850066039c083410b8066002c5be893f04b23422083c00b1ec2042c1238f5f0206044c1b8810704ca097c6848e1f025a394c14291931ae104b615a81ef0e35041e081800b1dee04b40838d0901e635c414383f311b5041e77b8469020e1c641c283830a124572096c103111d044e005810322fd042e0198cc506ed041e005846905120a0c70f8f611ebe35c417d8e528207499c331800b057e01fc1308ef71c3e040c14282891ca63d2c79183dd051e0dcc4bc410380163d7c03f82611c3e086c15f8ef71ec235c491982fb1ca6214c1418fa907ba167a062c47d049102d63a483bc814735f42a88ad7052607ac31a80b50b52028c063851720f2349a051c07f0b52154456b829303d618d40518ffb189206dc4c680c51d8a38b47ce815f000103168e48ec11cd625cc71540b5931a028c7c68e671c4e002c2518f8e814707ac2a88ad71afa0a1414986350b52046495588591ff241e443640a186fa06fc8bf40838a8208fa00fc07f014616bc04180a30c6a)) (q (ReplayFast.packedGroup 6 0x116c040805323620a4a05dd1590c6d02d65be80328163197c14c40a789320fbc052d0f10b6d026612f822480f748f488c841080c33fb47eb40078a361e5c37887990dd601cc0b6806102e603ac0944003800e000c063800f021e26348878516800f003c063810f0406000c03d800704360afc05183c50516101c42980a50bee079c2b080a7069e145c83480dd169e02645ea8108814f003c0639233021e0afc4c680a3078a2fd403d859e800f003c063810f057e000c331800710b101f60518032800f029c00780c7021e037405880bb0e822c241f4800f018e043c05380bb17820d0403d820300fa48cc331800703ca2fd42cf80b481772f0433f89c51d5a101a058c00f0ede42c401940a780f60d043318d27016902662b28561182e022e22d83588113055c0ac86c280f7083c064800280db411417e406b8432086c11782b080c306cc0e68a9280bb01ac7f7401f965a05e2003c4af03721402001c0c7001e043c00780030146040a001c01f143a007c1cf800f00fe01f406388a9171a09944c68003158a41e4107824108c20b8c5558e9501ae0a0c33e805d00b6001c298859b1f6e18a202ecb6b039d000e331801f00fe0994007807d1152263400187d7018e018430b8a9f001e357470a8f0f005e155c2a283a3239e1d32001c00f00c201fc4c6826500fa22a4063839f01d201b403d8bf520b23574787802f0a8a0e8c3aa86d5237e000c723819f050641fc02e407b801e00ca036c07f001e01f4454806c80c301fc007807d11520e7c03083e300db00cc4c6807f04ca2fd41314061801e0e7c030803280d716fc297406180fe099400780c7073e198c03083d30656101a030c00f00fe01f403d88a9018e2e34132821b08ea01844c687d700d6134c25b839f001e198c03f8265153e2a2a035c62705fe0db2030cbc10c6a0e245408adf18ba46ac64186e70b7e182a00fc0c7003d0176268806a803f043c007c0890116022403080b100ba1a34342867d00da043400f8609001e0bdc04c80091eba43141ae837d1f25026605885ca811302c402e868d0d0a19f4036810d0b761294044860906da13a2045c06101620174346810d085e198c18d8099218a141404540618162017434686850cfa043400f866304163f6c30f80d701b202ec030810719be029c1a1406181620174086801f00c219dc26240bb80ba01b42dd84fd1fdd018610580b1003e187c02e867d0d0a030c637856f021a124c3318fdb01b2035c836819f00c20ffc05d8041017e231c14184ed09fa037a05dc21f13ba14ac0e0926481630174342867d07fe007c05d80e502ea030406d820b01863f6c30f8c6f01b20d1c6c280b081b7007c02e80bb02ea01b4086842f0cc6036c0828d33021307741de4105821a007c1ff80b120b1036e086805d0cc6182454f805d0c12007c05d81750436180c21480e5235a0ffc0a540bb8436017434686850cfa01b41ff801f0b76129404484290c120db41fd8266814f1574304861307ad0266086806d06fa0d7400f8663098a0c14095406180ba0ffc00f8061098212e468c40618132029c0868061003e13141eb40a780c2007c0868099098a01741ff8267014e02c6309818c814f04341ff801f0c2a042204cc061021a007c02e8609001e18d4303848509a50226311904280c3007c036805d0b863fbc24486850cfa0ffc68c843d09820d3202ec01f018e31bc83680610642171c30f820b00da04341ff866309fa13e4044867f0d0e48e49318b170bea0264072805d001e1314179862f0fe614ba04ccc391a31022603084f909fa01b408686630112029c35980990fe60184063820b003e13f4637906d0642171c036810d0162427c0ef83c31192003c1c440b1803e49ea04cc061018e007c637906d06423f6c1ff80991a31029e04480c700c2082c00f84fd1fb6035c637906d0642187c03681f1014e337c327804114fe245c7f78369025a0412053c061018e007c27c8c6f20da0c842e3806d07fe195c323408980c2031c00f84f909fa31bc83683210b8e187c036810d0cc61364269808903e2029c66f903d0cae050c1df8631001e273448c82f2814f0184063801f09fa3f6c06b8c6f20da0c842e3861f008229fc48b814f115604b2044c061018e007c27e84d31fb6035c637906d0642187c33d8089008229fc0e0891724ca14c414a408980c2031c00f84fd09a631bc83685c709b218b466f8a870cc6022484f8009017624fa044c3ff003e04343318a9f029501861fa80610cc6276a030c0610cc6244a030c089085e01b40ee907105ea04bc0308179021a07ec331882d0a361e5c37887990efa01dc09d80e902822f7c0bd817d014e13cc5fe8449088a120423f85cf074202c43658fcd01b60aac4f183b514f212841418d6f0436405420a82c115ee08da06dc31d07fe007c146827304da039c1c640a78cc6275a044c10d00da04bc0308077018e10f40fd801f20da10bc331808909e6029c416851b0f2a1e5c3b387890de2242415289ad1366111437f8341051609cc4af8845199e493c4d840a7821a198c5044089821a26d4224812f0276018408681fb085e01b4331882d0a361e543b387990efa140403b819b088a10f424085cf137626b41da8089055609cc862850b1e9604cc53c4089821a0ffc00f842f01ca29e4862895f199e0e9c308407786ba) (ReplayFast.packedGroup 6 0x2c1c045805194f200960308003160e02fc01b808100a2015c012844281170f1c0268003160e022c06bce7d23923a9204ec061009a000c01b808100ae0ffc384408b80c2000c58380850aa2013405f80370102015c0298c491fda1134022868d243e022a03ec5990b3a418a030c003006e020402b807c809b00dc001808100ae01f40018b07017e263425f8003160e02fc01b8085009a086c0308a8122fe0d2422183e7009d018600180850126263401b808118922c1c05f804d0436015c2218045009e282c1f3806122b9013600180850436000c58380bf088600dc040805700a602144c6804d013a013c1f38a5f0ace14f42de85bf06da306204ec89b012616fc2f0852e809b01340018085013a47ec049409d80062c1c05f8443006e020402b8085131a013c1f38a5f159a159c26b84d908ba14f2026c003160e02fc8bf400f875a12ea006c00d19e60ffc06b400d809a003c67e800d02f202dc49489e71a050036007847d001a340a026c0db18fa3404592874f0f72001406b83f516aa33da007c00519ca003c026809d0c321264681409d801e11d406d8c7d005e00142a28cc705da34045928ac10a461d32007c00f009b0e7c83d400f81ae003c02680dd013901361cf907f009a05e206ec0dd07ea33da06ec0db18fa023c06f8d00813b00142a280db177631f2007c00f02f230cc66d809d008213fc672866b029e33ec09180dd1a06153c55c83ab1bfa4204021409d801e05e4020809d1a0611dc3078cfa813b003c0bc804101b6053c091809d0375003e1cf800f009b11e406a8cfa801f13fc0cf80050a8a003c681830319b6046c026400f81ae036c09b81bd19ca0014007842f0b9e186408c89c92102010c4d790ab0c1240b485c843f1df1037e2b9874b0e9e1d5c3dc83e1175e136c60540d5a34a035206ec0050c3215141cf84771642112c2568d7f1945036e20180d681b3003c22140d799f212446be87fe81332e5413f929f11ba0d5c86f81d713b216a4145859308e2153c1ff8ac7053a449404c80130032087c057842c816b01c405a40c9961e0722060c2f11dae3b541e78cdc816b42a43cd86d909b90176356872f228a0c4c0ec85a922b2140c3c680bf14f218dc21d85910846099c84f805c813343c42f890730501010e12289ae80733ed45b7400d88f233ec1288cfc800b00347788ac71e86010c04c8f29000a33fc1fa8f35011e032436a8038808703046b5400d9e7e03046b58f43008605e404c8f290062001405a83f51e6a023c06b87bf0e961d543a787570dca1ee487a84db001a036409f819f0a0219645d740d99e8603046b5800507ea3cd404c8f29008605e401880d70f7e1d2c3ab83df08120bd4001817119fe02fc221400d823a046c79d800d1da1035e04c8f29000a0fd479a8f4301921b54021817901323ca423e8f450a9e11e479d81270b7e03046b5800507ea3cd404782f500063a4c510838510ce33fc4c68443221e45fa064c5490f7a4002060c403000902d624c84851e8a035c79d409987fe0012021c2f501be010c7a18e9304ce000c1438d6b000a02641ff8f28813333fc002839f07ea3cd424f840917b9010e06f82f500860bb47494043a14a037c17a80c90f66035417a90a50192000c1438d6b01be33fc0028e9301e6157c143828b00820bd402182c504e612f413a883316063ecc25f40438fee044a01cc8671d2500162d48043007200147a28f6d104e010a002c043007233fc79c80051ad603d40138f4301b20262002c0031e72010c01c8cff000a3bc4143817902e23a4c07c886880873d0c3ff80b51d263ca43ff82611c3a010c726828b051e2a941fe8f3480870a1406e8d6a800b000c0218d6b050e030479480051e8a268c3ff40c1808635ac79c8003007241144c085a919fe091c74982851c3a03e4726828f02aa21fc0738f3280873ce40608ac70ffe15440218490818303047a289a30ffe03040f58f44818305e40168f43015203640028f290072158c04ccf9507f23cd2002c179178a0e3c018854b08fa3fac3a580e501823bc41328f4301b635ac07480051da216a404c837681d32b5c2948f4304ca035c79d8fcd011a41845bd8575063a0a3446190cd1da20c8c70e40db81b63d0a072c39f0ffd030606080391e5205e48158ed105ea035c06e8f3b1ad603944c68285090d03964f58f388183037c060817881bf000c3d78f3e81833d0c01c8f2908fa030401783f5177e3cd206ec0031e723a4c07b85a9111d036e1428a311c99035e06c80d719fe036c5638ef081b7036406b8cff00723ca47f587510f4a1d2c3818031006e11ec08e85b3000612c437082d90602263470e878b21963cca06cc5471e85035e06b8f29023a036406d80df01ba03cc74940df80ca03043ff40dd9fd61d2c3ba884d0ea21e9400182d90bf6238444640db823a12c479440d982e212c206bc5cf026e35f403284451eda04d48cd40c9979a141a060c4031ad5028e1ff80a2817f198c0428c490b52456405f8b830876172458f878d075a31742c8842309a603048a281d90a5e2a8c2318fee817f198c0429159006e263408080810b5202fc05783ff00a646c438440c787fe16a2061cc4b0b51030633191590b523fb405f8b830b920eb458f901b0932134c01b8324817f198c04285a9017e312c08040bfa2b2198c7f68085006e))) (q (q (ReplayFast.packedGroup 6 0x26b2001c4ff09f6021c001800709ee009402186a703020e7423583970039009627d919a803b29dc47a40078006007400384ff09f604c435c401d802e00740288a76803b276c003c4ff01b6007c1a08043086e009400e83610d4a41c417a8b1f000e244a012c01f068210dc85c801d800629dc4db4003803a1a9c001842f01d23f740824003804a000c27b89d48007009449e801f06a626941ab89b5068200cc33380028067063c03a878f0f221b6439e883b0eda061c4df911312cd000e012893d003e0d5c0c7807506a626944da84ff03f6005c27183d900061cec36d883b01fe26fc06681ed13b5000e00f8353004a269427183d909fe24440bf893d06ae26d40c781fb002e0d04353818704d2000c4df883b00661b5a001c2a9000610ec4ed4025803e0d5c27f81fb06a6005c1a08659004a2544073899d0a2a05fc3cb80338de206b427d8058804b0d041ad837b008d00760428051003a007c3538667095e113c3038081004a43ec08485ff0065009622780810b4a028c6be802505060cc2042c04300a2007400f8a7901d20d0417a8d3280a3007c1a9801d09fe27641d68f990b5216540e384fb085e0ffc04284d300a213dc10d8851033a09943084059826242e4559401f80862314021838b0faa35f402180e515fa192c27f805906260e2c3ea907f09f609944e5928501aa007a072c0430701016602c84ff00862bf458784fb01bf005c6be808700fe03a4086800b1992003466c8cd71916100c0628c7880b3010c48f8afc8087177c2f2804500b219b402185e709fe021c7df817880b3177c2f2805910a2236c2ef85e500b2214427f89130bbe179402c8851009a07dc2ef85e500b2214442b889b10b2276c4b4851506ce03443cd86d901ba007405189b701ee03fc65a86a5034a05bc3ef40dd802e439449f40598cda199422a80590d4e0e1202cc6650d4e19b402c85e501c9016633286a703e213fc5b692848087037c35381010bce03742d2804301be040422a80588203179c2ef85e510a2272a072c5a503e2143c13d89e481bf179c58789ca81bb02644e5404180824772001c5a90005006e00d81b68003000469a40938126004a067c213019d03662a387c4819301cc24e409d92c6333c4ff409b945605e2048c89d0fe2204a045c9e3105e20c4489890f134d020601b826680fb00dc41140639f020d32028c0f501be04c455984c70a2a1a94157879b2172146408086d90352069c3b6403b81b2004e00b807d00a2039458785a906320aac28185930b22022c009852d106e074c01d8279059d00ee03e8051002e039418c82ab0a06164c2c8808b161e004c10e808105be00ec2af80d10232162c86f81db03b207d403f91290b5210bc0e9802300c60e9c49e8ad9126d004e10f8339058e004c085408b81ca0204155807d21be075c04c8387161e0cec4fe408180a201fc00b8319208a0024662845280a301f41558b9901c900ee028892d00123314072892d00fa2c3c2d482ab0d62437c5cc850300fe03240eb803b0b22048c008801924ca026c8b083f71302376403a80c1071a09bc3ed835f038901f6048808b00fa020415583571285024603e861b06aa23ea045c07d05560d2c499408180fa005c08c8803100a22ec692893c80fb0d0400b82ab06aa0d5c1a5811902220ab4040807d008e022c04e80531092063c0fb869b0f961e643ca848d209a1fac39a80dd0ba2174c09c8327174e17e415e826b01210446155834b06ae0d5447f895d1012202c4b6890f12cd037632083670e6a0444148832680b30db41494017802e037400b8059127d005e35685a7002e0e748ac86310b2a04ac7cc812704961e142678020824f04ac7cc861a802f1e3435685a70b22005c211812b0abe049c49a838704960e141a589fc82573e6402c82aa82531e347cc8450824f3e645854123801a0964002411f868a106c942410fa3fe236a06cc6bf01b20f22001c0030815028600180a0821b000c1d4410980060f6a083c0030b09041600184328203000c0a840fd80061f82077c00301dd03e6001884081ef000c07e40f580060812075c00319d503a60018ff881cf000c54840e5800640ea06fc003111103760018a4881b7000c69540d780064a2a051c00322fd027600187e88117000c3f3408580060842040c003110501f6001889280c3000c44240578006222a029c00310c90146001887c809f000c443404d8006223a023c00310d501163568a20806f028c022854f00c201340018b07017e00dc040805700a631247f6898d0e12011c244844d00a2135c03e85e10732047c0274051828e0f9c6f540478006013401b808100ae1c24029852f0006011462485bf154601142a78061009a000c58380bf006e113444d83e5009d011602880370006020402b804d010a3aac4c68e090ab63b2404e8b07017e011c22684d709b2102425683b10d6e1d2c0228ea11fd6126c6d5404580a202740308003160e02fc01b808100ae31242a880d7008901460018b0700a102160018b0700a200dc001808100ae0134042808b1d5d035e0268003160e02fc01b808100ae014c226921f09ad022e01b80030102015c583804d239239fa042c09d000600dc040805700a6022c04289f1011602140018b07078e018402680bf006e020402b8c49008a035a042c003010a47ec012408b8006) (ReplayFast.packedGroup 6 0x16a421d904500421364019403f918a1aa42d4843b0002411401b802122c20044332846509f6417a01cc02100020c645cc87c7005f16a421d8037208a057c17e4021805e23743568fdf00720c3c00081290b4e1e3412585910f26008201cc025007200bc04c86ad000223745d48b990b4e1e3405d8b1f03b20d2c2c8842309a614bc46a8a75007d00e605f8039018e0bf201cc6ad1fbe427a017c6ad0b4e165c0008017208a00dc017854f14f200e400482e1102500e6017854f14f20bd400085a9085e005c275402f806e000482280170402087a012c00100fd003e1fe8e3880034a7c0004003906a3862000c001001e3e6400185a9049e456412f81531f92237410c8597046a0a0c0f181db004a439c01b837d001a031c01c83f5152e3a5c1ea80831e4100960e18317028a08f2007c00111ba3e6485b9059006e099c06380490b51000e2d483f50b52031c01b843b1026427c040800121ce3e640a9805b08ae2da407184ad125e12dc01c841d133e044c0928d370c8600bc1ea87bf0f3e3342000c0c70b520fd40008037125e00940008039006e10744cf8003207e2da40078475090a126c0928d37005e0f545df8ccc805f332474e8e99072a16cc08e80cf04be3802013c483018a3a62007c5a9001e00040018025207e0bd4587842f0b8a1364183878d23f60efc8e287651a29009600080370b52003c00182f5085e13fc04c89d909f6165458b88bd01720492007c001006e204a001c03704ce16a46258037000216a41ff88128003000c02e8001004a000c58f8037043601142d8800f0f1a17242c8842306061654133909f018e00e458c81c50a7203042a08027042e020c04790010ae61ed43dd85270eae1b4c2aa90f51a0a136c86b819f21410006063803900060094021862b0a86185c01b82470002071429c825f004e020c80087b70d7615ac2ab88e6804f1f6c1ea88208003000c0638025008618ac10d80450b6203d418885c90b2a1e3430b8037161e16a421783a718c6427c02083bb00aa086487982cb1efe1f3c280819f06a200044d589c912c614543ca879b0ece1b6404e8ccf122a013a000c039048e000401380291be20f5423e81b11965009e0178047004e020c6e98f5501b23c82023cc91001a342c59a80d8805f0f54017800d117e02c2000c543012e2cd402383d51a4615c40004047805215c47ad4043800617242ca80c7006e3464021839c800700940578257015e000c2d4842f008e0bd48388341015e03d44b785a70d32146c3cc878300960c5c4ec9159023203e412f80fd0432086c2508ae709162d2429e8567074e0ee41db84b5137a25944c18056809702bc001929900a5012621d815e808f031c01b8267008e030c4b78039014e052c8e4890a808f00dc13380c701863462021c54f0085010658786ad00c500e64ca85a9008200e40238267213e012420185388093100427040418072020401c909f017e16a493d8221009200e41fa83ff102601046908d0f011e15243f7802f177e15c43da8475033e1d5c87a84db001e1402020c03902960124123802701e60104025808f093e2dbc7ca86cb0d9a1b542a385490eae1c743de8f4f21ea0ae415b851f081a103c1b986610e2e0a6a025c7a31eed01060138049048e085404683eb237e3d3c36686d50d9e0e4402586c90f7a1af403c8fff022e05c46ec80410c21012601c80370b52099c21d909f07fe0712023c0bf0073031c94f8247004a00e47b78d771eae0e4c047803704be343c5878ea11c46009c0798867042601247ca86d10d961b3436a851d1bee395c38186b50e3a1ef4115822d0506045c15c851f051a0b4c002865901fa3eb494e80d680730094203843b161e00dc10d8039008e11d40288059125230cc448830680b311d445881ab0c2211f44854051804a00dc10d8039008e02dc81f82510c5612ec6b94047806e011c6c48d8111d23212023c037005e011c7638f891a62023c43386d50eaa0e8c8028ab4808f00bc5df82990f7e28c432c874f1cca40fc3dc82831f163ff40024039880e10ec5a38f9b005e00e45df8f8680733e6c2a4802f1a3224bc23a80471a5e24ec2ea8d2d1f0e03cc01c4047808612ec2f840438b921a4c02240338e123174497402587ea16a200ec5990b01001e4db8003800e233c0308073136e26d4019806117da000c00e8909004a233a001c9d90006165c049401d80c2039c4da803301d6146c3cd86d901a603ec05580ad033e2fb44678061136a00cc07380eb1036207400e86170d5a1e3400b8247212a17244af8591108a26c43c98ab322ae28040ad80890e660c2a012c06101ce26d401980eb0a361e6c36c80d301f610243ca8767103620740cf84ff137626dc17c80251352484c7d3802d02b2055c078402580c226d401991490f2a1e6c36c82f91352314c3b3802480670184350869d0232000c4dd4025805a16a44da843b135a067c03081ff1036207427f82f91376484c90a815d0d3a11b40e5815902ae262c4d887950f1231c4047807b08260e9c33a8b4b1626111427289b31f32301200ec0e7119e26ec030846d00e607fc08c818b13161e543b385a9121200744af843b135a45641948ccf13620e9c0b49208803b01843cd86d90b2e08e440d881d0b1a26741398fc90d7e08bc11d89ad086a406400b831b077e060c1eb4007932a)) (q (ReplayFast.packedGroup 6 0xbc52784ff05ea03240074011804a081c00880292186162488780390056009c1b1817f02b60482008c0350049003685487950e2a00948f4802b0b1200a406882968017006c00481190006009401880228013000400380250e32007c00c802300e201fc006800901a200a48618b670039002600d8001000e007c00780230e320094103803f0db21e6c4cc40038002001c00d8021001e005c00980050e32000c08c4005801600241a5835500723f4401740038002001c01080110082000c019803c8007006c00080070042003c00b8013004600940088041005e01940798a59237200140b8841f05761cc4015830d000624aa008c01b0002001c010800f002e004c01190a90f321cb43d0869d004a081c0058009033e293c17a830d0ce600ac01e801106ca056c16d80ed00de019c27a87c1022a046c0028185130d004e0058009004a006400990c300723f440178355004601fc038800c802f00040038341002e04640168022802f1c6400b402d804a01cc00d90a90f361b643ca87890f321bac1a08021001e0004003800b0012009401e8033003a067c527820d05ea484c0bb81d102b2055c09b8c53015200b40e1819101e200ea019c0432186004c18683850cfa2bdc1118219045100860008007003600941038b95003e13fc17a8119004600bc35090a90f321e6c3d086eb0db2008401990e102ee07440d48c5280670094076807100320c34015825503460532010c4ff0002001c011835709f600da000c02300360dc401287450032008428c800120e100863528371004a0bd4019806b0052008401ac0d1148900061a08001006a010a018c019040e00c405a401f86ae007a021c00305150106020801a8003000408f40418002022a01fc00101b900f6000810e8077000404f4037800210aa01ac001020d00ce0008a9e806300047e0402f8002244a015c001132d00a60008968804f00044e0402580020132011c00111b5006e00089da801f00044f1400b800220ba004c0011061001600089d68007000c27d800880070a1401e82890006002c05e80cb000a003c000821b004e006c050837d004608cc034400f800a003c065800b050a0a2400080a30706075c1c2867b067a00760008b1c800b003c00a840500060a141448005010209840068e970a820f540818e4b07ee3ffc79087b5012a3f343ab8b71120e0f3c146840903123c7a007c00b080a000c142828904be099400e800d000a003c1ea8e4b0946386a00ec001051200f4001821b0016032c17a825f01421c64054800113b6046446d92770099005600080e8801f0f54014400b880a100c03e4003a08a000c14280010075000e8228035005e000c0048475050a137c00580970cbe36542ba8da310f200ac01b8c8a801700d4001800908ea0a140058e3f1d4a00c4518400b80020a1401780030cbe003c71b857508060ff43bd800b1d321ed41cd8430801f000c017865f050a252c2ba8573001d002606580010512137c04d8015007a0a2400491610be22ffc38c837c8013005401e916100020a2400a801f003a002404980a30d560292004c001051200541428009004e4a1200ec289050a00540198009003e00442a784df0be616fc2e08405004a0074703831f007300044d34033802a0a1401e8289005e100c00580cb0a022f2c07791610e3217c2017c40505123a3400283d108cd007600e8e36804b39c473a84791b39007671d84791b29002600f854f0011005606580011396005414484df003a490c20288b70c86000400f840307fa002c26a84b7084a216200ed19b0002137c00a88b70512007406f84d8803b137c00a801d2336136445b401d802a0a1414484df0e32101460688b90c8500560008285007a0a2426f80cb004a007400a87191456008403b801b049e2334578833c802b004400a840309be13642028be8803b137c1448011002a007c202801c804f0a8c12f83ae804b00044e584df002e411400a801d880613645f44019800224fa00ac0cb00020a2401280190e320a1400e8015012500760008019043610bc142803d004e216428083fd08720ecc0708a33032a007429e40278002009400c821b085e0dac1fe83b310b100960008285002a008600080a280330a140008013002b1afc42c40118002272a004d04b0be5000e7638003006e1072001cd7d1d85000601080010006002418c40038042000400188dd060a00ba001c001208a01fc0018013198a204a004c00100fe000c01082e505ce0c6c894850311ba427c049809080070004001802500d9000e01080010632000c01b904505063f242d48b0f002610ec409892f00121ac41c3837f0696300c16e836f03be13cc00c80b280130c6c66583d68007000482280370012000c84a80131025000e01b8001208a002468c8011007e1ac440980030025004601092468013009c00a8011007216a421d8001129e427c47e83bf02d20f0c17a8533059e00cc0048835002500ce01380110b5210ec16e4009885e0004358800909d5009e01c85a908760004013803318b223f2019c0010072411401b80211026346400983791201009e0009045006e425400988130082000484a8013043e14ac2949161007216a421d9045006e008447e83bf003213cc1f88033253e000424d831b0a06267c5b48e5d024a009c02f404180024254009821f0a52) (ReplayFast.packedGroup 1 0x1500360004003800306ae0014007400380060004003801b004a002408c86a10016010c011826921521e5400682210022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28200 : (runProg 6 (evenMask 217) (s28200,get4 s28200 0) p28200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h56 h76 h82 h86 h88 h90 h100 h102 h110 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4136 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z5729 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1963 102),Z6574,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z3037 63),(R Z7310 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4813 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),(R Z6010 u44 44),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6722,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3251 127),(R Z7505 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z383,(R Z5099 u56 56),Z383,Z383⟩,⟨Z1404,(R Z6159 u116 116),Z1404,Z1404⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z6837 u118 118),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨Z3467,Z7651,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z5496 u56 56),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1645,(R (R Z6394 u88 88) u118 118),Z1645,Z1645⟩,⟨(R Z2750 u118 118),(R Z7013 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3718,(R (R Z7794 u116 116) u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4389 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5839 u112 112),Z917,Z917⟩,⟨Z2016,Z6608,Z2016,Z2016⟩,⟨Z3100,(R Z7357 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z237 65),(R Z4880 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z6040,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2178,Z6767,Z2178,Z2178⟩,⟨(R u63 Z3270 63),(R (R Z7528 u88 88) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5168 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1455,(R Z6276 u44 44),Z1455,Z1455⟩,⟨(R u49 Z2511 49),(R Z6860 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3550,Z7689,Z3550,Z3550⟩⟩,⟨⟨Z676,(R (R Z5526 u26 26) u90 90),Z676,Z676⟩,⟨(R u36 Z1727 36),Z6450,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u127 Z2852 127),(R Z7084 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,(R (R Z7852 u116 116) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4460 u56 56),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z966 u81 81),Z5915,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z2072 102),(R Z6647 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3128 63),Z7422,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4930 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1273,Z6070,Z1273,Z1273⟩,⟨Z2229,(R Z6790 u116 116),Z2229,Z2229⟩,⟨Z3324,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5233 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,Z6320,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z6900,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3614,(R Z7726 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u110 Z716 110),(R (R (R Z5563 u26 26) u56 56) u90 90),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1815 u100 100),(R Z6514 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2947 113),Z7117,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z999 82),Z5982,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2119,(R Z6687 u44 44),Z2119,Z2119⟩,⟨(R Z3200 u46 46),Z7461,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4980 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z6099,Z1370,Z1370⟩,⟨(R Z2318 u46 46),(R Z6815 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3417,Z7611,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5423 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6979 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3665,(R Z7752 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5584 u26 26) u56 56) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z6547,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2994,Z7144,Z2994,Z2994⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4313 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R (R Z5747 u56 56) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z6584 u44 44),Z1977,Z1977⟩,⟨(R u127 Z3051 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z194,(R (R Z4819 u26 26) u90 90),Z194,Z194⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6019 u116 116),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2165,Z6733,Z2165,Z2165⟩,⟨(R u127 Z3255 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z394,(R (R Z5104 u26 26) u90 90),Z394,Z394⟩,⟨Z1414,Z6167,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6841,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3510,(R Z7662 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z643,(R (R Z5509 u26 26) u90 90),Z643,Z643⟩,⟨(R Z1656 u88 88),Z6410,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7034 u116 116) u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3733,(R (R Z7815 u116 116) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4400 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z939,(R Z5848 u112 112),Z939,Z939⟩,⟨Z2027,(R Z6618 u116 116),Z2027,Z2027⟩,⟨Z3110,(R Z7385 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z247,(R Z4895 u56 56),Z247,Z247⟩,⟨Z1181,(R Z6048 u88 88),Z1181,Z1181⟩,⟨Z2182,Z6771,Z2182,Z2182⟩,⟨(R u127 Z3292 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5187 u56 56) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,Z6291,Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z6871 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3561,(R Z7694 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z688,(R (R Z5530 u26 26) u90 90),Z688,Z688⟩,⟨(R u36 Z1770 36),Z6464,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z7090 u44 44) u88 88),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4624,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z975,Z5954,Z975,Z975⟩,⟨Z2089,(R Z6656 u44 44),Z2089,Z2089⟩,⟨(R u127 Z3153 127),(R Z7431 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4965 u76 76),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6079,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2238,(R Z6796 u88 88),Z2238,Z2238⟩,⟨Z3352,(R (R Z7565 u88 88) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5245,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1516,Z6326,Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6938,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,Z7733,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1822 36),(R Z6524 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2956 113),Z7121,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨Z147,(R (R Z4748 u56 56) u76 76),Z147,Z147⟩,⟨Z1023,Z5992,Z1023,Z1023⟩,⟨Z2128,(R (R Z6704 u116 116) u118 118),Z2128,Z2128⟩,⟨(R u110 Z3215 110),(R Z7471 u116 116),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z353,(R (R Z5009 u56 56) u76 76),Z353,Z353⟩,⟨Z1381,Z6126,Z1381,Z1381⟩,⟨(R u110 Z2327 110),Z6820,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3433,Z7633,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5428 u26 26) u56 56) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2667 36),Z6985,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3683,(R (R Z7760 u44 44) u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z751 79),(R Z5605 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),(R Z6558 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3005,(R Z7158 u44 44),Z3005,Z3005⟩,(R (R Z3995 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5819 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1999,(R Z6595 u118 118),Z1999,Z1999⟩,⟨(R u127 Z3062 127),Z7331,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4824 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1133,(R Z6024 u118 118),Z1133,Z1133⟩,⟨(R u110 Z2169 110),Z6738,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3259 127),(R Z7516 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5111 u26 26) u90 90) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1429,Z6248,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6846 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5515 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6423,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7065 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3741,(R Z7826 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4411 u26 26) u56 56) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z949,(R Z5858 u112 112),Z949,Z949⟩,⟨(R u36 Z2035 36),Z6628,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z3119 u116 116),(R Z7396 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4906 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1199,Z6059,Z1199,Z1199⟩,⟨Z2204,(R Z6776 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3299 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5222 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z6302,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3579,(R Z7700 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z5536 u26 26) u90 90),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1791,(R Z6486 u118 118),Z1791,Z1791⟩,⟨Z2912,Z7108,Z2912,Z2912⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4640 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,Z5959,Z979,Z979⟩,⟨Z2104,Z6671,Z2104,Z2104⟩,⟨(R u127 Z3164 127),Z7445,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R Z6084 u44 44),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6800 u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3376,(R Z7585 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z510 u90 90),Z5266,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u86 Z1534 86),(R Z6332 u44 44),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6954 u44 44) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3637,(R Z7739 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5574 u26 26) u56 56) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1830 36),Z6535,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2966,Z7128,Z2966,Z2966⟩,Z3860⟩⟩,⟨⟨⟨Z158,Z4766,Z158,Z158⟩,⟨(R Z1048 u22 22),Z5998,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,(R Z6710 u118 118),Z2134,Z2134⟩,⟨(R u63 Z3235 63),(R Z7491 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z364,(R Z5037 u76 76),Z364,Z364⟩,⟨Z1392,Z6136,Z1392,Z1392⟩,⟨Z2347,(R Z6827 u118 118),Z2347,Z2347⟩,⟨Z3452,(R Z7640 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z579,Z5432,Z579,Z579⟩,⟨Z1606,(R Z6372 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2705 49),Z6994,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3692,(R Z7767 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z755 79),(R Z5640 u56 56),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R Z6563 u118 118),Z1923,Z1923⟩,⟨(R Z3014 u90 90),(R (R Z7170 u116 116) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R (R Z4065 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4376 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z5832 u56 56) u112 112),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2009,Z6602,Z2009,Z2009⟩,⟨Z3086,(R Z7340 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),(R Z4855 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,Z6030,Z1153,Z1153⟩,⟨(R u110 Z2174 110),(R Z6746 u118 118),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3264,(R Z7523 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z408 1),(R Z5124 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6260,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u46 46),(R Z6851 u44 44),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3542,(R (R Z7685 u116 116) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5519 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6439 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),Z7072,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R Z7841 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4419 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R (R Z5869 u56 56) u112 112),Z960,Z960⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6636 u44 44),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z3123 u116 116),(R Z7403 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4918 u56 56) u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1208 u22 22) u56 56),Z6064,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2218,Z6781,Z2218,Z2218⟩,⟨Z3319,(R (R Z7549 u88 88) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z460,(R (R Z5228 u26 26) u90 90),Z460,Z460⟩,⟨Z1495,Z6312,Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6889,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3593,(R Z7715 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z5540 u26 26) u90 90),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1811,Z6496,Z1811,Z1811⟩,⟨(R u49 Z2932 49),Z7112,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4669,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5968,Z989,Z989⟩,⟨Z2109,(R (R Z6682 u44 44) u118 118),Z2109,Z2109⟩,⟨Z3177,(R Z7451 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1350,(R Z6094 u118 118),Z1350,Z1350⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6805 u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3395,(R Z7595 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z517 15),(R Z5311 u56 56),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1542,(R Z6343 u118 118),Z1542,Z1542⟩,⟨(R u49 Z2607 49),Z6972,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3644,(R Z7746 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5579 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6540,Z1871,Z1871⟩,⟨(R Z2987 u26 26),(R Z7134 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3874⟩⟩,⟨⟨⟨Z162,(R Z4780 u112 112),Z162,Z162⟩,⟨(R u86 Z1057 86),Z6003,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2145,(R Z6717 u88 88),Z2145,Z2145⟩,⟨(R u63 Z3247 63),(R Z7500 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z372,(R (R Z5055 u56 56) u76 76),Z372,Z372⟩,⟨Z1400,(R Z6150 u44 44),Z1400,Z1400⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6832,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3460,Z7646,Z3460,Z3460⟩⟩,⟨⟨(R Z590 u44 44),(R Z5461 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1629,(R Z6378 u88 88),Z1629,Z1629⟩,⟨(R u113 Z2738 113),(R Z6999 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,(R Z7777 u44 44),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z760 15),(R Z5659 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6568,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u63 Z3023 63),(R Z7304 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4197 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z5735 u56 56),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6575,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u127 Z3045 127),(R Z7313 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4814 u26 26) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6011 u44 44),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6726 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3252 127),(R Z7506 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z386,Z5100,Z386,Z386⟩,⟨Z1411,(R Z6160 u116 116),Z1411,Z1411⟩,⟨Z2401,Z6838,Z2401,Z2401⟩,⟨Z3498,Z7653,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z631 15),(R Z5500 u56 56),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1653 u88 88),(R Z6398 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7017 u44 44),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3719,(R Z7795 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4391 u26 26) u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z935,(R Z5840 u56 56),Z935,Z935⟩,⟨Z2022,(R Z6610 u44 44),Z2022,Z2022⟩,⟨Z3101,(R Z7359 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z238 65),Z4881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z6042,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2179 110),Z6768,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3271 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z6283 u116 116),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6862,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3551,Z7690,Z3551,Z3551⟩⟩,⟨⟨Z677,(R (R Z5527 u26 26) u90 90),Z677,Z677⟩,⟨(R Z1737 u38 38),Z6454,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2855,(R Z7085 u88 88),Z2855,Z2855⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4484,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u81 81),(R Z5935 u44 44),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6651,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3140 63),Z7424,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4935 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1274,Z6071,Z1274,Z1274⟩,⟨Z2230,(R Z6793 u88 88),Z2230,Z2230⟩,⟨Z3325,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5234 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,Z6322,Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z6918 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3616,(R (R Z7730 u116 116) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z718,(R (R Z5564 u26 26) u90 90),Z718,Z718⟩,⟨Z1817,(R Z6515 u44 44),Z1817,Z1817⟩,⟨(R u113 Z2952 113),Z7118,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩,⟨⟨⟨Z139,Z4705,Z139,Z139⟩,⟨Z1004,Z5986,Z1004,Z1004⟩,⟨Z2121,(R Z6688 u44 44),Z2121,Z2121⟩,⟨(R Z3201 u46 46),(R Z7463 u44 44),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4984 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z6100,Z1371,Z1371⟩,⟨(R Z2319 u46 46),Z6817,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3418,Z7617,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5424 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6980 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3666,(R Z7754 u44 44),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5585 u26 26) u56 56) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z6548,Z1897,Z1897⟩,⟨Z2997,Z7151,Z2997,Z2997⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4315 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z5749 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R Z6590 u116 116),Z1978,Z1978⟩,⟨(R u127 Z3056 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4820 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6020 u116 116),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2166,(R Z6734 u88 88),Z2166,Z2166⟩,⟨(R u127 Z3256 127),(R Z7511 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z397,(R (R Z5107 u26 26) u90 90),Z397,Z397⟩,⟨(R Z1416 u26 26),(R Z6238 u88 88),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6842,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5510 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),Z6412,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,(R Z7036 u118 118),Z2806,Z2806⟩,⟨Z3735,(R Z7816 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4404 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R Z5851 u56 56),Z940,Z940⟩,⟨Z2028,(R Z6619 u116 116),Z2028,Z2028⟩,⟨Z3113,(R (R Z7389 u44 44) u116 116),Z3113,Z3113⟩⟩,⟨⟨Z249,(R (R Z4898 u56 56) u112 112),Z249,Z249⟩,⟨Z1187,Z6052,Z1187,Z1187⟩,⟨Z2186,Z6772,Z2186,Z2186⟩,⟨(R u127 Z3294 127),(R (R Z7536 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5189 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,Z6292,Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6873,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,(R Z7695 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5531 u26 26) u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u36 Z1771 36),(R Z6474 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7092 u88 88) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4628,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z976,Z5955,Z976,Z976⟩,⟨Z2090,(R Z6663 u116 116),Z2090,Z2090⟩,⟨(R u127 Z3154 127),Z7434,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6080,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2240,(R Z6797 u88 88),Z2240,Z2240⟩,⟨Z3372,(R (R Z7566 u88 88) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z507 u76 76),(R Z5255 u56 56),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u86 Z1528 86),Z6328,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2549 49),(R Z6947 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,Z7734,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5569 u26 26) u56 56) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1824 36),(R Z6526 u118 118),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2958 113),(R Z7125 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩⟩,⟨⟨⟨Z149,(R (R Z4754 u26 26) u90 90),Z149,Z149⟩,⟨Z1038,Z5994,Z1038,Z1038⟩,⟨Z2130,(R Z6706 u116 116),Z2130,Z2130⟩,⟨(R u110 Z3219 110),(R (R Z7480 u44 44) u116 116),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z356,(R Z5010 u76 76),Z356,Z356⟩,⟨Z1388,Z6130,Z1388,Z1388⟩,⟨(R u110 Z2328 110),Z6821,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3434,Z7634,Z3434,Z3434⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5429 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2669 u56 56),(R Z6989 u116 116),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3684,(R (R Z7761 u44 44) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z752 79),Z5606,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),(R Z6559 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3008,(R Z7160 u116 116),Z3008,Z3008⟩,(R (R Z3996 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4369 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5820 u56 56),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R Z6596 u118 118),Z2001,Z2001⟩,⟨(R u127 Z3063 127),Z7333,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4825 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1135,Z6026,Z1135,Z1135⟩,⟨Z2170,Z6739,Z2170,Z2170⟩,⟨(R u127 Z3260 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5112 u26 26) u56 56) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1438,Z6250,Z1438,Z1438⟩,⟨(R (R Z2475 u44 44) u46 46),Z6847,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3525,Z7677,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5516 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6430 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),Z7067,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R (R Z7830 u116 116) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4412 u26 26) u56 56) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z950,(R Z5859 u112 112),Z950,Z950⟩,⟨(R u36 Z2037 36),Z6631,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3120,(R Z7397 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4907 u26 26) u76 76) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z6060,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6777 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3316 u112 112),(R (R Z7543 u88 88) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5223 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z6306,Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R Z6882 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3586,(R Z7702 u116 116),Z3586,Z3586⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z5537 u26 26) u90 90),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1808,Z6490,Z1808,Z1808⟩,⟨(R u49 Z2920 49),Z7109,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4660 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,Z5960,Z980,Z980⟩,⟨Z2105,(R (R Z6678 u44 44) u116 116),Z2105,Z2105⟩,⟨(R u127 Z3165 127),Z7446,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z6090 u116 116),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6801 u44 44) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5295 u56 56),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u86 Z1535 86),(R Z6338 u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,(R (R Z6956 u88 88) u116 116),Z2594,Z2594⟩,⟨Z3639,Z7740,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5576 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1831 36),Z6536,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2976,Z7129,Z2976,Z2976⟩,Z3861⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4767,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1051 86),Z5999,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,(R Z6711 u118 118),Z2135,Z2135⟩,⟨(R u63 Z3237 63),(R Z7494 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z365,(R (R Z5038 u76 76) u112 112),Z365,Z365⟩,⟨Z1393,Z6139,Z1393,Z1393⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6829,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3454,(R Z7641 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z587 u44 44),(R Z5439 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1617,(R Z6374 u88 88),Z1617,Z1617⟩,⟨(R u49 Z2706 49),Z6995,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3694,(R Z7768 u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5647 u56 56) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1951 102),(R Z6564 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z3015 u90 90),(R Z7171 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4377 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5835 u56 56),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2010,Z6603,Z2010,Z2010⟩,⟨Z3089,Z7343,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z226 65),(R Z4856 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z6031,Z1155,Z1155⟩,⟨(R u110 Z2175 110),Z6747,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u63 Z3265 63),(R Z7524 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5134 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6263,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2479 u44 44),(R Z6853 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3545,(R Z7686 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5520 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6440 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),Z7081,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4420 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R (R Z5870 u56 56) u112 112),Z961,Z961⟩,⟨(R u102 Z2059 102),(R Z6642 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3125 63),(R Z7405 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1235,Z6066,Z1235,Z1235⟩,⟨Z2219,Z6783,Z2219,Z2219⟩,⟨Z3320,(R Z7551 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z470,(R (R Z5229 u26 26) u90 90),Z470,Z470⟩,⟨Z1496,Z6314,Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6890,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,(R Z7720 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z5541 u26 26) u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1812 u100 100),Z6504,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2940 113),(R Z7113 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4676,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5972,Z990,Z990⟩,⟨Z2110,(R (R Z6683 u44 44) u118 118),Z2110,Z2110⟩,⟨Z3182,Z7453,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z4976 u26 26) u56 56) u76 76) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z6095 u118 118),Z1364,Z1364⟩,⟨Z2295,Z6807,Z2295,Z2295⟩,⟨Z3397,Z7596,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5418 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1546 86),Z6346,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),Z6973,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3645,Z7747,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5581 u26 26) u56 56) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z6543,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2989 u26 26),(R Z7135 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨Z173,(R Z4781 u56 56),Z173,Z173⟩,⟨(R u86 Z1058 86),Z6004,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2146,Z6719,Z2146,Z2146⟩,⟨(R u127 Z3248 127),(R Z7501 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z375,(R (R Z5059 u26 26) u90 90),Z375,Z375⟩,⟨Z1401,(R Z6151 u44 44),Z1401,Z1401⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6833,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3462,(R Z7647 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R Z591 u44 44),(R Z5484 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1630,(R Z6380 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2739 113),Z7000,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,(R Z7779 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5702 u56 56) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1957 102),Z6570,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3024 63),(R Z7307 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4112 u56 56) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4199 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z5740 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6576,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z3049 127),(R Z7314 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4815 u26 26) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z6012 u44 44),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u110 Z2163 110),(R Z6728 u116 116),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u127 Z3253 127),(R (R Z7507 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z390,(R (R Z5102 u26 26) u90 90),Z390,Z390⟩,⟨Z1412,(R Z6163 u118 118),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6839,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3500,(R Z7655 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5503 u56 56) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1654 u88 88),(R Z6399 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7026,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3721,(R Z7796 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4392 u26 26) u90 90),Z35,Z35⟩,⟨Z936,(R Z5843 u112 112),Z936,Z936⟩,⟨Z2024,(R Z6611 u44 44),Z2024,Z2024⟩,⟨Z3107,(R Z7360 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z239 65),(R Z4886 u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z6044,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2180 110),Z6769,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3274 63),(R Z7530 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5174 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R Z6284 u116 116),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6864 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3553,Z7691,Z3553,Z3553⟩⟩,⟨⟨Z679,(R (R (R Z5528 u26 26) u90 90) u112 112),Z679,Z679⟩,⟨(R Z1762 u100 100),Z6455,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7088 u88 88),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4500 u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z969 u81 81),(R Z5942 u116 116),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,(R Z6654 u44 44),Z2083,Z2083⟩,⟨(R u127 Z3151 127),Z7426,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1277,Z6072,Z1277,Z1277⟩,⟨Z2236,(R Z6794 u88 88),Z2236,Z2236⟩,⟨Z3326,(R (R Z7560 u44 44) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z492,Z5236,Z492,Z492⟩,⟨Z1504,Z6323,Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6920,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3618,(R Z7731 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5565 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1819 36),(R Z6521 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2953 113),Z7119,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3845⟩⟩,⟨⟨⟨Z141,(R (R (R Z4737 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨(R u82 Z1010 82),Z5990,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2122,(R (R Z6702 u116 116) u118 118),Z2122,Z2122⟩,⟨(R u110 Z3209 110),(R Z7465 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4989 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z6110,Z1375,Z1375⟩,⟨Z2321,Z6818,Z2321,Z2321⟩,⟨Z3420,(R Z7631 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5425 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6982,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3668,(R Z7756 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5586 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),(R Z6551 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3002,(R Z7153 u44 44),Z3002,Z3002⟩,(R (R Z3918 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4316 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z5750 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1989,(R Z6591 u116 116),Z1989,Z1989⟩,⟨(R u127 Z3057 127),(R Z7319 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z6022 u118 118),Z1129,Z1129⟩,⟨(R u110 Z2167 110),Z6736,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3257 127),(R Z7512 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5108 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1425,Z6244,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6843 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3519,(R Z7668 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5513 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,⟨(R u63 Z2824 63),(R Z7054 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3737,(R (R Z7824 u44 44) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R Z5853 u112 112),Z941,Z941⟩,⟨Z2029,(R Z6623 u118 118),Z2029,Z2029⟩,⟨Z3116,(R Z7391 u44 44),Z3116,Z3116⟩⟩,⟨⟨Z258,(R Z4901 u56 56),Z258,Z258⟩,⟨Z1188,Z6054,Z1188,Z1188⟩,⟨Z2189,Z6773,Z2189,Z2189⟩,⟨(R u127 Z3295 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5208 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R Z6294 u88 88),Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3575,Z7696,Z3575,Z3575⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5534 u26 26) u90 90),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u36 Z1774 36),(R Z6476 u44 44),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7094 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z977,Z5956,Z977,Z977⟩,⟨Z2095,(R Z6664 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3162 127),(R Z7441 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,(R (R (R Z4967 u26 26) u76 76) u90 90),Z300,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6082 u44 44),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2241,(R Z6798 u88 88),Z2241,Z2241⟩,⟨Z3373,(R Z7575 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5261,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1529,(R Z6330 u44 44),Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R Z6948 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3633,(R Z7736 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5570 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1825 36),Z6530,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2961,(R Z7126 u118 118),Z2961,Z2961⟩,Z3854⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4756,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1044 u22 22),Z5995,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2131,(R Z6707 u116 116),Z2131,Z2131⟩,⟨(R u110 Z3222 110),(R Z7482 u44 44),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z359,(R Z5011 u76 76),Z359,Z359⟩,⟨Z1389,Z6131,Z1389,Z1389⟩,⟨(R u110 Z2330 110),(R Z6824 u44 44),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3437,Z7636,Z3437,Z3437⟩⟩,⟨⟨Z568,(R (R Z5430 u26 26) u90 90),Z568,Z568⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6366 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6991,Z2700,Z2700⟩,⟨Z3686,(R Z7762 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z753 79),(R Z5634 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1907 102),(R Z6560 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3012,(R (R Z7164 u44 44) u116 116),Z3012,Z3012⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4371 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5824 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z6599,Z2002,Z2002⟩,⟨Z3068,Z7336,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z213 1),Z4838,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1136,Z6027,Z1136,Z1136⟩,⟨Z2172,Z6742,Z2172,Z2172⟩,⟨(R u127 Z3261 127),(R Z7521 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5113 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6255,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6848,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3536,(R (R Z7679 u44 44) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6431 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7068 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,(R (R Z7834 u44 44) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4413 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z951,(R (R Z5863 u56 56) u112 112),Z951,Z951⟩,⟨Z2039,Z6632,Z2039,Z2039⟩,⟨(R Z3121 u116 116),(R Z7399 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4910 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1204 u22 22) u56 56),Z6062,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2214 u44 44),Z6778,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3317,(R Z7546 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R Z5224 u26 26) u90 90),Z455,Z455⟩,⟨Z1493,Z6308,Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R Z6883 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,(R Z7709 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z703,(R (R (R Z5538 u26 26) u90 90) u112 112),Z703,Z703⟩,⟨Z1809,Z6491,Z1809,Z1809⟩,⟨(R u49 Z2921 49),Z7110,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4661 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z987,Z5966,Z987,Z987⟩,⟨Z2107,(R (R Z6679 u44 44) u116 116),Z2107,Z2107⟩,⟨(R u127 Z3166 127),(R Z7448 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z6091 u116 116),Z1343,Z1343⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6803 u88 88) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3380,Z7588,Z3380,Z3380⟩⟩,⟨⟨Z512,(R (R Z5307 u56 56) u112 112),Z512,Z512⟩,⟨(R u86 Z1540 86),(R Z6340 u116 116),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2597 49),Z6970,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,Z7742,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1834 36),Z6538,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2977,Z7130,Z2977,Z2977⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4770 u26 26) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1052 86),Z6000,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨(R u63 Z3238 63),(R Z7495 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z366,(R (R Z5039 u56 56) u76 76),Z366,Z366⟩,⟨Z1394,Z6143,Z1394,Z1394⟩,⟨(R u110 Z2381 110),Z6830,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3456,Z7643,Z3456,Z3456⟩⟩,⟨⟨(R Z588 u44 44),Z5442,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1620,(R Z6375 u88 88),Z1620,Z1620⟩,⟨(R u49 Z2707 49),(R Z6996 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7771 u44 44),Z3697,Z3697⟩⟩,⟨⟨Z758,(R Z5650 u56 56),Z758,Z758⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6566,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R Z3016 u90 90),(R Z7172 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4379 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z5836 u56 56),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2013,Z6604,Z2013,Z2013⟩,⟨(R Z3094 u44 44),(R Z7350 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,Z6032,Z1168,Z1168⟩,⟨Z2176,Z6764,Z2176,Z2176⟩,⟨(R u63 Z3267 63),(R Z7525 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5144 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6264,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6854 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3546,(R Z7687 u118 118),Z3546,Z3546⟩⟩,⟨⟨Z669,(R (R Z5521 u26 26) u90 90),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6445,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7082 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R (R Z7847 u44 44) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4440,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z964 u81 81),Z5874,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z2060 102),(R Z6643 u116 116),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3126 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4924 u76 76),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1259 u26 26),Z6067,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2223,Z6784,Z2223,Z2223⟩,⟨Z3321,(R (R Z7554 u88 88) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z472,(R (R (R Z5231 u26 26) u90 90) u112 112),Z472,Z472⟩,⟨Z1497,Z6318,Z1497,Z1497⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6891,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3596,Z7722,Z3596,Z3596⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5560 u26 26) u90 90),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1813 u100 100),Z6507,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2943 113),(R Z7115 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4680 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z996 u18 18),(R Z5974 u88 88),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2112,(R (R Z6684 u44 44) u118 118),Z2112,Z2112⟩,⟨Z3188,Z7454,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z6096 u118 118),Z1366,Z1366⟩,⟨Z2312,Z6808,Z2312,Z2312⟩,⟨Z3412,(R Z7602 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5419 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1549 u90 90),Z6347,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2632 113),Z6975,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3661,(R Z7749 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z6544,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2990 u26 26),Z7136,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨Z179,(R (R Z4799 u26 26) u90 90),Z179,Z179⟩,⟨(R u86 Z1059 86),Z6007,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2156,Z6720,Z2156,Z2156⟩,⟨(R u127 Z3249 127),(R Z7502 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z377,(R Z5070 u56 56),Z377,Z377⟩,⟨Z1402,(R Z6152 u44 44),Z1402,Z1402⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6834 u44 44),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3463,(R Z7649 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z620 15),(R Z5485 u56 56),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1631,(R (R Z6382 u44 44) u88 88),Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z7004 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R (R Z7788 u44 44) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z762 15),(R Z5704 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6571,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u63 Z3025 63),(R Z7308 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4133 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4200 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R Z5744 u56 56),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6580,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z3050 127),(R (R Z7315 u44 44) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4818 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),(R Z6018 u116 116),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2164,Z6732,Z2164,Z2164⟩,⟨(R u127 Z3254 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z392,(R (R Z5103 u26 26) u90 90),Z392,Z392⟩,⟨Z1413,(R Z6164 u118 118),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6840,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3501,(R Z7657 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z634 15),(R Z5507 u56 56),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z6402,Z1655,Z1655⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7028 u44 44) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3722,(R (R Z7809 u44 44) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4397 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z937,(R (R Z5847 u56 56) u112 112),Z937,Z937⟩,⟨Z2025,(R Z6612 u44 44),Z2025,Z2025⟩,⟨Z3109,(R Z7378 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z244,(R Z4891 u56 56),Z244,Z244⟩,⟨(R Z1180 u88 88),(R Z6046 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2181 110),Z6770,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3291 127),(R Z7532 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5175 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z6287 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6866 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3560,(R Z7692 u44 44),Z3560,Z3560⟩⟩,⟨⟨Z685,(R (R (R Z5529 u26 26) u56 56) u90 90),Z685,Z685⟩,⟨Z1765,Z6460,Z1765,Z1765⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7089 u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3774⟩⟩,⟨⟨⟨Z88,(R Z4544 u56 56),Z88,Z88⟩,⟨Z970,(R Z5943 u116 116),Z970,Z970⟩,⟨Z2084,(R Z6655 u44 44),Z2084,Z2084⟩,⟨(R u127 Z3152 127),Z7427,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4958 u76 76),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1280,Z6075,Z1280,Z1280⟩,⟨Z2237,(R Z6795 u88 88),Z2237,Z2237⟩,⟨Z3327,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z503,Z5240,Z503,Z503⟩,⟨Z1510,Z6324,Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z6929 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3619,(R Z7732 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5566 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),(R Z6522 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2955 113),Z7120,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨Z146,(R (R Z4747 u76 76) u112 112),Z146,Z146⟩,⟨(R (R Z1021 u88 88) u116 116),Z5991,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2125,(R (R Z6703 u116 116) u118 118),Z2125,Z2125⟩,⟨(R u110 Z3213 110),(R Z7469 u44 44),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5008 u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z6114 u88 88),Z1376,Z1376⟩,⟨(R u110 Z2326 110),Z6819,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3432,(R Z7632 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z6983,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3680,(R Z7757 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z750 79),Z5601,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R Z6552 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3003,Z7157,Z3003,Z3003⟩,(R (R Z3993 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z5751 u56 56),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1990,(R Z6594 u118 118),Z1990,Z1990⟩,⟨(R u127 Z3061 127),(R Z7329 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4823 u26 26) u56 56) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,(R Z6023 u118 118),Z1130,Z1130⟩,⟨(R u110 Z2168 110),Z6737,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3258 127),(R Z7515 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5109 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1427,Z6246,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6845 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3521,(R Z7670 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5514 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6422,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),Z7057,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,(R (R Z7825 u44 44) u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4409 u26 26) u56 56) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z948,(R (R Z5857 u56 56) u112 112),Z948,Z948⟩,⟨Z2030,Z6627,Z2030,Z2030⟩,⟨(R Z3118 u116 116),(R (R Z7395 u116 116) u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z268 u22 22),Z4903,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1190,Z6056,Z1190,Z1190⟩,⟨Z2203,(R Z6774 u44 44),Z2203,Z2203⟩,⟨(R u127 Z3297 127),(R Z7538 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5219 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z6298,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6877 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3578,Z7698,Z3578,Z3578⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5535 u26 26) u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1783,(R Z6484 u116 116),Z1783,Z1783⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7107,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4636 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,Z5958,Z978,Z978⟩,⟨Z2096,(R Z6667 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3163 127),Z7444,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6083 u44 44),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2271,(R Z6799 u88 88),Z2271,Z2271⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5265 u56 56),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1530,(R Z6331 u44 44),Z1530,Z1530⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6949 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3635,(R Z7738 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1828 36),Z6534,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2965,Z7127,Z2965,Z2965⟩,Z3858⟩⟩,⟨⟨⟨Z152,Z4757,Z152,Z152⟩,⟨(R Z1046 u22 22),Z5996,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,(R Z6708 u116 116),Z2133,Z2133⟩,⟨(R Z3225 u118 118),(R Z7488 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z363,(R (R Z5032 u76 76) u112 112),Z363,Z363⟩,⟨Z1390,Z6132,Z1390,Z1390⟩,⟨Z2340,(R Z6826 u116 116),Z2340,Z2340⟩,⟨Z3449,(R Z7638 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z573,Z5431,Z573,Z573⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),Z6992,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3690,(R (R Z7766 u116 116) u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z754 79),(R Z5635 u56 56),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z6562 u118 118),Z1911,Z1911⟩,⟨(R Z3013 u90 90),(R Z7166 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4040 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4372 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5828 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,Z6600,Z2004,Z2004⟩,⟨Z3071,(R Z7338 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z221 65),Z4848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1150,Z6028,Z1150,Z1150⟩,⟨(R u110 Z2173 110),(R Z6745 u116 116),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u127 Z3263 127),(R Z7522 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z406,(R (R Z5114 u26 26) u90 90),Z406,Z406⟩,⟨(R (R Z1443 u76 76) u90 90),Z6256,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6849,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3538,(R (R Z7680 u44 44) u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5518 u26 26) u56 56) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6438 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),Z7071,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R Z7836 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4415 u26 26) u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z952,(R Z5867 u56 56),Z952,Z952⟩,⟨(R u36 Z2048 36),(R Z6635 u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3122 u116 116),(R Z7401 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4917 u76 76) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1205 u22 22) u56 56),Z6063,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2217,(R Z6779 u88 88),Z2217,Z2217⟩,⟨Z3318,(R (R Z7547 u44 44) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z5227 u26 26) u90 90),Z459,Z459⟩,⟨Z1494,Z6310,Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z6887 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3591,(R Z7713 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u110 Z704 110),(R (R (R Z5539 u26 26) u56 56) u90 90),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1810,Z6494,Z1810,Z1810⟩,⟨(R u49 Z2930 49),Z7111,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4664 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5967,Z988,Z988⟩,⟨Z2108,(R (R Z6680 u44 44) u116 116),Z2108,Z2108⟩,⟨Z3175,(R Z7450 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1349,(R Z6092 u116 116),Z1349,Z1349⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6804 u88 88) u118 118),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3393,(R Z7594 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z513 15),(R Z5310 u56 56),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u86 Z1541 86),(R Z6342 u118 118),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),Z6971,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,(R Z7745 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5578 u26 26) u56 56) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1837 36),Z6539,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2986,(R Z7132 u44 44),Z2986,Z2986⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4773,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1053 86),Z6002,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2144,Z6715,Z2144,Z2144⟩,⟨(R u63 Z3241 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z369,(R (R (R Z5051 u56 56) u76 76) u112 112),Z369,Z369⟩,⟨Z1399,Z6144,Z1399,Z1399⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6831,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3458,Z7645,Z3458,Z3458⟩⟩,⟨⟨(R Z589 u44 44),(R Z5451 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1621,(R Z6376 u88 88),Z1621,Z1621⟩,⟨(R u49 Z2719 49),(R Z6998 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,(R Z7773 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z759 15),(R Z5651 u56 56),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1954 102),Z6567,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z3017 u90 90),(R Z7293 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4380 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5838,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2015,Z6607,Z2015,Z2015⟩,⟨(R Z3096 u44 44),Z7355,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4879 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,Z6038,Z1174,Z1174⟩,⟨Z2177,(R Z6765 u88 88),Z2177,Z2177⟩,⟨(R u63 Z3268 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z5145 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1452,Z6267,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3547,Z7688,Z3547,Z3547⟩⟩,⟨⟨Z671,(R (R Z5524 u26 26) u90 90),Z671,Z671⟩,⟨Z1712,Z6447,Z1712,Z1712⟩,⟨(R u127 Z2850 127),(R Z7083 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,(R (R Z7848 u44 44) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4456 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z965 u81 81),Z5878,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2066,(R Z6646 u118 118),Z2066,Z2066⟩,⟨(R u63 Z3127 63),(R Z7410 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z284,(R Z4926 u76 76),Z284,Z284⟩,⟨(R Z1260 u26 26),Z6068,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2224,Z6785,Z2224,Z2224⟩,⟨Z3323,(R Z7556 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z481,(R (R (R Z5232 u26 26) u56 56) u90 90),Z481,Z481⟩,⟨Z1499,Z6319,Z1499,Z1499⟩,⟨Z2541,Z6895,Z2541,Z2541⟩,⟨Z3613,(R (R Z7724 u44 44) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u110 Z715 110),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1814 u100 100),Z6510,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2946 113),(R Z7116 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4681 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z998 82),Z5978,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2113,(R Z6686 u44 44),Z2113,Z2113⟩,⟨Z3195,(R Z7458 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z6098,Z1369,Z1369⟩,⟨Z2313,Z6809,Z2313,Z2313⟩,⟨Z3415,Z7604,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5420 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,Z6348,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z6977 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3663,(R Z7751 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),Z6546,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2992,(R Z7142 u116 116),Z2992,Z2992⟩,Z3881⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4810 u56 56),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1063,Z6008,Z1063,Z1063⟩,⟨(R (R Z2158 u44 44) u46 46),Z6721,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3250 127),(R Z7503 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z378,(R (R Z5088 u26 26) u90 90),Z378,Z378⟩,⟨Z1403,(R Z6158 u116 116),Z1403,Z1403⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6836 u116 116),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3465,(R Z7650 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z5491 u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1644,(R (R Z6390 u88 88) u116 116),Z1644,Z1644⟩,⟨(R u113 Z2745 113),(R Z7006 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R (R Z7789 u44 44) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z763 15),Z5725,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6572,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u63 Z3036 63),(R Z7309 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4135 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28200 ok28200)
