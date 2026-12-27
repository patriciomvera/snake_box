import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393368) (lf 990893079265738788) (lf 57349)) (node (lf 127004935774343) (lf 8264925057125391384604) (lf 8117513259410799607882) (lf 127004935774343)) (node (lf 6241804357) (lf 105014769303588) (lf 6241804357) (lf 6241804357)) (node (lf 8389615675) (lf 7748461248061741924360) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 131954483052598) (lf 8707836071577133973542) (lf 10403029131)) (node (lf 3825623077) (lf 131956429095008) (lf 3825623077) (lf 3825623077)) (node (lf 139103322218653) (lf 122610311200816) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 8117369110137863028748) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013707411) (lf 702640708586242064) (lf 129749620490288) (lf 12013707411)) (node (lf 4094124061) (lf 981897976518230094) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 127556167467078) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 101165002326064) (lf 3391797) (lf 3391797))) (node (node (lf 121508719730837) (lf 864776894657298456) (lf 7969903268128231079992) (lf 121508719730837)) (node (lf 127557845942408) (lf 122604942032908) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823)) (node (lf 3342691) (lf 1098989369685868618) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335435) (lf 927848736091652124) (lf 945863679390810148) (lf 1335435)) (node (lf 1400875) (lf 8265069172313467502620) (lf 9003056058540317540434) (lf 1400875)) (node (lf 1108007568553951382) (lf 122609103093796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 972852292208951304) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731940491) (lf 927848738507571264) (lf 7969876238833885413418) (lf 9731940491)) (node (lf 101717107957927) (lf 1080987067548958766) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537184) (lf 1099000916571226162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 882782497476739084) (lf 3318163) (lf 3318163))) (node (node (lf 1677910023) (lf 702640714760290320) (lf 828760193340211250) (lf 1677910023)) (node (lf 16980091037) (lf 1135039061855010902) (lf 16980091037) (lf 16980091037)) (node (lf 197920146923620) (lf 990902981514461258) (lf 197920146923620) (lf 197920146923620)) (node (lf 3522881) (lf 909824991196430386) (lf 3522881) (lf 3522881))) (node (node (lf 1319063) (lf 819750793317302296) (lf 8707854095871248138296) (lf 1319063)) (node (lf 14832722061) (lf 945832893937762316) (lf 14832722061) (lf 14832722061)) (node (lf 7852679251) (lf 765693309640589320) (lf 7852679251) (lf 7852679251)) (node (lf 3424633) (lf 1062970468271489116) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 107214867333178) (lf 118753162035236) (lf 13221601413)) (node (lf 15839084684) (lf 963865989043896366) (lf 15839084684) (lf 15839084684)) (node (lf 51133398212635) (lf 129757338239012) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 846758103201841164) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9731956871) (lf 1008919579315667022) (lf 882806686598234160) (lf 9731956871)) (node (lf 35737953558553) (lf 1080987068085829686) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 97866467393572) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 7084369458605781860368) (lf 9002920932959310135346) (lf 1269787)) (node (lf 141300197728441) (lf 122605479723016) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 120952655151184) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1044936278552674360) (lf 3293515) (lf 3293515))) (node (node (lf 4362346525) (lf 105561169854488) (lf 107757508804676) (lf 4362346525)) (node (lf 61028197556295) (lf 105014770171946) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121131109) (lf 846751500763168776) (lf 8121131109) (lf 8121131109)) (node (lf 3506559) (lf 846770192460890148) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9739988966106397196292) (lf 13087604856) (lf 1099008059235991588) (lf 9739988966106397196292)) (node (lf 35737416622097) (lf 927847087629516864) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555816989) (lf 1044940128319766570) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 990868890009763852) (lf 2105583) (lf 2105583))) (node (node (lf 44533509398537) (lf 131956026400858) (lf 1044942872669356080) (lf 44533509398537)) (node (lf 94905178124558541550665770) (lf 1080981571198697536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258181) (lf 1098986074036666436) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 846767999343362086) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569869) (lf 8265105194513416765456) (lf 7969840217733447778360) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 1004418174752014344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941739) (lf 1099000918718709842) (lf 1941739) (lf 1941739)) (node (lf 3539287) (lf 945863683820109892) (lf 3539287) (lf 3539287))) (node (node (lf 319523) (lf 131956428505112) (lf 8117540277710028996676) (lf 319523)) (node (lf 1728595) (lf 14966489168) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 74772159791112) (lf 16577781975) (lf 16577781975)) (node (lf 131954482741264) (lf 129749620228132) (lf 131954482741264) (lf 131954482741264))))) (node (node (node (node (lf 90119) (lf 13087211544) (lf 882808885621522468) (lf 90119)) (node (lf 8486285992611741450374) (lf 8043600157037493141532) (lf 9003002010946742485066) (lf 8486285992611741450374)) (node (lf 7852499033) (lf 105015306240036) (lf 7852499033) (lf 7852499033)) (node (lf 16980599003) (lf 9002839845076273135624) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476885643) (lf 878307492936286266) (lf 846770192460939306) (lf 11476885643)) (node (lf 7852154917) (lf 138554572603516) (lf 7852154917) (lf 7852154917)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 828739301948194828) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013756563) (lf 864770297587499024) (lf 990910671452045360) (lf 12013756563)) (node (lf 8389140541) (lf 9298167932724164952142) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 129757338239046) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 111060607123504) (lf 3424567) (lf 3424567))) (node (node (lf 8117414157133615939724) (lf 1134992876326060056) (lf 945857082321141816) (lf 8117414157133615939724)) (node (lf 12175328513094792527882) (lf 860285394758287372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 1099005860212703327) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 127553281785936) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 981891931620196380) (lf 1062957271447273508) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 8265123215508996046876) (lf 9003056064037875679324) (lf 12550791339)) (node (lf 5973401625) (lf 115461539381284) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 9002956938666584981512) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731940485) (lf 1008911880586788928) (lf 8707836073776157229098) (lf 9731940485)) (node (lf 135802102669479) (lf 1135039059170656302) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890961569) (lf 1044940129259290680) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 990868890010042380) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 837761899331797008) (lf 846774591849726002) (lf 12282159251)) (node (lf 516151) (lf 9298167939321234718810) (lf 516151) (lf 516151)) (node (lf 15638241449) (lf 1044946171204460618) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 990889784489246770) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 1135002771930857496) (lf 882808886426894396) (lf 1269911)) (node (lf 15906414733) (lf 990868890211549196) (lf 15906414733) (lf 15906414733)) (node (lf 16846332147) (lf 846758102933405704) (lf 16846332147) (lf 16846332147)) (node (lf 3187075) (lf 1099008061383540844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 113262785265742) (lf 134148203872292) (lf 2617319431)) (node (lf 26941189349415) (lf 1135002774884286510) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 860285396503117862) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 945837295004172300) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892706443) (lf 113262784872526) (lf 972878680487821360) (lf 13892706443)) (node (lf 8120705081) (lf 1080969476167958586) (lf 8120705081) (lf 8120705081)) (node (lf 1990887) (lf 122608700489796) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 9932685348) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 7084387473004291375120) (lf 1044932977064804402) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 1004400582565707784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224444023324234301610) (lf 129749620613200) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 103364025696316) (lf 3178833) (lf 3178833))) (node (node (lf 6509830169) (lf 1008919572671741976) (lf 1098986069003124804) (lf 6509830169)) (node (lf 131405532717199) (lf 105015307042866) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 990866690986508296) (lf 138554908754148) (lf 138554908754148)) (node (lf 734172510832263184) (lf 1062942977795899428) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1188963496839159812) (lf 1008913530592428078) (lf 972868784883105830) (lf 1188963496839159812)) (node (lf 1466419) (lf 105564391538752) (lf 1466419) (lf 1466419)) (node (lf 8389402717) (lf 105015977410608) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 801717702841729036) (lf 2056431) (lf 2056431))) (node (node (lf 79724190736521) (lf 131956429054048) (lf 118753161953328) (lf 79724190736521)) (node (lf 103916399648923) (lf 1080987068756918336) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 111057050353734) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 972868788909965350) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 1080983767000760336) (lf 882806686732550200) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 1044940126038065160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980517101) (lf 1044957723592818776) (lf 16980517101) (lf 16980517101)) (node (lf 3277149) (lf 1062957274131955780) (lf 3277149) (lf 3277149))) (node (node (lf 1400995) (lf 138554572242968) (lf 8707854102468317904964) (lf 1400995)) (node (lf 133605361377491) (lf 122610043224152) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 1098953083654111240) (lf 66528306077785) (lf 66528306077785)) (node (lf 89620666875928) (lf 882803388063301668) (lf 89620666875928) (lf 89620666875928))))) (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 972880879511109668) (lf 1204357)) (node (lf 128105521160359) (lf 837755300651417628) (lf 1098997064119550032) (lf 128105521160359)) (node (lf 1531287651155116100) (lf 107764957872164) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 16846250203) (lf 7748515291257270468616) (lf 16846250203) (lf 16846250203))) (node (node (lf 1155085) (lf 1008908582051905594) (lf 6936777505910978658346) (lf 1155085)) (node (lf 7852236837) (lf 819750797746552878) (lf 7852236837) (lf 7852236837)) (node (lf 1843423) (lf 97862910869554) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 7969822179145682452492) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 79172890460176) (lf 1044956066809086000) (lf 85771907383428)) (node (lf 106115557187741) (lf 8265123247394833252438) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781927) (lf 134155384815686) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 120956211920944) (lf 3391803) (lf 3391803))) (node (node (lf 270359) (lf 105564391079960) (lf 1098979471933440056) (lf 270359)) (node (lf 13893197963) (lf 882782499154460684) (lf 13893197963) (lf 13893197963)) (node (lf 1153054011731837160) (lf 630578717038575624) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3244397) (lf 990907376675291218) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 131954482839580) (lf 120952453644324) (lf 4630585349)) (node (lf 15772115115) (lf 9298167905236374257692) (lf 15772115115) (lf 15772115115)) (node (lf 8120967257) (lf 122610042732580) (lf 8120967257) (lf 8120967257)) (node (lf 139105067245789) (lf 8707854069482969071624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537246853) (lf 105564055994432) (lf 846774590507466800) (lf 10537246853)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 909830485197799484) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 1062926485121794060) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 1008898685172187152) (lf 882803388868755506) (lf 14429905047)) (node (lf 1564855) (lf 1135039062526099552) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1098989367538212938) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 846777894948012088) (lf 3211591) (lf 3211591))) (node (node (lf 1237135) (lf 131953609588760) (lf 8560199080687033729084) (lf 1237135)) (node (lf 129755929673868) (lf 1062926485121916940) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880243) (lf 972858892500008968) (lf 16577880243) (lf 16577880243)) (node (lf 3416479) (lf 882796790993436708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 123156577935456) (lf 990910671452045348) (lf 10134560903)) (node (lf 131403384971431) (lf 131953610522678) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 860288695306485802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 1062930885316018188) (lf 1056887) (lf 1056887))) (node (node (lf 7600842263877932630150) (lf 1008923975214694486) (lf 103358791122992) (lf 7600842263877932630150)) (node (lf 105565532897448) (lf 131953878564922) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925315) (lf 1004421477313478724) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 118757188632612) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 8265006115321614434320) (lf 9002983983354093436978) (lf 14698127515)) (node (lf 565315) (lf 74773166604296) (lf 565315) (lf 565315)) (node (lf 200119438647402) (lf 972892974609006674) (lf 200119438647402) (lf 200119438647402)) (node (lf 3342673) (lf 972880883537870908) (lf 3342673) (lf 3342673))) (node (node (lf 10805813393) (lf 981902372551442456) (lf 972885277557784644) (lf 10805813393)) (node (lf 130856783569038) (lf 107764958527556) (lf 130856783569038) (lf 130856783569038)) (node (lf 16913440996) (lf 7969741112153366380552) (lf 16913440996) (lf 16913440996)) (node (lf 864780748316999696) (lf 107756703318052) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11342520453) (lf 878304194132918326) (lf 7231952430489609371686) (lf 11342520453)) (node (lf 133602945163411) (lf 113260972933198) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492374438441861148) (lf 12818366512) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023615) (lf 76971183046668) (lf 2023615) (lf 2023615))) (node (node (lf 79724123619464) (lf 1135030262339436640) (lf 111056043720752) (lf 79724123619464)) (node (lf 9224227824150620029098) (lf 1135012667536113728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 14965932102) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 828755799857102890) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 1008885489422041104) (lf 8560172056890246201400) (lf 103914386186389)) (node (lf 15638143173) (lf 1062972116733624328) (lf 15638143173) (lf 15638143173)) (node (lf 2072813) (lf 1098997064119607384) (lf 2072813) (lf 2072813)) (node (lf 3440993) (lf 120956211920966) (lf 3440993) (lf 3440993))) (node (node (lf 10846928735012479320070) (lf 837761900137103388) (lf 990902974870536262) (lf 10846928735012479320070)) (node (lf 1089990970954113218) (lf 127558315311208) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943320) (lf 8560090965708674318344) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 107214597963800) (lf 1098976173398310948) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 1204359) (lf 878304192388087836) (lf 1098981670956531748) (lf 1204359)) (node (lf 127555698237606) (lf 864776898415689756) (lf 1099008059235991632) (lf 127555698237606)) (node (lf 1108007568621101266) (lf 6375915556) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 1206973497100812292) (lf 102265521111098) (lf 9002857878166480322602) (lf 1206973497100812292)) (node (lf 1499191) (lf 9298023799943902789678) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 990896933328093234) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 9002839847275296391180) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 1099005860212703280) (lf 85771907383428)) (node (lf 139100906021021) (lf 1080987070233313366) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361843598311524) (lf 1004418179181199434) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375425) (lf 828760197903614002) (lf 3375425) (lf 3375425))) (node (node (lf 188431) (lf 123156577386520) (lf 8560262128882793775160) (lf 188431)) (node (lf 14832722117) (lf 909832137485139980) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541480) (lf 7969624018563054534664) (lf 140753663541480) (lf 140753663541480)) (node (lf 3482023) (lf 1044953870738718808) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 1135014318951071772) (lf 972888576092618788) (lf 9463472261)) (node (lf 15906201741) (lf 819750800967778350) (lf 15906201741) (lf 15906201741)) (node (lf 15101272279) (lf 127556167467044) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719037) (lf 747678911399510028) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 1044932977064558640) (lf 3154255887)) (node (lf 1515577) (lf 927841586850152502) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 1004421476776607804) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 9003001976861882023948) (lf 3408145) (lf 3408145))) (node (node (lf 10330573028833030774806) (lf 6715398548333900709904) (lf 9002893911361545863218) (lf 10330573028833030774806)) (node (lf 96718788228421268288241696) (lf 630578720997998600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 122609640030288) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 101165002522680) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627507527822) (lf 1135009369000722456) (lf 1098981670956695612) (lf 8191210140627507527822)) (node (lf 1695823) (lf 12819005476) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1098959682066612232) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359103) (lf 1062940778772611108) (lf 3359103) (lf 3359103)))) (node (node (node (lf 747680011046158471) (lf 16107503683) (lf 1062970465587003428) (lf 747680011046158471)) (node (lf 1071961176664260774) (lf 1008908582387449914) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 105014769614890) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 846753699786424332) (lf 974943) (lf 974943))) (node (node (lf 44533509398543) (lf 117660831383638) (lf 1098981670956531760) (lf 44533509398543)) (node (lf 12886417576) (lf 8043708263219759530048) (lf 12886417576) (lf 12886417576)) (node (lf 8929278100447367282850) (lf 1044942872669577284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 134150351650852) (lf 3490079) (lf 3490079))) (node (node (lf 14698111115) (lf 7896134284241535614992) (lf 9003056040948131495986) (lf 14698111115)) (node (lf 1614019) (lf 105012487913480) (lf 1614019) (lf 1614019)) (node (lf 16175177963) (lf 1044957723190165586) (lf 16175177963) (lf 16175177963)) (node (lf 3490133) (lf 1098981673104474172) (lf 3490133) (lf 3490133))) (node (node (lf 15100813457) (lf 1135024762163740696) (lf 1098986069003206724) (lf 15100813457)) (node (lf 1513262256791076880) (lf 14966489158) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 7969759126551875895304) (lf 8121147447) (lf 8121147447)) (node (lf 981891930814890000) (lf 115454224236580) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 2885787659) (lf 981891933365026870) (lf 882796791798988838) (lf 2885787659)) (node (lf 1089971177395601554) (lf 117659019444310) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353243) (lf 122609103093808) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 1098955282677366796) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 138554572562556) (lf 115454224498736) (lf 1204243)) (node (lf 1548349) (lf 963883578008715342) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 118753631862854) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 972870987933220906) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682645) (lf 1134986279257047056) (lf 972878680487936056) (lf 121506840682645)) (node (lf 15571026116) (lf 105013293711372) (lf 15571026116) (lf 15571026116)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 945866982354993226) (lf 3162467) (lf 3162467))) (node (node (lf 96218610196615) (lf 131952670900252) (lf 1098993765584617542) (lf 96218610196615)) (node (lf 8929206034056095482002) (lf 134153237594228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 7231952413996934955016) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 107215269134360) (lf 909828284765110308) (lf 107215269134360) (lf 107215269134360)))))) (node (node (node (node (node (lf 90117) (lf 123158389325848) (lf 1044936275599491108) (lf 90117)) (node (lf 100617059360903) (lf 1080959578549895196) (lf 9002956974950468698186) (lf 100617059360903)) (node (lf 7852499027) (lf 122606955348004) (lf 7852499027) (lf 7852499027)) (node (lf 8255135803) (lf 7969822176946659196936) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476770955) (lf 107214598504502) (lf 9002983976757023670310) (lf 11476770955)) (node (lf 7852204083) (lf 123156577583200) (lf 7852204083) (lf 7852204083)) (node (lf 16980353181) (lf 127556167467056) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 8560090967907697573900) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161191059) (lf 92368640606224) (lf 134148203872304) (lf 14161191059)) (node (lf 8389107771) (lf 9298140911126400680014) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 127550328922182) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 103364025614384) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730829) (lf 981870486713761816) (lf 8560199078488010473528) (lf 121508719730829)) (node (lf 1663051) (lf 860280996711710732) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062977068226936936) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 115458653700176) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597579) (lf 963859940924637212) (lf 972885277557686308) (lf 1597579)) (node (lf 10994736881380318601250) (lf 1080977170736201756) (lf 9003002018643323879512) (lf 10994736881380318601250)) (node (lf 1777753) (lf 12818448420) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 990866690986868744) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731940491) (lf 963875884313002048) (lf 8560172049193664806954) (lf 9731940491)) (node (lf 101717107957911) (lf 1008901982096457774) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095471648) (lf 860290895269298232) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 882782498147827724) (lf 3326211) (lf 3326211))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 8117396152626348228658) (lf 3691192343)) (node (lf 1135012671898730652) (lf 1135024762164019286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175145191) (lf 990902975072010314) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 97866467639346) (lf 3547567) (lf 3547567))) (node (node (lf 1319055) (lf 1008901980485435416) (lf 9003002001051137835064) (lf 1319055)) (node (lf 15906463885) (lf 972882532268441612) (lf 15906463885) (lf 15906463885)) (node (lf 7852679219) (lf 81372987654152) (lf 7852679219) (lf 7852679219)) (node (lf 3449251) (lf 1098999265290518620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 105564391891008) (lf 120952453726244) (lf 13221666949)) (node (lf 129754989936780) (lf 1008901985317683246) (lf 129754989936780) (lf 129754989936780)) (node (lf 67626072694859) (lf 134153237332004) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131228) (lf 882786900220870668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745239183) (lf 131955221094478) (lf 101159767834672) (lf 11745239183)) (node (lf 66524816023607) (lf 1008906380142968886) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 101165002326052) (lf 3424537) (lf 3424537))) (node (node (lf 1946378259) (lf 8264961079325340647440) (lf 945853783786258482) (lf 1946378259)) (node (lf 141300197695649) (lf 74773166325768) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943787) (lf 122610311200848) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 1062950677062189112) (lf 3342667) (lf 3342667))) (node (node (lf 6509830173) (lf 1135012667535654936) (lf 972885277557702724) (lf 6509830173)) (node (lf 43435743043599) (lf 122606956216362) (lf 43435743043599) (lf 43435743043599)) (node (lf 991349) (lf 882780298319003656) (lf 991349) (lf 991349)) (node (lf 3539327) (lf 882798990016725028) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1188959098322862084) (lf 138549740724348) (lf 828753594659766310) (lf 1188959098322862084)) (node (lf 1369129474381430800) (lf 963875884648546368) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8389369947) (lf 1062942977796333610) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 1044912086343516172) (lf 2105567) (lf 2105567))) (node (node (lf 44533509529617) (lf 131956026663002) (lf 1062957271447273520) (lf 44533509529617)) (node (lf 94905178124558541550665754) (lf 8265123235300205346880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 1098986069003329604) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 882796796362391590) (lf 3309861) (lf 3309861))) (node (node (lf 10478020867438799962124) (lf 1080981567977472016) (lf 8117414170323392626744) (lf 10478020867438799962124)) (node (lf 1876165) (lf 972852292678778888) (lf 1876165) (lf 1876165)) (node (lf 16175177957) (lf 990910671653404760) (lf 16175177957) (lf 16175177957)) (node (lf 3359067) (lf 972885281584382020) (lf 3359067) (lf 3359067))) (node (node (lf 352291) (lf 123153356161048) (lf 8707836088069808390212) (lf 352291)) (node (lf 6107619411) (lf 115461539922002) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 972852292208689160) (lf 16577781943) (lf 16577781943)) (node (lf 107212048367632) (lf 134148203610148) (lf 107212048367632) (lf 107212048367632))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344088) (lf 103358791122980) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1080963976596471836) (lf 1098993765584617552) (lf 8486322021408760414342)) (node (lf 7852466245) (lf 122607492284452) (lf 7852466245) (lf 7852466245)) (node (lf 16980598971) (lf 8560136001704948105224) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624369291) (lf 927848738104918074) (lf 909820588183650346) (lf 13624369291)) (node (lf 4094107685) (lf 138549740404856) (lf 4094107685) (lf 4094107685)) (node (lf 778331) (lf 882803389875388466) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 7453313345080875483148) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161240211) (lf 963849490866044944) (lf 1044953867785797680) (lf 14161240211)) (node (lf 68723839311901) (lf 131955220742222) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 134148203790399) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 9932767280) (lf 3506487) (lf 3506487))) (node (node (lf 8117414155484147122316) (lf 95668786282520) (lf 972878680488017976) (lf 8117414155484147122316)) (node (lf 12175328519691862294538) (lf 1004400582834143244) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 1099008059235991647) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 129752305074256) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 1008895937198424092) (lf 1098986069003108388) (lf 1089541)) (node (lf 11745452171) (lf 1080983767806066716) (lf 9003074085033454960744) (lf 11745452171)) (node (lf 66526963769431) (lf 115455096930340) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852565098911132447113276) (lf 8117540244724680163336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537279629) (lf 1008913531800387648) (lf 9002983978956046925866) (lf 10537279629)) (node (lf 100617327796375) (lf 1135002771931463726) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564942040) (lf 1098983324787834936) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 864783497096069136) (lf 7969840214434912895026) (lf 14429642899)) (node (lf 516143) (lf 131956026048602) (lf 516143) (lf 516143)) (node (lf 16175145129) (lf 1062960569982378058) (lf 16175145129) (lf 16175145129)) (node (lf 3293509) (lf 1044932980017791026) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 864791188308672536) (lf 8560172059089269456956) (lf 1269903)) (node (lf 15906611341) (lf 1004423672578670604) (lf 15906611341) (lf 15906611341)) (node (lf 16443662547) (lf 882786899952435208) (lf 16443662547) (lf 16443662547)) (node (lf 3219847) (lf 91262686642212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 117659019796566) (lf 972892974139195428) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 864791195288076342) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733439131) (lf 860288695038050342) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 972858892768444428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745222791) (lf 1135020366734786638) (lf 1044936275599491120) (lf 11745222791)) (node (lf 8120639513) (lf 864793391090106426) (lf 8120639513) (lf 8120639513)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 111060607123492) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 8264979093723850162192) (lf 1062947375842721842) (lf 10537361555)) (node (lf 1153027620231151776) (lf 860288693024784392) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941613) (lf 129757338239056) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 909830488754569276) (lf 3211601) (lf 3211601))) (node (node (lf 4362346513) (lf 131955220398104) (lf 7969903274725300846660) (lf 4362346513)) (node (lf 130856783569098) (lf 122607493087282) (lf 130856783569098) (lf 130856783569098)) (node (lf 16913441010) (lf 1044909887320260616) (lf 16913441010) (lf 16913441010)) (node (lf 878287698908119056) (lf 97859890708516) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 9731907719) (lf 131953073610798) (lf 1062940778772693030) (lf 9731907719)) (node (lf 3959873587) (lf 1135012670488936512) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 107764957872176) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 828739301008605196) (lf 2056415) (lf 2056415))) (node (node (lf 88520417976457) (lf 131956429316192) (lf 120952453644336) (lf 88520417976457)) (node (lf 102816351084699) (lf 1008911877701107776) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 122609103093830) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 1062940781457539110) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020038606860) (lf 981863891657768976) (lf 882806687403638840) (lf 10478164998020038606860)) (node (lf 12027664488512300269574) (lf 1044909887320743944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974509) (lf 1062968272133914712) (lf 1974509) (lf 1974509)) (node (lf 3318163) (lf 1098986071150985284) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 138546787581976) (lf 9003002007648207601732) (lf 1466531)) (node (lf 120410953375891) (lf 120959098060892) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077753) (lf 6789203534629336137736) (lf 66528306077753) (lf 66528306077753)) (node (lf 107212852920344) (lf 97861903990820) (lf 107212852920344) (lf 107212852920344))))) (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 990895278289027108) (lf 1335429)) (node (lf 128104447402121) (lf 9297996768450533867548) (lf 1062970465587003472) (lf 128104447402121)) (node (lf 1761367) (lf 107758515421220) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 7969876220142187741192) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559947) (lf 1008913531397734458) (lf 7231925411090868355114) (lf 15944059559947)) (node (lf 1387172460931514418) (lf 9297978763947629002798) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1827035) (lf 945860937054306354) (lf 1827035) (lf 1827035)) (node (lf 1157563658807279808) (lf 8117396131735627300876) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85771907383428) (lf 1134986279256260624) (lf 1062970465587003440) (lf 85771907383428)) (node (lf 139101174472891) (lf 1080983771698380886) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108016365787996326) (lf 111063492853834) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440955) (lf 127553281785904) (lf 3440955) (lf 3440955))) (node (node (lf 778273) (lf 113260972589080) (lf 8707809059874974351416) (lf 778273)) (node (lf 15772377291) (lf 105012756267020) (lf 15772377291) (lf 15772377291)) (node (lf 1153054011731837160) (lf 6567671468958578475016) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3309933) (lf 1044950572203835474) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483134469) (lf 89620667629596) (lf 127550328717348) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 131951865298972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510288921) (lf 120959097602084) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245757) (lf 9003056017858387312648) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1155205) (lf 107215269593152) (lf 882803388063301680) (lf 1155205)) (node (lf 9076653869361651925142) (lf 1080969475899523126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564909216) (lf 105015977574460) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 1098955282677628940) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846089) (lf 131952670801936) (lf 7969876243231931924530) (lf 48932092846089)) (node (lf 1564847) (lf 1135030259722158176) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1099000918181838922) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 882806691967041592) (lf 3227975) (lf 3227975))) (node (node (lf 1564823) (lf 100063611633688) (lf 972880879511273532) (lf 1564823)) (node (lf 129757137682572) (lf 1098983321835044876) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315731) (lf 990873291009523720) (lf 16846315731) (lf 16846315731)) (node (lf 3441021) (lf 91264163037220) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208302727) (lf 123158389915744) (lf 1062968266563715108) (lf 11208302727)) (node (lf 131403384971407) (lf 100066833399862) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191345281055680184474) (lf 882810541734133802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 1098959682335047692) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 1008923977362178134) (lf 909830483788398640) (lf 1187857)) (node (lf 12886417590) (lf 1135039059975962682) (lf 12886417590) (lf 12886417590)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 120956211920932) (lf 3408159) (lf 3408159))) (node (node (lf 12550627475) (lf 1080969473349386256) (lf 8560280139982768406578) (lf 12550627475)) (node (lf 581699) (lf 909832137216704520) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 1004421478253002834) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277139) (lf 990895282047385660) (lf 3277139) (lf 3277139))) (node (node (lf 12953329821) (lf 1008923970718318616) (lf 990899676335702084) (lf 12953329821)) (node (lf 1071978770998050958) (lf 107762072412228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 9002758780282980319240) (lf 2023543) (lf 2023543)) (node (lf 878307490117713936) (lf 4698013732) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 11342585993) (lf 878307492667850806) (lf 7969822193439333613606) (lf 11342585993)) (node (lf 133603213598867) (lf 1135020367070330958) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101305051) (lf 14965850160) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 972854491231944716) (lf 1958111) (lf 1958111))) (node (node (lf 87970662170764) (lf 1135030264486920288) (lf 972888576092618800) (lf 87970662170764)) (node (lf 9224227824150620029082) (lf 8043744299713359953998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 115455096930374) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 846770198366617642) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 9298167898639304491024) (lf 8707746009480191049784) (lf 121506572230805)) (node (lf 14564237449) (lf 1098983321566609416) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 1099000919121363032) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 129752305074246) (lf 3490145) (lf 3490145))) (node (node (lf 10847144907794593103878) (lf 864783497901375516) (lf 1098989367538040902) (lf 10847144907794593103878)) (node (lf 981902380672499858) (lf 129755191083116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950812216) (lf 8707664918298619166728) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 102265520603160) (lf 846777889042399268) (lf 102265520603160) (lf 102265520603160))))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 107756837699620) (lf 1335431)) (node (lf 127554691580040) (lf 9298023790048298139676) (lf 8117540285406610391122) (lf 127554691580040)) (node (lf 999917878962176150) (lf 14965850148) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329366109) (lf 990866690986786824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1206980094371930122) (lf 107214866939962) (lf 882798990151155754) (lf 1206980094371930122)) (node (lf 93694038668630720082395158) (lf 1080977171944161326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555800657) (lf 1044940128856637490) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227907) (lf 7231970430594467725324) (lf 3227907) (lf 3227907))) (node (node (lf 10470203524) (lf 8043483056850111528976) (lf 1099008059235991600) (lf 10470203524)) (node (lf 12953559197) (lf 1008923972329013334) (lf 12953559197) (lf 12953559197)) (node (lf 197919140266084) (lf 972888583004946506) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408193) (lf 846774596413128754) (lf 3408193) (lf 3408193))) (node (node (lf 778263) (lf 16107503640) (lf 8707836081472738623544) (lf 778263)) (node (lf 15906463941) (lf 909804096918732812) (lf 15906463941) (lf 15906463941)) (node (lf 140753663525096) (lf 8117197971152999383048) (lf 140753663525096) (lf 140753663525096)) (node (lf 3252619) (lf 1062968269248233560) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 95668787241006) (lf 1044946171204288548) (lf 10000343173)) (node (lf 15906349197) (lf 837765199477293102) (lf 15906349197) (lf 15906349197)) (node (lf 15034163414) (lf 127550328922148) (lf 15034163414) (lf 15034163414)) (node (lf 139104664527069) (lf 81373256089612) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301739535) (lf 981897979403911246) (lf 1062947375842476080) (lf 5301739535)) (node (lf 4362543159) (lf 1080981570527608886) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 107764957888580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 91269397528612) (lf 3457297) (lf 3457297))) (node (node (lf 10330573028832560988168) (lf 7084333429808762830864) (lf 97861904154674) (lf 10330573028832560988168)) (node (lf 96718788228421268288176160) (lf 1004379691844468744) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846266603) (lf 118753631862864) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 945857086750343224) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 927847081589604376) (lf 9002983988851651575868) (lf 1318945)) (node (lf 44535523139655) (lf 9932890148) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 74770012209160) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 1098969576328445988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 11275272227) (lf 1098999263142838308) (lf 1122313)) (node (lf 1071961176664260750) (lf 131953878958138) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 972882534281707562) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 882782497342259212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 26939175837705) (lf 1135024766928781398) (lf 107756837699632) (lf 26939175837705)) (node (lf 1531963) (lf 1080977173152120896) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1062957277017636932) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 91269397610534) (lf 3522847) (lf 3522847))) (node (node (lf 14698373275) (lf 8043708236831480463376) (lf 9003074055346641010738) (lf 14698373275)) (node (lf 1663171) (lf 74773166686216) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 1062964968028889170) (lf 16175177963) (lf 16175177963)) (node (lf 3539285) (lf 107762072207428) (lf 3539285) (lf 3539285))) (node (node (lf 15101075617) (lf 1008926169741606936) (lf 7969939303522319876164) (lf 15101075617)) (node (lf 184723389923344) (lf 122609103700042) (lf 184723389923344) (lf 184723389923344)) (node (lf 7986667575) (lf 801715503818473480) (lf 7986667575) (lf 7986667575)) (node (lf 1008895936393117712) (lf 118753161773092) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 5033271307) (lf 1008906383028650038) (lf 7969876236634862157862) (lf 5033271307)) (node (lf 1089973376418857106) (lf 1135024765116842070) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832853149) (lf 12818448432) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 7231925394598193938444) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 138554572824700) (lf 118753162035248) (lf 5570453523)) (node (lf 4362575931) (lf 9298122896727891165262) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 122610042732614) (lf 16443547845) (lf 16443547845)) (node (lf 3309873) (lf 1062942980480794666) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638221) (lf 92369445945368) (lf 1044936275599605816) (lf 103914654638221)) (node (lf 14497120392) (lf 122605479755788) (lf 14497120392) (lf 14497120392)) (node (lf 16175194343) (lf 1062972122370768988) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 990902978628780106) (lf 3195235) (lf 3195235))) (node (node (lf 127005338443943) (lf 92369446699036) (lf 1098997064119550022) (lf 127005338443943)) (node (lf 6241853523) (lf 134150351650911) (lf 6241853523) (lf 6241853523)) (node (lf 2056315) (lf 828737102924939272) (lf 2056315) (lf 2056315)) (node (lf 113262784528408) (lf 101160438923300) (lf 113262784528408) (lf 113262784528408)))))) (node (node (node (node (node (lf 286725) (lf 16107462680) (lf 1062950674377408548) (lf 286725)) (node (lf 6715398561535624495238) (lf 783712105122873372) (lf 9002983996548232970314) (lf 6715398561535624495238)) (node (lf 7852417093) (lf 12818186276) (lf 7852417093) (lf 7852417093)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624254603) (lf 1135014320695902262) (lf 801734195516145706) (lf 13624254603)) (node (lf 4094058533) (lf 1135030262674980960) (lf 4094058533) (lf 4094058533)) (node (lf 1135030266232520860) (lf 129749620613168) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 9002812825677532119052) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013723795) (lf 819734300642705424) (lf 972892974139195440) (lf 12013723795)) (node (lf 68723570860061) (lf 1080987069696442446) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 129755190755398) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 107762072191024) (lf 3359031) (lf 3359031))) (node (node (lf 6936696433977169445004) (lf 1008892084880637976) (lf 8707773031077955321912) (lf 6936696433977169445004)) (node (lf 12175328519692063694914) (lf 105012756086796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 1062977062656868447) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 118757188632656) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335443) (lf 963877533110681628) (lf 990899676335603748) (lf 1335443)) (node (lf 10994736874783047434250) (lf 8043744272225569259548) (lf 9003056061838852423768) (lf 10994736874783047434250)) (node (lf 6510288983) (lf 6375997476) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792889672658419772) (lf 1098953083654373384) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537246859) (lf 981890282822516800) (lf 909820588586516522) (lf 10537246859)) (node (lf 135802102669491) (lf 9298167915131978907694) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471083827036192) (lf 882810542673657912) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178761) (lf 8560172032700990390284) (lf 3178761) (lf 3178761))) (node (node (lf 5838675991) (lf 783718703803252752) (lf 9002839868166017318962) (lf 5838675991)) (node (lf 532543) (lf 1080987070501748826) (lf 532543) (lf 532543)) (node (lf 15638257833) (lf 1004423676739420234) (lf 15638257833) (lf 15638257833)) (node (lf 3178821) (lf 945853788215459890) (lf 3178821) (lf 3178821))) (node (node (lf 1564833) (lf 131953072652312) (lf 8707908139066776682552) (lf 1564833)) (node (lf 15906611397) (lf 972854491702034444) (lf 15906611397) (lf 15906611397)) (node (lf 7718199347) (lf 801722106659618824) (lf 7718199347) (lf 7718199347)) (node (lf 3506553) (lf 1062977065341255784) (lf 3506553) (lf 3506553)))) (node (node (node (lf 882786900221427845) (lf 107215269986368) (lf 127550328799268) (lf 882786900221427845)) (node (lf 15839232140) (lf 131953073651758) (lf 15839232140) (lf 15839232140)) (node (lf 104576584825608357357961242) (lf 134148203995172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 81373256269836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892722831) (lf 131955221356622) (lf 909828284765110320) (lf 13892722831)) (node (lf 66524279136281) (lf 131953610129462) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1004413780731969604) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 103364025614372) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 1080963975791165456) (lf 972875381953134642) (lf 3959660571)) (node (lf 869299194305118368) (lf 860280996443275272) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 127556167467088) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 1098979474081218616) (lf 3490127) (lf 3490127))) (node (node (lf 2214797329) (lf 963883575726948376) (lf 990899676335620164) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 12819005488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1024117) (lf 74772159692808) (lf 1024117) (lf 1024117)) (node (lf 16107462723) (lf 93463857414180) (lf 16107462723) (lf 16107462723)))) (node (node (node (lf 1188963496369373188) (lf 138551552704636) (lf 846767993437683750) (lf 1188963496369373188)) (node (lf 167129056133136) (lf 1008911880922333248) (lf 167129056133136) (lf 167129056133136)) (node (lf 6241869853) (lf 105015306240048) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 1098955282677268492) (lf 2105535) (lf 2105535))) (node (node (lf 82209907429036952849072140) (lf 119859854639194) (lf 1098986069003108400) (lf 82209907429036952849072140)) (node (lf 94905178124558541550600218) (lf 1080983770221985856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 1099000917779185732) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 91269397872678) (lf 3326245) (lf 3326245))) (node (node (lf 10478164982626875817996) (lf 963849493148254224) (lf 8707709980683172020280) (lf 10478164982626875817996)) (node (lf 1613957) (lf 990866691188293640) (lf 1613957) (lf 1613957)) (node (lf 16175177957) (lf 1004423677678944344) (lf 16175177957) (lf 16175177957)) (node (lf 3391835) (lf 990899680093896772) (lf 3391835) (lf 3391835))) (node (node (lf 417827) (lf 1135030259721961496) (lf 9002983993249698086980) (lf 417827)) (node (lf 7718264915) (lf 122609640570962) (lf 7718264915) (lf 7718264915)) (node (lf 16577650871) (lf 990866690986606600) (lf 16577650871) (lf 16577650871)) (node (lf 1134996725959720976) (lf 828760191729549348) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1106053) (lf 92369916755996) (lf 909830483788398628) (lf 1106053)) (node (lf 8486322024707295297670) (lf 7084387479601361141788) (lf 990910671452045392) (lf 8486322024707295297670)) (node (lf 7852499013) (lf 105015708942372) (lf 7852499013) (lf 7852499013)) (node (lf 16846315739) (lf 9002857859474782650376) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624500363) (lf 963877535123947578) (lf 972870983906361386) (lf 13624500363)) (node (lf 7852236857) (lf 8264961095818015064110) (lf 7852236857) (lf 7852236857)) (node (lf 778327) (lf 105015306403890) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 828739302619283468) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161436819) (lf 1008885487810838544) (lf 1062968266563715120) (lf 14161436819)) (node (lf 8389107741) (lf 1135039061318139982) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 134153237332038) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 115458653700144) (lf 3522871) (lf 3522871))) (node (node (lf 8117414157133615890572) (lf 100066832859160) (lf 1044936275599687736) (lf 8117414157133615890572)) (node (lf 14698537163) (lf 860288693293219852) (lf 14698537163) (lf 14698537163)) (node (lf 132507192107241) (lf 1099008066416705644) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178861) (lf 134150351650896) (lf 3178861) (lf 3178861)))) (node (node (node (lf 872488965) (lf 1008913529384468508) (lf 5369282596) (lf 872488965)) (node (lf 15772016811) (lf 9298140883638609985564) (lf 15772016811) (lf 15772016811)) (node (lf 53332287348761) (lf 122609640030244) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792886373586534460) (lf 8707836055084459556872) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537279629) (lf 131954281570368) (lf 9003001993354556440618) (lf 10537279629)) (node (lf 135801968418983) (lf 8043618185729653817398) (lf 135801968418983) (lf 135801968418983)) (node (lf 1013431976714764448) (lf 882810542942093372) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 972854491232206860) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 927833891879370768) (lf 8117414167024857743410) (lf 12282159239)) (node (lf 1581247) (lf 1135039062123446362) (lf 1581247) (lf 1581247)) (node (lf 1080992019110461608) (lf 1062972121162809418) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342661) (lf 1062947378527305778) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 927841584031383576) (lf 9002893916859104002108) (lf 1564827)) (node (lf 129757137682628) (lf 1044940126306500620) (lf 129757137682628) (lf 129757137682628)) (node (lf 16443662515) (lf 81372987916296) (lf 16443662515) (lf 16443662515)) (node (lf 3375485) (lf 828753594659684388) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4765048839) (lf 117660831776854) (lf 1044950569250865188) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 927841590071377974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003407855819) (lf 105014769352746) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 990873291277959180) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13892706439) (lf 1135020368882270286) (lf 1062950674377408560) (lf 13892706439)) (node (lf 66524816023577) (lf 9298023806540972556346) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 9932767268) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 1080966174814453776) (lf 1098976173398556722) (lf 10537361547)) (node (lf 1153027620231119008) (lf 882810539452432392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639378441399517284) (lf 134148203995216) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244369) (lf 103364025778236) (lf 3244369) (lf 3244369))) (node (node (lf 6509830161) (lf 113257751363608) (lf 8117477227315245695044) (lf 6509830161)) (node (lf 122059683872910) (lf 105015709696056) (lf 122059683872910) (lf 122059683872910)) (node (lf 16443654372) (lf 1062924286098178056) (lf 16443654372) (lf 16443654372)) (node (lf 92369916657680) (lf 101158828245028) (lf 92369916657680) (lf 92369916657680)))) (node (node (node (lf 11342520455) (lf 131954482987054) (lf 6936777503711955402790) (lf 11342520455)) (node (lf 102816619585683) (lf 981897979739455566) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 107758515421232) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 846753699786522636) (lf 2056383) (lf 2056383))) (node (node (lf 720655664502898824) (lf 123156242038880) (lf 129749620408368) (lf 720655664502898824)) (node (lf 138001260109995) (lf 131954281218112) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 12818448454) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 1098969578476568614) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020239958028) (lf 9298140877041540218896) (lf 7748515317645549535288) (lf 10478164998020239958028)) (node (lf 12027736546106338197510) (lf 1062954524547579912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484325) (lf 1062968266563772504) (lf 16980484325) (lf 16980484325)) (node (lf 3375457) (lf 115458653700166) (lf 3375457) (lf 3375457))) (node (node (lf 1315106069256880132) (lf 783718704608559132) (lf 8707908145663846449220) (lf 1315106069256880132)) (node (lf 133605092909203) (lf 122610311659612) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305946681) (lf 7231925392399170682888) (lf 66528305946681) (lf 66528305946681)) (node (lf 11275624472) (lf 972875381952888868) (lf 11275624472) (lf 11275624472))))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1044938474622779428) (lf 1597573)) (node (lf 128105521160329) (lf 8265006121918684200988) (lf 1098999263142838352) (lf 128105521160329)) (node (lf 48934106587207) (lf 122608700391460) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 8117450172732132589576) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559941) (lf 131953878917178) (lf 7231952432688632627242) (lf 15944059559941)) (node (lf 1387172460663029796) (lf 1080966176827719726) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1827031) (lf 972882534818578482) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 8560117989505461846028) (lf 3187075) (lf 3187075))) (node (node (lf 10470203538) (lf 756690508969115664) (lf 1098999263142838320) (lf 10470203538)) (node (lf 12685107357) (lf 981902374564741206) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 111057050402890) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 129752305074224) (lf 3506491) (lf 3506491))) (node (node (lf 221207) (lf 117659019165720) (lf 9002956965054864048184) (lf 221207)) (node (lf 14698504331) (lf 76972189859852) (lf 14698504331) (lf 14698504331)) (node (lf 132507124990184) (lf 6789032397843495747592) (lf 132507124990184) (lf 132507124990184)) (node (lf 3342701) (lf 1098993767732379730) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630618117) (lf 107212853674012) (lf 129749620408356) (lf 4630618117)) (node (lf 12684976269) (lf 1135039057962696732) (lf 12684976269) (lf 12684976269)) (node (lf 8120901657) (lf 120952655151140) (lf 8120901657) (lf 8120901657)) (node (lf 141304224719085) (lf 9003074032256896827400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286285) (lf 1135012670153392192) (lf 97861903990832) (lf 1286285)) (node (lf 9076653869361651826838) (lf 864791192066850870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1004418178241675324) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 8117540246923703418892) (lf 3293453) (lf 3293453))) (node (node (lf 10330428900450345598984) (lf 92368641392656) (lf 8117450195821876772914) (lf 10330428900450345598984)) (node (lf 1581121) (lf 138554572243064) (lf 1581121) (lf 1581121)) (node (lf 7449960523) (lf 115461539381328) (lf 7449960523) (lf 7449960523)) (node (lf 3260743) (lf 101165002440760) (lf 3260743) (lf 3260743))) (node (node (lf 1564815) (lf 864793387331960856) (lf 990895278289190972) (lf 1564815)) (node (lf 1062970471896088716) (lf 1098955282677751820) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315699) (lf 1044916486538067976) (lf 16846315699) (lf 16846315699)) (node (lf 3506557) (lf 91264834125860) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208351879) (lf 16107503651) (lf 1098997064119549988) (lf 11208351879)) (node (lf 131403384938639) (lf 1135007172930797622) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 882798991828877354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 76969035464716) (lf 1007735) (lf 1007735))) (node (node (lf 26939175854093) (lf 131955757965398) (lf 103359462211632) (lf 26939175854093)) (node (lf 12416630952) (lf 1135009369001230394) (lf 12416630952) (lf 12416630952)) (node (lf 1990851) (lf 1004423676336767044) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 127553281785892) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 864770301345923088) (lf 9003001997752602951730) (lf 14698111123)) (node (lf 614467) (lf 909801897895477256) (lf 614467) (lf 614467)) (node (lf 200119438647396) (lf 1004423677276291154) (lf 200119438647396) (lf 200119438647396)) (node (lf 3375445) (lf 1044938477575929916) (lf 3375445) (lf 3375445))) (node (node (lf 15100813469) (lf 131955757334552) (lf 1044942872669454404) (lf 15100813469)) (node (lf 53331750412305) (lf 122608701046852) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147495) (lf 6789167505832317108232) (lf 8121147495) (lf 8121147495)) (node (lf 927848735286345744) (lf 111055640854564) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 756683911430455428) (lf 927848737836482614) (lf 9002857875967457067046) (lf 756683911430455428)) (node (lf 837769598262853778) (lf 1008923975550238806) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218715) (lf 111063492804656) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 990868890009862156) (lf 1958079) (lf 1958079))) (node (node (lf 87970662170760) (lf 16107462776) (lf 1062960569982206000) (lf 87970662170760)) (node (lf 9224227824150619963546) (lf 8265105228598277226574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 122609640030278) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 882798995385647146) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 131951059992592) (lf 9002893914660080746552) (lf 88521223348365)) (node (lf 15637979273) (lf 1098953083654496264) (lf 15637979273) (lf 15637979273)) (node (lf 7449927759) (lf 1044956066809110620) (lf 7449927759) (lf 7449927759)) (node (lf 3514795) (lf 134150351650886) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912192639614982) (lf 963862689703706652) (lf 120952453726278) (lf 10847144912192639614982)) (node (lf 1089988771729391762) (lf 129752305074271) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643491687329514818043960) (lf 9002812823478508863496) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 107214866432024) (lf 882806686598234148) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 1597575) (lf 878307490923020316) (lf 909834881834975268) (lf 1597575)) (node (lf 1044936279962468488) (lf 7896134290838605381660) (lf 9002984000946279481426) (lf 1044936279962468488)) (node (lf 9076798002144061571222) (lf 111063492804644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 1098953083654291464) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1206980094170578948) (lf 1135009371618508858) (lf 7453367404769078444074) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 1080981569990737966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537232) (lf 1062954527366152242) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3285391) (lf 846753701128798220) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 6936804531906789441586) (lf 1237015)) (node (lf 16980123837) (lf 9298167937122211463254) (lf 16980123837) (lf 16980123837)) (node (lf 1621361843598311524) (lf 972888576562495562) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440961) (lf 882803393432158258) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614215221262) (lf 11275272216) (lf 9002983986652628320312) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 105012756348940) (lf 13624713357) (lf 13624713357)) (node (lf 1990771) (lf 9002641686692668473352) (lf 1990771) (lf 1990771)) (node (lf 3375481) (lf 1098997066267263064) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 100066833752118) (lf 1062960569982205988) (lf 13221568645)) (node (lf 12617859212) (lf 864786797241565230) (lf 12617859212) (lf 12617859212)) (node (lf 51133398278219) (lf 129755190755364) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 801722106928054284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5301985295) (lf 981897981551394894) (lf 1098976173398310960) (lf 5301985295)) (node (lf 3825655833) (lf 8265123229802647207990) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 107758515437636) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 93468420816932) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210760) (lf 1080959577744588816) (lf 1098976173398474802) (lf 84628054252200188107210760)) (node (lf 96718788228421268019740704) (lf 105013293678600) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726091) (lf 122610042732624) (lf 15906726091) (lf 15906726091)) (node (lf 3195211) (lf 972878684514615352) (lf 3195211) (lf 3195211))) (node (node (lf 2214830105) (lf 1008911876090232856) (lf 9003002003250161090620) (lf 2214830105)) (node (lf 61028331806795) (lf 14966489124) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389599349) (lf 801715503818375176) (lf 8389599349) (lf 8389599349)) (node (lf 3408255) (lf 93461709930532) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13745036271623) (lf 11275624568) (lf 1062977062656868388) (lf 13745036271623)) (node (lf 1071961176664227982) (lf 102265856655418) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321755) (lf 990896932791222314) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 76971182948364) (lf 2105595) (lf 2105595))) (node (node (lf 44531361882121) (lf 1008926174237950042) (lf 107757508788272) (lf 44531361882121)) (node (lf 33539064487979) (lf 927847084408291392) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 1062957271447494724) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 801732003069575206) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 8265069165716397735952) (lf 7231970454783723536440) (lf 8043618171440365453450)) (node (lf 1728707) (lf 122604673957896) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 1062972121699680338) (lf 16980484331) (lf 16980484331)) (node (lf 3408215) (lf 909834886801080388) (lf 3408215) (lf 3408215))) (node (node (lf 1008911880453062800) (lf 131956025802776) (lf 8117513256112264724548) (lf 1008911880453062800)) (node (lf 1513262256791076880) (lf 12819005520) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880279) (lf 828737101985349640) (lf 16577880279) (lf 16577880279)) (node (lf 1008913528579162128) (lf 120952453464100) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 5033517067) (lf 1008913531129298998) (lf 8560172046994641551398) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 1008926174573494362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980386013) (lf 118760074313776) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 801717704855011340) (lf 8658067553) (lf 8658067553))) (node (node (lf 10134659219) (lf 138549404860536) (lf 120952453726256) (lf 10134659219)) (node (lf 35738222026781) (lf 8265123242996786741326) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008067021611204) (lf 120952655151174) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326257) (lf 1098971777499824170) (lf 3326257) (lf 3326257))) (node (node (lf 103914386137229) (lf 783712100156669976) (lf 1062950674377523256) (lf 103914386137229)) (node (lf 15570862216) (lf 105012755988492) (lf 15570862216) (lf 15570862216)) (node (lf 16175194319) (lf 1098999268176199772) (lf 16175194319) (lf 16175194319)) (node (lf 3228003) (lf 1044946174157324362) (lf 3228003) (lf 3228003))) (node (node (lf 100616656707719) (lf 1134999475544096796) (lf 1044956066809086022) (lf 100616656707719)) (node (lf 5973368901) (lf 134155385077876) (lf 5973368901) (lf 5973368901)) (node (lf 8389615723) (lf 7453313342881852227592) (lf 8389615723) (lf 8389615723)) (node (lf 117658683621400) (lf 945857082320945188) (lf 117658683621400) (lf 117658683621400)))))) (node (node (node (node (node (lf 548869) (lf 16107724824) (lf 1098979471933243428) (lf 548869)) (node (lf 8486322024707362447522) (lf 9297942725255005323292) (lf 8560280153176907939914) (lf 8486322024707362447522)) (node (lf 6241853509) (lf 14965669924) (lf 6241853509) (lf 6241853509)) (node (lf 16980599019) (lf 8707691939896383438856) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476787339) (lf 864793393975787578) (lf 828755793683021866) (lf 11476787339)) (node (lf 7852236851) (lf 16107503736) (lf 7852236851) (lf 7852236851)) (node (lf 1826911) (lf 129757338239024) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 7231952416195958210572) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161207443) (lf 837748699420622864) (lf 1062964968028782640) (lf 14161207443)) (node (lf 4362575901) (lf 1008919574282502222) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 129749620613190) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 9932685360) (lf 3408183) (lf 3408183))) (node (node (lf 8117288054694580748428) (lf 131951864545304) (lf 9002920936257845018680) (lf 8117288054694580748428)) (node (lf 12175256455500754599946) (lf 76972189679628) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 1099005865245966440) (lf 16040911023) (lf 16040911023)) (node (lf 3228009) (lf 120956211920976) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597587) (lf 981874339434151964) (lf 1044942872669356068) (lf 1597587)) (node (lf 10994736881380117200906) (lf 1080981568782778396) (lf 9003074076237361938520) (lf 10994736881380117200906)) (node (lf 8120901719) (lf 14965932068) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 7969939270536971042824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1155211) (lf 981891934036115520) (lf 8117477213021594533930) (lf 1155211)) (node (lf 101717107859607) (lf 131953073258542) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345474265) (lf 945860937456959544) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 9002893890470824935436) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 819747500822282256) (lf 7231970451485188653106) (lf 5838921751)) (node (lf 516155) (lf 1008926171352268890) (lf 516155) (lf 516155)) (node (lf 16175145189) (lf 1044946177043005514) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 972875385979732018) (lf 3195205) (lf 3195205))) (node (node (lf 1826977) (lf 95665565057048) (lf 9003074058645175894072) (lf 1826977)) (node (lf 14832672909) (lf 1004421473555382284) (lf 14832672909) (lf 14832672909)) (node (lf 16577896691) (lf 828743704423890952) (lf 16577896691) (lf 16577896691)) (node (lf 3539321) (lf 1099005862360285288) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1105927) (lf 113260973285454) (lf 129749620490276) (lf 1105927)) (node (lf 1433647) (lf 95668786888750) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 134155384815652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 81373256351756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745222795) (lf 113260637388878) (lf 101160438923312) (lf 11745222795)) (node (lf 4362543129) (lf 1135039059707527222) (lf 4362543129) (lf 4362543129)) (node (lf 1925351) (lf 107758515519556) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 107762072191012) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 819734305072136208) (lf 990889780731052082) (lf 6107144219)) (node (lf 1153027620231151800) (lf 105012487651336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772246187) (lf 127550328922192) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 882808890990297148) (lf 3539279) (lf 3539279))) (node (node (lf 4362346521) (lf 981897974504865816) (lf 1062957271447289924) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 14966489136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 972852292208590856) (lf 138554908754148) (lf 138554908754148)) (node (lf 138551552344099) (lf 972870983906312228) (lf 138551552344099) (lf 138551552344099)))) (node (node (node (lf 1188963496839159814) (lf 981891932828155950) (lf 91264834207782) (lf 1188963496839159814)) (node (lf 167130062790672) (lf 131954281611328) (lf 167130062790672) (lf 167130062790672)) (node (lf 68725718605853) (lf 105015708942384) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 6789167508031340363788) (lf 2056439) (lf 2056439))) (node (node (lf 82209907429036952849072136) (lf 1135026965952036954) (lf 5369282608) (lf 82209907429036952849072136)) (node (lf 103916399648939) (lf 9298140903429819285568) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 111063492804678) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 945847191145693222) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020239958042) (lf 8265123208911926280208) (lf 9002857885863061717048) (lf 10478164998020239958042)) (node (lf 56630687948871) (lf 1004423672310235144) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980517101) (lf 1044953867785855064) (lf 16980517101) (lf 16980517101)) (node (lf 3490139) (lf 1044942875622441028) (lf 3490139) (lf 3490139))) (node (node (lf 1368227) (lf 16107110424) (lf 8560280149878373056580) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 118760074805336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393785) (lf 1062924286098276360) (lf 66528440393785) (lf 66528440393785)) (node (lf 1135014318145765392) (lf 846774590507466788) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1138821) (lf 107213659275292) (lf 103359462211620) (lf 1138821)) (node (lf 101716168335497) (lf 1080966175619760156) (lf 1044953867785797712) (lf 101716168335497)) (node (lf 1531287651155116114) (lf 105015977410596) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 16846315707) (lf 882780299124572168) (lf 16846315707) (lf 16846315707))) (node (node (lf 7453250302387237781643) (lf 981891933633462330) (lf 1098971775351783466) (lf 7453250302387237781643)) (node (lf 7852204069) (lf 1080963977804431406) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 909832140035276850) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 7748461250260765179916) (lf 17248952513) (lf 17248952513))) (node (node (lf 7748434236364146507923) (lf 131951059206160) (lf 1098997064119550000) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 1135020364117508174) (lf 12953559227) (lf 12953559227)) (node (lf 16040911015) (lf 134148203995206) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 118757188632624) (lf 3359035) (lf 3359035))) (node (node (lf 270363) (lf 102265856147480) (lf 1062950674377605176) (lf 270363)) (node (lf 15772278987) (lf 882810539720867852) (lf 15772278987) (lf 15772278987)) (node (lf 141303419347177) (lf 666609719791681544) (lf 141303419347177) (lf 141303419347177)) (node (lf 3195245) (lf 972892978165776466) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483101701) (lf 131952335355932) (lf 118753161953316) (lf 2483101701)) (node (lf 12550758539) (lf 1080987066340999196) (lf 12550758539) (lf 12550758539)) (node (lf 66526426882073) (lf 118760074313764) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245805) (lf 9002983960264349253640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1187981) (lf 131954483134528) (lf 828760191729549360) (lf 1187981)) (node (lf 7010591510958326464662) (lf 7600923349557583544374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9445746397716005191840) (lf 882808887433527356) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 990868890010124300) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 963862688898400272) (lf 9002857882564526833714) (lf 14429642887)) (node (lf 1564859) (lf 131956428701792) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1098989367538040895) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 1098976175546335282) (lf 3162439) (lf 3162439))) (node (node (lf 1826971) (lf 1008906378532012056) (lf 8117477222917199183932) (lf 1826971)) (node (lf 120959836651660) (lf 1044912086343999500) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880275) (lf 945837294735736840) (lf 16577880275) (lf 16577880275)) (node (lf 3391869) (lf 846767993437601828) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597689991) (lf 119859855032410) (lf 1062964968028782628) (lf 9597689991)) (node (lf 96218744414351) (lf 1008906383364194358) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 860285396771553322) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 1044916486806503436) (lf 1056891) (lf 1056891))) (node (node (lf 13892968591) (lf 981902379597906006) (lf 1098979471933243440) (lf 13892968591)) (node (lf 106115288719529) (lf 1080987068354265146) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 972885278027612228) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 115458653700132) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 837748703581650960) (lf 8560262125584258891826) (lf 12550643867)) (node (lf 1597507) (lf 105012487831560) (lf 1597507) (lf 1597507)) (node (lf 200118431989860) (lf 134155384815696) (lf 200118431989860) (lf 200118431989860)) (node (lf 3293521) (lf 945859285773598780) (lf 3293521) (lf 3293521))) (node (node (lf 6510092321) (lf 1135020364117164056) (lf 9002920942854914785348) (lf 6510092321)) (node (lf 1071978770998050958) (lf 105015978131516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754148) (lf 1098953083654012936) (lf 138554908754148) (lf 138554908754148)) (node (lf 878301992559493136) (lf 103358119936036) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 9731907717) (lf 1135014320159031342) (lf 9002812839971183280166) (lf 9731907717)) (node (lf 133603213631667) (lf 131955221135438) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369885) (lf 122608700391472) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 882782497342357516) (lf 2023663) (lf 2023663))) (node (node (lf 720655664502898824) (lf 123158389522528) (lf 134148203790384) (lf 720655664502898824)) (node (lf 7010609527555859234970) (lf 1135039060378615872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6778560549) (lf 6375997510) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 801734202092830762) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 1080987065535692816) (lf 7969876246530466807864) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 1062924286098661384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941733) (lf 1062972122102333528) (lf 1941733) (lf 1941733)) (node (lf 3408225) (lf 118757188632646) (lf 3408225) (lf 3408225))) (node (node (lf 1368103) (lf 819747501627588636) (lf 9003074065242245660740) (lf 1368103)) (node (lf 133605361344659) (lf 127553281785951) (lf 133605361344659) (lf 133605361344659)) (node (lf 66527500640313) (lf 801715505831755784) (lf 66527500640313) (lf 66527500640313)) (node (lf 13087604760) (lf 990889780730806308) (lf 13087604760) (lf 13087604760))))) (node (node (node (node (lf 1138823) (lf 837759151358033948) (lf 1062952873400696868) (lf 1138823)) (node (lf 101166412513416) (lf 1080969474154692636) (lf 1099005860212703312) (lf 101166412513416)) (node (lf 103367511432038939215151126) (lf 12818366500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 8707745983091911983112) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 131954483085370) (lf 7969822195638356869162) (lf 9887580933094851559428)) (node (lf 1387172460931514404) (lf 1080969475362652206) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 1827023) (lf 1004421476105519154) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 8707691942095406694412) (lf 3195139) (lf 3195139))) (node (node (lf 10000416900) (lf 6420169578360718196752) (lf 1062977062656868400) (lf 10000416900)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 1621361843598311524) (lf 122609103142986) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3350935) (lf 134150351650864) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 119858042454040) (lf 8117540271112959230008) (lf 778267)) (node (lf 8634058124478159274122) (lf 122604942311436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 7231754255613330292744) (lf 140753663541484) (lf 140753663541484)) (node (lf 3285391) (lf 990910675210174552) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 1134996726765027356) (lf 111056043720740) (lf 4630814725)) (node (lf 15906349227) (lf 1134992876326813724) (lf 15906349227) (lf 15906349227)) (node (lf 66526963769369) (lf 122610311200804) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719069) (lf 81373255991308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1171471) (lf 1135014321366990912) (lf 972875381952888880) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8265069186607118663734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 972882535489667132) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 9002983962463372509196) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421454856) (lf 1134999474738790416) (lf 8707746006181656166450) (lf 10330573015638421454856)) (node (lf 96716463925156082222497824) (lf 127556167467103) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 115455096930384) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 909828289731313720) (lf 3293511) (lf 3293511))) (node (node (lf 1826959) (lf 131953878056984) (lf 1062952873400860732) (lf 1826959)) (node (lf 129757137633420) (lf 1099000914021089292) (lf 129757137633420) (lf 129757137633420)) (node (lf 16309182643) (lf 1062930885047582728) (lf 16309182643) (lf 16309182643)) (node (lf 3539325) (lf 972868784883023908) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208417415) (lf 16107503779) (lf 1044956066809085988) (lf 11208417415)) (node (lf 855780147877691534) (lf 864793394311331898) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 105014769532970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 828739301008506892) (lf 1007711) (lf 1007711))) (node (node (lf 26939175854089) (lf 131955758227542) (lf 1062952873400696880) (lf 26939175854089)) (node (lf 105565532897448) (lf 7896134310629814681664) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990819) (lf 1044942878508122180) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 129752305074212) (lf 3473695) (lf 3473695))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 8707908135768241799218) (lf 12550627467)) (node (lf 680003) (lf 1004413776705437704) (lf 680003) (lf 680003)) (node (lf 139104396091627) (lf 1044950569250971730) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391829) (lf 1062952876085444668) (lf 3391829) (lf 3391829))) (node (node (lf 12953329809) (lf 117655797940248) (lf 1062957271447371844) (lf 12953329809)) (node (lf 184724396580942) (lf 9932890182) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479)) (node (lf 963877532305375248) (lf 5369102372) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1138699) (lf 963877534855512118) (lf 882796791127900198) (lf 1138699)) (node (lf 1089973376620322978) (lf 131955758006358) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709890977949) (lf 111057050353712) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 1062926485121531916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87970662154376) (lf 16107724920) (lf 1098989367538040880) (lf 87970662154376)) (node (lf 9224227823600260169882) (lf 1080981572138221646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 118760074313798) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 93468421128234) (lf 3359023) (lf 3359023))) (node (node (lf 103914654638229) (lf 1135039057157390352) (lf 101160439038008) (lf 103914654638229)) (node (lf 15638143113) (lf 1099000913752653832) (lf 15638143113) (lf 15638143113)) (node (lf 7449731119) (lf 1062970471157170268) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 111060607172682) (lf 3539297) (lf 3539297))) (node (node (lf 100617059377319) (lf 1008898685977493532) (lf 134148203872326) (lf 100617059377319)) (node (lf 1089990970752647314) (lf 129757338566764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 6936804508817045258248) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 105564055535640) (lf 101159767834660) (lf 105564055535640) (lf 105564055535640))))) (node (node (node (node (lf 1204363) (lf 927831143905607708) (lf 107757508788260) (lf 1204363)) (node (lf 127555698237576) (lf 8043708243428550230044) (lf 9003002015344788996178) (lf 127555698237576)) (node (lf 1108007568621101206) (lf 111057050353700) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329235005) (lf 8117477194329896861704) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1206980094371930116) (lf 1135014320964337722) (lf 882798990822244394) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 1080983769014026286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106389051217826615441096736) (lf 1098983324385181746) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293443) (lf 9002857861673805905932) (lf 3293443) (lf 3293443))) (node (node (lf 1677910035) (lf 1080949682139791376) (lf 7231952437086679138354) (lf 1677910035)) (node (lf 139101174472861) (lf 131955757613142) (lf 139101174472861) (lf 139101174472861)) (node (lf 197920146923622) (lf 1004421477716131914) (lf 197920146923622) (lf 197920146923622)) (node (lf 3506497) (lf 97866467557426) (lf 3506497) (lf 3506497))) (node (node (lf 1319067) (lf 138549740404760) (lf 8560280143281303289912) (lf 1319067)) (node (lf 15906611403) (lf 76972189941772) (lf 15906611403) (lf 15906611403)) (node (lf 7986913395) (lf 81372987555848) (lf 7986913395) (lf 7986913395)) (node (lf 3408249) (lf 1044956069761974364) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 102265857007674) (lf 115454224498724) (lf 10000375941)) (node (lf 15839232170) (lf 927837192024866862) (lf 15839232170) (lf 15839232170)) (node (lf 67626206978123) (lf 129749620613156) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 828743704692326412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731956875) (lf 1008919577168183374) (lf 846777889042399280) (lf 9731956875)) (node (lf 8120639543) (lf 1080983769550897206) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 122608700407876) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 9932505124) (lf 3375385) (lf 3375385))) (node (node (lf 10330573028833030774792) (lf 783705508053106704) (lf 8560199075189475590194) (lf 10330573028833030774792)) (node (lf 106115557171361) (lf 81372988039176) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726059) (lf 120959097602128) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 990893083024130104) (lf 3244363) (lf 3244363))) (node (node (lf 2214830097) (lf 131954280759320) (lf 8707908141265799938108) (lf 2214830097)) (node (lf 61028331806791) (lf 105014501736486) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389599349) (lf 828737101985251336) (lf 8389599349) (lf 8389599349)) (node (lf 3441023) (lf 828755793682972708) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13745036271621) (lf 11275272259) (lf 1099005860212703268) (lf 13745036271621)) (node (lf 8781505959233624260750) (lf 1135009371954053178) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 1004423674591936554) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 972854491231846412) (lf 2105591) (lf 2105591))) (node (node (lf 44533509398541) (lf 1008926176385433690) (lf 972885277557686320) (lf 44533509398541)) (node (lf 94902964506261946789871642) (lf 8043744292016778559552) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 1062972120760156228) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 828753600833847334) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 1080977169930895376) (lf 846777890384609336) (lf 1286173)) (node (lf 1613893) (lf 945830694914506760) (lf 1613893) (lf 1613893)) (node (lf 16980484331) (lf 1098993765584724050) (lf 16980484331) (lf 16980484331)) (node (lf 3424599) (lf 107762072289348) (lf 3424599) (lf 3424599))) (node (node (lf 303139) (lf 1135026961187029016) (lf 9002956971651933814852) (lf 303139)) (node (lf 184724396580880) (lf 9932890192) (lf 184724396580880) (lf 184724396580880)) (node (lf 16577880247) (lf 882780298319101960) (lf 16577880247) (lf 16577880247)) (node (lf 131952335257616) (lf 127550328537124) (lf 131952335257616) (lf 131952335257616)))) (node (node (node (lf 9597722763) (lf 131953610481718) (lf 1062940778772873254) (lf 9597722763)) (node (lf 4094107699) (lf 119858042699866) (lf 4094107699) (lf 4094107699)) (node (lf 15101304989) (lf 120959097602096) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 7969795157547918180364) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094675) (lf 138551552344184) (lf 127550328799280) (lf 10403094675)) (node (lf 68723839311931) (lf 1080983771161509966) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 122610311200838) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 97866467393584) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 837755296490422296) (lf 1098979471933358136) (lf 121506572181645)) (node (lf 15571026056) (lf 76972189581324) (lf 15571026056) (lf 15571026056)) (node (lf 16175194287) (lf 1098999263142862940) (lf 16175194287) (lf 16175194287)) (node (lf 3309923) (lf 1062960572666839114) (lf 3309923) (lf 3309923))) (node (node (lf 127005875314855) (lf 6715398554930970476572) (lf 1098989367538090058) (lf 127005875314855)) (node (lf 7852466259) (lf 105014500835364) (lf 7852466259) (lf 7852466259)) (node (lf 8389615707) (lf 828737103596027912) (lf 8389615707) (lf 8389615707)) (node (lf 117660831105048) (lf 972878680487821348) (lf 117660831105048) (lf 117660831105048)))))))
set_option maxRecDepth 524288 in
private def p33093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107624a841c855f0cc415742b386620aca4e0c32f138109f60f5827c84ef07ac13b427b83d609ea119c1e904650fde1ae83f68833125420c441b892a106a1a3c32d068d0d261968348868b0cb41a244af892212ba22cc49308b11156249845488a7124c22944578926115a256c491095912ae24884aa89631244258530186ba4c02964c1d3259149c624a9270a52b07ac94a5273866249ca2aac1e70aa94d0627985c8a67f04e499ec7710d871e8c361533b9fc6186c7ee46d38da6067299cc4f30a5a4cde26485c88e131e8c3844ee79dce3bb299ac1d30695031e06580c700514cce244868509414cb6342843308d64c6c957932ca6634cc41ff840b1ec14cc67c784051ec50fd61ae83f49dcf3b9c2028ee2a65f0ccc0619264a65b070417e932b828a059a994c681091a4c841f187630eca1eec3d8876d0eba4b4c0c88416a64f1a04218846b26364c960e193238eee059c367c7230d9d4c360e7930ca643052430183e308894c7e30582f0894b122425249d3886a10c421389d28af715ec2bc84d88be3122434092d30be24c763b887a18f461e8298dc489038611ac25053198a1a14b298bc053007601d298ac65f0cce190a1fac5b707e94c4e0a680a503094c4634385690c894c3e24a85e1083d0fd608683f4a61b122434284a125460cea985c35b0a8e1362179c32f05e51bd638b86f4a613275c91b83e316354c1e08183f6803b005400e8074a60b00ec089904b803201d2810d02108020fec8115021a096101c8105303892a124421d5301892612541f845118a22143c33b52ff86ba040c1fa52fd8c160bca97dcecf08023b4a94cc68725314be63458348a5ef0d741fa52f58f121aae3b586aaa5e743bc87b83bb22054bc68e491cf07764762977c1e70a1a081a976c0b904954bae0e8831909064b9a17ac32f05e94ba6197860b05e94b9e0a78188a5cb19ec2df86268157074405580f284bb0ccc12e52e3865a074c1a252e189c2147296fc2590b07161c2c184d889671a34259434d8d220d3296ed2dd1bba037473552dd81be03846ca422783c601f4113472b8ed61caa96dc4f70c7a172296cc63f0b954b5e0ea866b0cba11fc25852d5898e132430b52d388621282968c69109614b3e3458648a59b1a440ed834aa597030c07952c9863e4b1e345834aa58b19fc19c52c383ae0d2a960c35109ce0d8295fc691257d03de03e822481e303dc0d180f0a57f12440ed84b2a57b4af427684e923dd4af681484e520550fe608683f8853b0ca414e52bb8d4e1c9a94fc325253d4ae60188360a56f00a4927827105654ad638c86f78f761bda959c1a5036a03ba958c48909460594957c76f255b1ec43645263886e498a955c6070c0a1362104c1e704114aa6196834ca54f13cc29652a5828e111a1e9c497019e0f4a951c71f0ee71dd43b952a1863a191294fc1cf06794a76301814905c54a6e1978613253315e433b529789260cbc30a8676a52b16dc0868278831b169c2e6418b8316067c0c6527f897649fc2a952938a0e01341b75291a4724a3e031928d8dbe1a9e3d586a6a51715fc2cb528982024a1e01f817d02214a163438642a5071e443705281805a037404c527f8f1a1ea43bc527d8a62153a93dc5330a9d49e61b092778aa649d639487918f361e42939c5e502620aca39dc73b0f521c920f6c03503c613bc0f652718bca04c420e526f8e761ea4357526d824a175c09e85f724d71b143ba87a4a4d315f42cb52678346068412e866f056949962bf825ca4c70ca409185d9053e17dc38287bb0f39046e3048454822b046c0088114a4c3124425945558a1a08441538057041515462aa84b70aa1166e37381108b2b1654330859aa4bb12e428d46e781fe03f40dc464da4ba1b9a12dc33304b50f4e2c483d28c97192c32e864ca4af001c0019256879f125c1e747378ed61cda397c7a90e751a5634a872ea4bf0014000850303e549763d487828ddf1ea4377525b8e621cf23a0c5330e81427600280030a6608923a9c5330a62427234ec69d0ea5496600380010f0b14041b646998d321e12398c6990e61495e29883888e831e342a946f18aa61cec3d4878c84af0ccc12b46a18d421d02374c6e90f561bc292ac7a90dcd494e281851c8f33040c08c46bb8f321aea928c12b025e00a2927c12d025200a21a5c32d0695039e05c826101cd49362cb84f10b312ad6249838d079d270618881d30695174638787bb0f590cee192833a8b97174426085ca936726cc16482bb14a526ce53482bf149526ae4d989c105960afc4d549c193662ad415e89c093670b2415d82c71365275e2198431084a275a925c1a103520622924c1e7003a132c1065247834606ac0c4523d85420b4a91cc1df03d93f9e0f384c904de08327f2cfe51fce48f2897d239225e09fc1458feaa25f44a4140900e9fcf3f9c80c8281225d3f967f2828d04fe0a2c7f8523fa47e0a341458fe2a48b199432e814f05e53f9e141828f1fcd490e457886d04c21f82920cfcf051242c291ed23d1fcb490414382911fc949068038285224948fe7e68291219d48f67f9911d0512459a91dc2c70592202291cd1211ff60a148af5237a46e10c42138b10a46f2c9c2128b14a46b00fc08c523387fa101c7c85231a46200b40178e36a463367c0198d8ea45f135c26a806d00e200a2916c1cf0671) (ReplayFast.packedGroup 6 0x2b440a286010d920f5458582e5154e02e4a029407158a09ac17194098e2a1b340b35407859e2a1aa02cad10c02051423681c309124aa432f94050d8e059aa02c70f280a0b8c1358ac4a80b0c9c38786a305c6047413482b285cb05141e9934d07060e341108b2b05ca1dd438b8714a807051c22254018356115a9fec30f068a0ae454382cf13ce4ff456253ff812209029fcc1f704b2095c33793f8a7fb048c0b680db02694fee0fb825d27f306c415a53b3861e4eca9a6c0cf26994fde04c93f58d6e1cb29f9c72d06c14fc634c8726a7db062c923818927da03ba9f7c1d5275d4fb601d806b02954fae01d86d900514fa601d93e78db201d29f2d34909414f8e27985cca6e318249b853e18ad2165a9e7c1c308664f3c98d53df82a211dc0c4535d839e4d729eec4bf099e17329edc6cd0e3d4f6634692b6a76b1a1c2b4928aa7674ed4114834b033e068c9d953d78d1e4b0a9d8c1452761052e0a5814d00514f562a58244a7630c149d853d383ae4b1a36bc2ab04f11aee35d86d6a7a312949e7d33d027d4f3627d85cca7971a243058648a793177433b45b18b6219da9e3c68f06954f160e992e6a78714749e0c6990dbd4efe330825ca77b1c7c3b984a4a777182423a8648a5d308a49c881ab25d14ee6185867f06754ede236867d09454ed6114865d0cc20bd40d59390a7674e4433482f4a763180417253af8d1a12c29d6c68d26d54eae33f833b0c524ea63cb871aa6f31a249bc53a788fe07543d453a5894a4cf409e53a38d321e3a9d0c68908fa4d629b6c47d0d124db29cfc33926aa04f29ced24f05690f1e05e83c6a737185422c41438286059a9ccc56509b14e5e0508028a72b15ac2ca536184c202e419d936101c94e4e307815304e60bda9c8c22904b54e3e365938d8d8604e29c5c7630d8d1b4e95686d2a71315ac9c3c52b0b294e161cb83b08f6f1b3c3db538380e603c2969c52b25a5111e0a48446a70308cc120537f818602aa9bec05304114dee2868208a6f3075424084b0a6ef11f42585375828e119c9b9c5ff088d4dc61c68456a6df4a0c2a9536d83b612c29b5c1d50de94da61c6936782b6185422b536587a219bc20f5363818a03ca9b0c6bd0e3d4d7e061825aa55f4abc0b4535d8d0a0cec9add2a309454d660ec84b0a6af4ab436053558d8a1c7a9a9c1470bfe0f8c2225351818608a49a7c57f04b54d362c4825a849715dc125534b8f2e1ee29a4c7970edd0d36196834c8deb11fc25846db8dea1b6a9a3c12502714d163be876c8db3013c02881b88d3f1a7c36c534389e214b2994c19d0f014c862be83d0a613005c03a52ed89e24c6296fc57d0b214b4e2be8598a5a33f442758fe2a58b097493285870a594ae62028f04a56f15ac94552b18afe0962952c10d0b6e09ea94cc00d0032046293cc62709ca18a2936c331256d0d461a89278a4cf175c99445f1886217c2931c9d3261148b619992de8f87070c95847c1805e4a423dfc42f24d91ef69988f6a8f771a0496947b1858a498a3d7c48b2641181e30392988f570cac97647a989224b423d1c32525891e6e1a892b881ef14dc07b47858d1e165a3bac48b25491dae0d2926686a70d4c3c2476789c648e219ec3250679088e0f18222844b078c11240e78396039a251c48909450da61a9836886df0d4c1b7429f86520a7a0fac1e103e907ce0f081f283e307840f8424b8656092a1c4c35507110a6e194829a85c30c9c170424d86560932391c32524590ce61928338866f0c9419b436186a20d821b5c35306d50db61a9836c87cf0d5c1f344478916111a1e2c48f07891b5639186d48e431c8c390470d8e461c320cec77503391d663ba87588d9b1dd436647458eea1d1238bc7750ecd1af63ba86bc8d8b1dd4362400b8e2e002a37ec7170df91b9638b86e48d6f1c5c35b46ad8e2e1ab234fc76b0d3d1d3e3b5874e8d6b1dac35a47038f461c0a3afc7a30ebd1e5e3d887ae8ecb1ec43b247578f621d5a388c7b10e211c063d887008efb1eec3be46a38f761a8a3b1c7bb0ec51c3e3dd870e8e0b1eec38247698f2e1da23a6c79b0e991cfe3cd873e8df31e6c37c46b38f361aca3a5c7ab0e951de63d487788cb71f0c32d47b98f7a196a3c0c7c10cb51dfe3df865a8efb1ee432d44bb8efa12ea3bdc77b09751de63bc84ba8db71e0425d46d98efe12ea0cec6d903391b5e36b819c8dab1b6c0ce46d18daa0672351c6d10339002e351800a8d3f1a7c005469b8d36002a34bc69700151b260e1848909461dbc3d886c926550b7e19382de85c70c9c17142e5864e0b92222c48b0889105e2468416878f123c1e3438786aa0e1a1c5c35507150e161aa838489431224250449d8912127224fc489093d4cce0e79332a63f0cbc98f411b8926046a259c49109654be619692f8869b076c1a6530b83d24c2a97ec32f25f94bae05692eaa60f0d74983529f8d0a4a7a113c537044d4b2e0eb92ca87f316dc1fc529d864e4a72949c35325254996199926484b30ccc12c425f8666097a228c49308a10e5e1ad8396879b125c1e643cb892e0f2a1e8c49707a10ac619882b0856b0cc415a42b786620ada1f8c35d07e10bde19782f685e30cbc17842ef865e0bba105c1e70415081e0f38206841b079c106427583d609d213cc1eb04f10fce1ae83f2840b079c1024421892a108220fc495083d)) (q (ReplayFast.packedGroup 6 0x30441ce8b588d631ac43538062a9730cc4196851f12a60b0c4a253a3a9d630f41208bcd1872305ca668b59983a14c45a9c4dd0a02146c9d1854e969f1abc3978388968f06d433a83d1169e2d1c5ac8b5301be52e2a75d2ff179a19d40da8665034a305c6088b7d29cf0e6c1e88c23183a0eec602895f8b3203cc06f895ea917496c1c452ff86be2f34a6e8c3906c21c9c34c92fe979b522c5dc948b177e0cc419992ef0422539c5e654e98c360d42a45c331177e0ccc286948a98033004a668c1ca9cf0a04a6c8bc8a9cb01e403d8c53299a3302a71c245047a538629f8232a9bf526c91c4c938096324a64dd4d919355376a6e84e309c23042a6eccd709de30e228cc6990a31536e1978331020209f2a64c12528aa52569358138a5ff305c970c5010a35343627b949499c311241f84ca380960192649c0db00c52cf626785c8812f536404b8c111912536c1428ce1195a2f4427b863d2991025e04b94d918122cf4606d49f18192dce2d592fe967b0cbc196828304fe310c5dc8c0f0c7a0c8c0af817d046e2df4600803506c24fd4625409786620ccc01b92e119260a141408b7309ee34346518237047648e437186b5012e2cf4029820d09924b6a59ed4c91679025e197832d0646057ca648b7917822f1406d8079012d532619883330b9e1324a45c20d1b0f003400c81169a1b18f4651d49f1945327e107948a96e700dc6868d8719561404a6e820f16e6012ca6483609927536464f84f70b9a172c2d5863b1926100464c52e1806e53641448c8d193648e436f86990b864b82a6ec331065a0b42a6dcc1105123222a6cc32f06620ccca6bc27704ea1324a6ac0190419534e0418232a9a301e404c44ff86620ccc27f8501041a014c5a754cf898e0832a66c32f0666532e2a3808d04655326198832d0e5a1c9c356869900ca147416582d31955531e9e0851aa98b14dc1c44d35877634fc21e8d3498f7036c06e8c7aa98710bc21b8960a9832594488842d12e14a369469238833b123c05e819ca97f1cc434b54bd920a0b0c48454bb8cea19942cc81b507a22e4c5cc94b98776257aa5bc6e10f22153aa5ad3db02cd52b603d94aca96714041b454b180fa14dc1c554af80f60272a56c6e30d6a0272a55c5ab0b8d52a61978331294f04342db827ca94b312404c4bff95da0b145594bbf977e2ffaa51c4dd0a9d52862d68276989701e404e4c498d661b825dfcbbf18920a04625949f86620cb4169549d8b564f8aa4dc6e30e560d82a4cc17f2469525e31d85caa92b18ec2e754938c820c8aa48c50100960dba970c50125c1523e01d948d8206045a5dfc32f066250cc5df548b86620ccca44c053040951862179460a90f0c9c300877ca90b1c1438c5483806e3bd22dac1e903ce09621f6c3ed084116c62da85b0a903180431454058052031ca02547f8d1a4d62a3ec25b04ba08b40fd84d8a8f7197c20f54798cbe19bc2c9547788be17fc33e81c3276e0c34a145475815a07440c454738a2a0df2a15c67d2855030605f80c100514dde3449376a8e3051430082e2a8db11f4a36546f83b61ea2a36c6890ae20c5c324546b8bc60adaa34c67d08be128aa33c1d924c1519618d834aa8c711b40b45461824a175c20b545f8e121c4aa2ed3490c594abe0e1814708c24abc25053a5858a4e9214fc2c50246176414f545b82621082a2cc45f1311515e0e4813ca8ab175c2f953a582464e92085c10b020e06e29d2c681039210dc9d254538d1e4a2aa28c1c7061219fc1638338a89f053c17a530d88d210cc98646d79fce1b5aa26cb2f12ea0f54585544b8b12033c1e8544982ee1b9aa23c603088d51161908571016a0912a21c14f25f9510615d89468da316b49e646bb8b5a1732101c14708ca059a065c0cb0406097206bc6bb01c903560a28327037e035c0b180d501b604d636886c30269035e36586c70d861a8c06b8134a87f13dc2e4543d809207d2a11c589284550ee12b81b1056d50e60de81668e171b14385538fa71e05b237ac2891bd10b9617286f515d950de33385df0bca4bfc22a543582520abaa17c0b5062a4b9aa16c5df04f51bd637a89749d3f09ac94e49c188d20724a1646f58dea27041889245029e18642e580b5030a040408b803b0b8a383686c8e9f01b63832386c1270e191bd6a1786910de950ce0808274a86304c420f542f965e19f45978ad113ce073430084690b8a50b6219942b894250a69a486268e1b123419385db04d60a74386865aa84f031c12e542586ba0d6c2295423819e0972172ca3305ca25d2a0fc38d283d50862e28fa2a6af4d5c0b147478daa1d1aa0fc65d0cc2507622b941b83560f3aa0cc2cf2552505e32f866127f5505618792cca8271edc0b4540d8d9a1c52172c2e515da2cbc966830f037e503456854118d861b42a06c1450d224afc258845b08e62cac0b386c70ec61ebc21c8b1e85cb28cc1728974a80f13841b053fd84120ad2172c46d03860b945769407276e1dc43b786c3255a4ff418790d4a80f0f5458594110bf617fc595815b071a1164a069407252a504aa08c46d0cfa503415c94110282051c59586150b8a189c3d98703052609a4a09c30f05e5504623681c30cfa1714a07c1670f6e189aa06c30f0689502e9c5816885cb0b9457646c988da1b22172c2e514655016115825a85cb25d423681c30cfa) (ReplayFast.packedGroup 6 0x622a6ec4910926125c21e83fb1a7a33ec1dd8afd08d22c0c2b38afea99b346468f83fb1a49531e04883b31a0206dc0d3837301de533468c8d251a2e2d5ca6380dd092212541f1845d12c1533604881b7034e0dcc0778d01299a35546a194db96ce256467f54cd812206dc0d3837301de34042488497298e10f469c8b6119ea03741dd845d12b9531e04881a7035e536ca668189298d536e248849308d611bc2b88b28a99b18f42e554c78922124c51484690ae228b2a61c10104f552ee20a83bb0922125424b843315e9256606e83bb12b152e6026850706d9256624a8493092e25641f1895aa9534c742fb54a583020452a4dc15f0229516e99f84a0a8b303741dd895aa7e30b6c191435189ce0d429d1c493092e4c060468547072d4bfe08092918b5a09ea6b4c63f0909356630c848497e32fc46b48d051ab1498e3d085f69ad3124424a84930876498c6b4525b8ae2190a924c2b705a53f9e021811693cb040408b4983930627944ed846d13bd2796230846713c9360e2d685ce9a8b0c843244d3f8ce6198c2cc4d35a752189a693d28d00d1344e12481f29a0b12542498cec9a0316ac9804ced82060fca673c35d07f1335e33e862c996718540ad82f4936b0c2c18289b49957079c10c4ca9891211a42de87bb193f4c742f94983930651644c24c9da7e2146a647c5ef0a39323608592f699070a847f3827898ff530ca604c7b809a07ca63ac50d17f131c606f809898d31c441714c619b4a0a246cf4c598c12114262bc4dd1935314606e809e989f01ec04c4c4d82a21162621c2e704f5303e03d8c0e98531404025836c981f14c41c44b698a022da25fcc2a104152fce305864497d7140428e4be3854209e25eec5e528b52f4603d85310de20e225e7c033005e365a375c22f02ae0bba132c1f304ca1be43754b8d97120a04a4f8b8c979313bc01b923897831a0c19c8b79977e17ca0c1cbd1179e2e4c2978b791792060c5e04bb98b5617320c1cbb917d60a240c18bf8977310342008bf917c616ac27780370b964b6c30c8bb917e52f0611a8bc083070cbc19681830c7e0c8a5e7cbdd179d30360ce878097bb2e4c2978bdc981314bc1428c88980313bc01b836097bb0a145e44bcd8a66154a5dfc7210f4d2ee62998350972714bc6088b9318192e760be81149733040c91a4b9396fa0cbc1968b9317322ee40be832297332e646044b9398122e4c5ccc27f181d2e4e5c98c2917722e1601f8b84972710142008c430c7e30ca59ec4bf16792e160be879896db49540f94b59803e09d25a2c32f066250ca297c32f066250cc29794a9065e0cc45f1840529422fe2297c32f066250cc5e8409796b214bc2718b93012e13fe0178c9a812f2e1427f8b590a5e138c5e68bbf168a00cc5b6809729b20ea45c44b6d89fe2efc1988333193a2db45f9805329b613241064b458a5e2e4c5a28b58972713fc5c98bbe970b13fc5df8b85299a2e742998b98973b14bc27f8bbf16a62e4a5ccd4d9189d2e1627f8bbf170a2e4ea6c8c8c970b13fc2978bbf16a614c4a6c8c8e96d3012c5b44b4b89f6171a27fcb59169614bc27192390dbe1a649708c6109fe0e741d48b4b16b214bc2718d0519ce14c460b4b478f2a1b9491c44ff96962d6429784e309fe48e45a386e10f22528c299853118ae53346734b8389c6320a27fc4ff1a0a2d1e5a58b590a5e2d162718c9a89ff31845e68675036a19940d28333065a0e6c1e880f30b3213fc5c98b9d173252ec5c283bb15b6098454d44ff836a069463080f307360e945a58b590a5e138c5df8331066649240f381ad168a016c0298c9f007a13fc1069239098e1b7437186df0e5e1ad434c8b47011e00a45c1807929a230046768d1317ba14dc081838b1a6a0e22600c07901be31c46008c74970719d45e686650b3214bc6268c5918a2037ca5c4b4798c20e945a5832f066608dc1198077013202745c180df18fe05846344b458cea2f343328c610b3206d40d280f307362d2c5ac852f09c60cbc1998b4718f648e437186b529a202645a2807729c12e0e69f816119652d165a58b590a5e138c5c18c57168a316402580dd25211d8636a876128c131865a58b590a5e138c6308cbb19371404641d4c7247131865a58b590a5e138c91c8b590a5e138ca4d4c3d80fa300629b83bb07112d2e5ac802f05020a24600949f169530065df83310666014c64f820d19562eb625e84c90b992da61dd836c8a5f2f345df852f193e32a45ac8281193514be5e6852f1802360c1d4837c8a5f2f345b48bad1802360c29784b719ad14be5e68bad1802360c5b48bbf187a14bc6418c610a6e349c1cd809699072d640178bcd065e0ccc11980771906036ca52923899af2f34680804b096a53741cd8d451a4e0eec03d948b06d930f65e68c011b062eb45ac8b69005e48e45e68d010dba1b8c397872b187a335c1cd8d451a4e0eec03d8388987b2d640178360984700bc91c4c01979a30045ac84e916d200bc60bd4b724713006299853118c253346934b59979a30e45ac8c170a6614c46004c1796b22d4c60b4c1d8776495c92d925896b32d645e68c39182e30f428092ff29d60e8c2708c1d18460eec92c86950f06146a97fcb59187a305c5e68675036a19940d28b7d006a539c6084b59a5fe4e8c5ac94eb98220ea461e4b59979a4e8c97f8c39182e))) (q (q (ReplayFast.packedGroup 6 0xf32a18c5e52861507e284850b0ced501e0e99464995310c465453ff8bb20a729f9c08300fe096a9e1c3a901e14ca60ea84aca56b18340a883e908f61152710c541072d378e29c84f109b1366623d83f69adf07f415a4d5d9aba35a66b480dd01c239ca6b4cd9901be378a6aed0fb1a97388406d8eac9a7f3c9c1428ed08f57098419b92b50f5534f608b81869a73140c0f94d2d9f1a0a247914d1f9e3e0a247ba4d199e560a247d34d17835e06b4688c5b104f5342624b80c5037133ee0e381388fff118425047fd8ffa1ffc26c4cf58382072c0e38900984f10ac6134b1b8912123458d4cf1886611ac7cb4cdf87c611947c849d793ae278c4eb842916353336135829299930c749e94cc58b02136265fc473071a507c258819f0346115c33483ce993b076c34884ae990f1984334864298f307640794c73828e3102638c1c302cd31be0e683d528d131060e1816898530b0c16089e2984f1a04a2a4c1b8076045a603c681255d300e0bf811497ef30a45edc7370dc52e5e3c586e50ecd11062208b9697b3006413c4bd582022d725cbc501260633ea220c50117aa34446808b9719ea0ff42204bd58a0214541ff8bd519e92e5e28085151a0233d41fd800529ba0e9c5cb4bd59a0a12ea5e1d2550d492dee05a811096bb00fc08b469788d22c0a25dc00517e22dec34b8bbd09c612ec5fb83a917aa00dc1b087270d3216823bdc2a104ed1686271851a89772fc45de84e3000a2dec5e18b5d17fa12ec5ed839d07422f545f6803729d112ee5de81df16ba2fc42718bc30d2e2ff42d083550ef61a6425d8516978714c42998bdb27462f0a5aecbd916b92f8624d83de97b3152c5de800516f62fc433986630926125c5e38bd5074e2fb41ce8bdb087a16445f08aff07762f625e3c4e30b4700dca6f44bb89761e442de854c8b43125424985a10b462f946738bca96e302d408a4b61858e256e09c81e5a6aa0ce2003c95b1469001600293a303ca001c1cd8b7116c2300a5b8c03518292d86613839b17e23054a03872d0d6e534406f8c0696bb34045f24b57803e04624b4c01f001e045a4aec0490f81079600293a303ca4ffa4adcb2d08c22cc20f2c03317e2138c0f2872d06c2256a0f2c493000a125c29e8397003e01dc00781e500661adc04e815f02222f1a4adc005073631bc0f2c03317e2138c0028493092e18ec37186b50e56001c29e839b072e0d8403b8c711991001e00293a327fd00165f881e512ba0014019800712d218ec37186b512b634b403d809901be352a4adcbf109c600cc31d86df0d32256c65f851a92d307944ae8005000e00cc5f884e318f2321c31d895b8a6201ec6844007874a00cc5f884e31a0a18ec371872b1a7e0d8400347798202044231dc0330ecd0e2e9e19238800b07944ae863b006a001469f8d05074a001e6668c6f012206dc0d38cc901e6037c4b44005805a00d45f886730cc6164c003800519be0dcc5b840059a0a00d40168bf10ce6198c2c98007071600140168091036e069c1b980f316ae31045ae438b999a0dcc5b04007805a00d46828c1b000e346467a8c1d1a71001e04881b7034e256c68f80f3188234f2002c4dd006a001c0018005198a1104298854f0f1a1cbc3bc83e50715256e68b81a7036e024407984dd0002124424a85311882153c6788501082a256c58c4c41983a25a406f8c7292d312542498968983734b466f8b71193a352a31dcc1b0c763102699c373076118ee0f2895d074a18ec60a8d05080a30b2610c3bb297118ee60381e5183631045f88d5d184218ec6994c21984235761d28c14984301ec5f884e10c76353c1b080df27ed18ee27093f30c75306e60d8c209a2f31e404881b7092a069c2498d1701e6037c4b44d5987761e343978c0e98372fc426e8c2724fa1e343978c0f0776306a684c49109261b8c37086b50f2202742a9815f1ab133ae01d904b022d25a64b483e312c532766828d5d092a125c1b98d091ade52ec1dd8415138928860c08491092635a231dc491092618ec242815f013a01ec610495f839e1a1419e92a3266525765ed8bd917c20eec5f080910ce606dc33181a7092e257c5e3495b8f1a1e3c34a869906de10ac28b4959993a0d820f2ca2112b22fb45ed8bfd03ca10345ea43f987f22f2a34bc50117b10fe61448bbc83cb2ff45f881e508122fa20f2c1e517ca10f45f08091036e069c249849706e62f645a080ef28b107961ac807b06aa125424983f917960fcc0f280f906e62d045ec8be1005a0eec02586970e6230a24acca21012206dc24881a70926125ca6d94c71a0a33ac994837301de256469c8cf516c20eec06e895d08ba256a4acca2129b6531c67593290806353c04881b7034e0dcc68880ef12b22dda994cd0526520fec2048d60a65335cc2018d5299d7341468c84031a6532fe2808cea8e8f1d1c1e244418a0232fa21fc441087e4ca2a6dca211b0234146aa8d25012206dc0d394e119aa350c1ff8d6506e603bca6d54e181220d7c1d754dd8a0233fa510ca21298d533601a809d27e71adc9f954c781220eba510cd010122124424a84970766531ca668a211aca35546a194dd19fe10541dd8af4a9bb350c6b28433084a33fc24a849707762712510cd0129ba354c69c849b1a72024451083bb19e9288624881a7035e124c24b8afd08ca118c5108b090c7a) (ReplayFast.packedGroup 6 0x67c1a5540f88de503ab01c67b038657cab00c1450602059aa2dc1c9086611a4a2d55ffa67a1282afec1a905ed57ee1c68450995307246544df19be204e2af5c1232bd557e60f381eb056157de98e85f4abe70c34af955f5837a12843b8876f0d864ab4ab6d56d027157ce23685bf1a7b34f425055f18a1214b2af7c46f281351c4182814528114a3e017928f29c14c8e0e4933f08d64c6c0ca9322998b161466255ed8b863d12af5c5d92bc9578e09895e317b957a633a86730b3549ae163895a99f749ac67d55e788464afa4adc1c712b557962e1953aabc716dc15b55e1a94a551aaefc1f900b15776a0c8bdc92b70c1c4ad55db86ba1062a0cc1eb06ba16dc26c476b859e50640fb876aabb3170c64f55d78586498aa82c47308a14cfe21981c9267e4c6a2fcc1e903ce541209fc5c3027d17d62fc86510be9575606881b8aba716fc340849d1a7b1dc43b787a10f2e17cc32a92e48e17107c69e8418853b1c2c14e55d188b206a421054818bfe051ca07539f824a4e7a9f2d3e5290154561669514ab9f0c24a8945638a4e158aadcd5b9027557360e48ca90b7a19544e042e1886e1a04252429b8e0a1c3c14d824905c1572e99f849eaa3711ac0e282cb0d021f0c06d93ce8f870b2c21b86810f86546a2b1c5630b29572609882b6826f0c349db846d0ee21dbc36192ad026e06546384cd7a7ca335aa2ec6810b7e5172ae3c127082d517623693b7061a5172ae2c05b0435570e3008624ab830724252876f255a546c9e8819501b6058a992d325094556fe0fb8218ab7b0e8c1e64d2d9a5a3b32addc5bf2b7319ec36086c50f2e1e9431286550be556de39b8c7aab6b170c7d14df18d8a1e949314dcb9b960a246f855b3a79e27e2ad8c67d08d21282ad7c473095556b60cf8454ab570b341608ac4ab5309a497e55a788da0c2ca8955a5887250c269ec12b07ed053600f814d1a791f0e0ca87c2ab47048c9ff55a188ae11440aa92f6a6b71a149ad8722ab3f048c9ab559da6aa33ea68ccd191da9347e68f8ec8a6af06f49ab8138ab3711d422b5589ab124b8297ad2f525c1349e0178d26a823504409c41e5838e0c1c0f2813aab3304240dc413da4d604f2acbc6210c3a468aacac3072a251ba61248c7b0dd203daac9c15b02a60fdaac8c02f29c2012c947558fa8de4b64966558d886e1a04ac5c13d24d617caac4c7832b0f495463d558582620ad2ac1c6c30275560696485ca96db2db436e557fa13a154aabec5330a9e42763c687950dde1b9484e923898f7141c63d557b8342107aabcc1a124c155de0849538aaeb070418587a2aae700cc63094d0aae300cc04d8c61989248e20c7cc611b7105ae0b5818f02d9064622d8648827f17e43d286c5027704fc0c8813aaadf10e464e556d832a059aab5c269052555a62df8f58aacf19f43645565885a2c7a525c2bd1495558e341939eaac3558416582bf120955864a382bd1221557e4cd955d85962a1aaadd55b05960afc4d8555b958a0af44f35559937e0b2c576555793360b34533539f838e4e7aaaac99b150e10bc53b5553933610cc540555188f2190aaa7c15b05ed55360fb82d2853f1a0c0e3829eaa972b6c1ea8ae8aa93071c5dfc339177e17daaa3c5c3086a3e72aa2c12502462aeaaa0d5412a8710d421889e0aa832cbc21989e6aa7f16fc64f84a485cb0b9459a553d8b7e19ec0e2953ba92a17caa9cc2e904f554de38186caaa6b072421b81230d02546aa99c6a500c5545e33486612a2d54c62e18296aa5f19ec2df85f2aa5b4b641db552b80a6014415b55299cba036c6e255278d02072421b84a4aa4b0e741e6552386c613f2a90d04905063faaa8fc12904f5547637481f28e6f1bb439b9292a90b00c41a853bd839e4ef214fc29f290a0ce21b7c69506dd54560e39514aa374cfc2525519832a058aa8bc47d0c85545621b93bcaa274ccc9518722a77b1a149de8722a5eb4bd4031551183ae4aa2a87c04b2a1154363019344a71f06f49c754a9a9521292a85c6b5189d027e04f84a4a4c717642fb409f8ee21764931409b813e000c04d55098062018c95dd2bb0f35541e98e84a4aa0b030c12b550385920b1c4f3550195de16fc57654ff8b7e0b248b354fd84a2162aa7dc1d10309497e281851b0f061e2492a872b24be0d82a7cc03512b12fe6281851a97b30a845ec8bf8a9ef130425e82a117f2006413e54c9885e5322a02c5b5280951f62c1947ca7a307249e8526d89aa49b2a34c5dd28d11eae0e587aa971b14bc5c654f589d249f2a79c03318ad53c601a8360995319ec6544c51805a3142a77c4dd0a351b5e02b86d6a8c7070ca3149c18cfa27029b0c1cb26c150862379420a4cf10ac93346c986061b226f1c5091bc5345e0848d168fff070c3ff49d793a6275a639c46118e553b60199238a9d7137497054e989ba49f20cec32b03394d4e23293528f7712243dd47b18d021ec2a73c68f255135be0968d6ea9c300bc3b34bcf806e2f3a1f6c5dd07d951c61829470a8db182ca3653b983824ee29efc1d527bd4ede0e193b6a6e311e49b847a983ae1ea207bc1e301ed1c8e3428722a9bf067c0d580f2a9bb5374a6f889d05fa20daa6fc2ff0616205aa6ec887116a0c1440d54db89c21e6aa63c0790a660892a5dc181023151a626b84d528cb494420f53ed83a24fb2a2cc3910192)) (q (ReplayFast.packedGroup 6 0x4c9eb5084232a024c9c48c56a387560e8c25881a307995a863418952ad3f0984547569d819a494402c4eed8b863bb477e569b94062a3cb148aa8accf247cb338952ad335a4c487569792e624344a196291239581e334866125415406a80891f060e58d2a80c9772b4e247a04fc0b5013d42060ea9260813f14ac04f92bf013e198484083ab095542068409687298326fc21a84a4a1035a1c4df96072d0e129492182110572024433782d32982098450b85292d2a08fc17c9081062e2b240a293572cae047493892a524914206a8090810b9242ac1249082a9835a1c25282b901222a5ca608a02ac0f5a1cb0389beaccf0704b335607ad0e129415c80912a4b254c48f94c18d0638b64ad81952c91371e63f94c113c210ac485409f9b8e027a6ecc437137d374657089629b8f08545764905920a25ba570ca9d04c22b82590c68103921efc2eb80e12c0e17da576c3a906f52ba634081c90bae0494a4a409f8a562c8404f89e10862279a482cae904c22a82252c97515da0984553409f9642084410a82b90a121454b43852b2d2e0b3c4f089e7013e1294a92890f01c237446ec8249134912967168dc7121d027e340809f039a12943b887a124c626c204fc681120224140e1809ead2f14ac5909687137d4a369468064acdf254c19c891e937f26fc48782611349599e1838bbe964314ac5905653847e0d2c041819f23c52c865908215014e02cc1bd866f073a107c91d81b1079a59e2590c21513ae14ac33086750ce619a4a0f82b92d0e2c8416796532a4a08fc18e81151f0a5a4c0708db0aa4b19842a182350b160d2c0d195249b8f03846e35653822a59ba590c5290a565a1c33782d324865a5411f8b21064602cc053837b074e321c2e686bb09ae493c9244b218a525a1c29592432d2a08fc17c851505720c5cb3396412cea33d45df96530bae544c590846d144d5a5616986610cea19cc334941f0cde07a42a180832cba136413791e303524922b36c0b3005135a695481a10569352e6b48d4a9b8f384cb368dc6a1030c8cafe82d29c5b38b40709080ad2725d4b48c91f12ee58a44a2568f965e2cd42368a32ad1b25c44bc846d12415746334866f2ba15a2e43982c30fe15a261359408916722cc1608882ad0f01ccb2756858ae227a2b41c1b92b3254e2132c04d04c957feaff813aad03580c58653e588da4f92accc6750ce60414acc4d45945e2cc4b148ac0890319a433084811a89023e117808ea6c707649b1567f8566083c15b567d81125972b3dc66f0566083410c5679899a134c2c55565a29a0a148245129a01e44a414491b893ab559458c89e108562752ab2cb2f2aca279a58cc437085e2c62b30d6452cc159de06283ccac8f591c5648301142d599eb338aecaceb1a043418ae8ace72cbc4f38a332c1e2cd2aacc2891e592efe3418bbea3c719a411a82f32cb9420682991e309de4202a81d5032ab159c6274804b0f81594e4f08b192ca628baad5c9b1058626fa5ffd5ab17fd55263419548aa1f139ca87566f9ec63e6c768966d89d2168ab35c057041959a67e382491f6d4206716905312ba4202b33cb2f1466569c59a5665839e070c0e48980a153420412490a8acc747941449132a4930844924566195de597e1868a16acbb150c119565ba47a086ab26c4bd2c99596600d8017001a07f49278058acaf06f49ab8163024a4ab4570871b0d060ce2a32cd6f24d948eeaed94648ff348ec45982cb0ff1284e17d83070612284ab2ac241048a0c541194a15937a06f450a5653824a256ab28c1e904815906b208ae8ac9f02bc078416d860e0ce49ed816cac9b12fc2c55635aa261c8c22d871d190e1e84b1a564b89ce5422a7fc30929fd59260e0830706724f6c0b15647860e0bec5075645860e0c2451a420d8cea19a433986610419020633a867300ff020403f81b8841b1444106564388d6544ab20caef2c06285ab1fc1ef049958f60d582f6ac77170c7ac5639858a58b2b1bc46f0cfa10ccafa56358b7617d2b05c1a12c151e8e16687a28d471a8c35f47a3886a1e8ab19c5672a2d58a60de867b2c515436244950d0ffd58562ff8467028e585269ec5bf0d0234f2b18c1a10565579621b960eab1b048c2ec81c90b7e54d4070958caa8b1dbc0ca92ad02c954de09285d7086a0b2caf25495a92a17da386c1450b863334a9b81628d835514b1886c1038a25344bb89630c0219ec38646c18272584c360867b0e0233345695631928a2b1c55d81c50cf65322b16c67b2c5958be21a95e4ac5b06f4b15c4352c5316f4b094df1824637c2b13c1bd02714d2e2ff934aabd710d4af556258cc24daab11c3730759588633486610c8a0eac3235327a67e0654993561f8932550a9c6c123271921ce3fc82c510e550ee0f481e703d650eab0ec10129310ce60e083070671586e0e683d50949573e23495ceab2b0b24aca561987561652351c1470d450a6e0918ccd04d60a6c37f56178992133c2c5556d88e611523d1c1c7061611bc3d1871d0e3e1b0c366956cac2b059c3dbc7b725c93bb61248eecac27048c2ec953aa6471a141639322a51f4a3c2fa56118b923f92096c2b3056204b4104545b8cfa516ab07c67d08da57d2b06c1252821582e0d880f2abfb19a4337826f2bfa0ada5bcc2cd28a216fc5bc5323860e4c8ab04c30101a9581e98e82e0ac0b) (q (ReplayFast.packedGroup 6 0x5776572952588e604542e59420aa032bbc1308aa8a9530d3415c9692a55f5a1c09a829b012226fc4aa84352a4a26fa5bcccf516f1483e8c685e92321327e8c592110bd6483a14dc4a5165e0d34a8092cc826b027c09a80910cc20a6ca038c9f068e0be4187831d29512cb616584370d024abcaf996812bea2cb422d95fa9adf1a0448f95f312ed327e330829b280e04d424c866f05720b3c6b781cd2bba261c40289b10bb2029c0598c9f084657ae91d89d6993f1a04af989e9063a58842dd8c9f263557760e68661280e04d434086692c6a03841ea93692bd6282a9b4c437039a1a0409d86c30ee21ffc250845b26d20c74aee5369839a1a0421b95f309125a045638b2d02464da4b048ad2ac6b54d4a8d8a0aab7b54d4a8d89fe9adf0a6c09a9687121e0b3c15c8661280e1a0421b81c92d22251418e96210b76584a14dc1352d0e26fc6b780b505352cae1818ac885370b2c0e484370d0202447168a1716560a6a6b7c0b51add15b62b684d89adf5a1c4df81c9026a10dc340809112aa35baa8cc21f0432014c1064b2b965603849e74b2b839210dc34086690cc2570459587c29c5b09847168a0295675a7c5594d6f92a62de6b37891f0e3e256c18386cd2a312cae22d82f9128315c4324429b8d02285caf98aee826b020409a939513cd04d605a809f053625040e4849901020244330866f01b20ae41a392a92ab60c3c18e81a11ade2de4b3d40d9866a072424c84892d0e19a4330866f2b7a0c741a3834b059e067cb209635289a038406c9371154e28cc5628b2b0656048c0a38134ac6b58d451956418cc20c741a581a1093219bc3d85635863a55ac22d95dd8ae24b3aadec4992b4b2cd4519830d05ca59cc0d087b0aad70724aa2c49f2a8a572a4a0c081272a5a1c4ba429b81025a1c9ca84a4813f4e54040c52b0cc2027c04092a9034206ec1a3831d061e0be41a69407012219bc4a089e1165e0b2c5508acf145e2cc40a285bf0c02058c14d86cb15821c0cab582b29283198404f8081068e0c7418782f9280e02444a094a98f6e0b2c9c647b7930e26dc4f4814508da18043db9462a71b0454924c5c31be3172c7a249418cc2027c04092a9034206ec1a3831d061e0be41a694070cde2504aad82b316f309a45688b3514662b86b47940892c7108c93889d6928359cc3d8c423083e275a2c0c42324e2371a040d6870a5612940408191859626fa0bdc6810bae10aca544081ad0e027c29584a50322020428a80b5137e0714252817b15c210e408a8481886a3cf20bdc42f2c81020629589bf0a52142428a8905086e2c8457080810a72162c3d88681090202d40bd4481838a57ac559417b886e15c4ade40818a5614544df8905086e2c8457085290a1219bc2408d6f026249cc2c0858b2c2e150c11f808102f60772040c6750ce602040689682890302d43408437038a12046f88ab289030984ade8a03060e49220c8d68712aa064424096870a5626fc4a095a512c5250625296a112a6071ca9b4191813e19bc2408d6f2bf25a1c2959243120a0644b4c8de28f6316049394191ad0e14ac4df84a50902027c4a984370a565a8429485090a2a06442eb896324e616042c58543047e0be439196350e3a25dc3d085bf0be916062c095dc8323072421b86690cc217dcaa48b790f4a0be44bb877303211206b43852b137e129404f85090cc21ec4482966b2d0e14ac4df89532d0e14ac04f84a50f62241428a86610cde1204211842f2cda258a240c9450bb25a845bc89770902599a3d8c52b2d4214544a98945271a1ec411c81ef042e0ddc4a0538d839210dc3348661128a176484b938d16f20be43b88977032306442505699abf2029c059926cad2b04341fb4955ad2a25541658908ad2b0b1c1648910a8830b24a2055bd84c2072c5478aa92b7a280ab36d57b24c159ae29c96a30b1556f618590978bb20b0c5df4ae989de168a4a0c941086e19bc5748963212e107cb35917920e654e612495b6a97b54e4a5e8941859a0b144a05539a882255204fc52b013d4c9e18e92cea4932efcb1a85d915193bb6184830712451c360cf84b0813f02d404f46c19bc64944b4e83ed0051027e28486612492027c11d85390696162c0d195bc813f4924167809f0a52108c10882150572142404896870ae654e4b368eed08724b3417c830f063a1b044c389b1136e06fc38646c18b861b02776c423264e08d418e9603022a172c776969aac0727844c3960313d14c9e2849326acdb5a1c28482150422027c2949249059e54e421182b92cda4b3418e9698acdb108c21d966d063a5a4cb4b89012c06244ab36c6610cde08fc1a58083033e06848f19295084154e69939501866a0be418e833f05c94c9e330823f069607a4041854329a6067c0d081a30b16478c02c83cd06b64c2c139966ca4935a1c2529243013e14a421182110572142428a86610cde26fc1699695264e14e42c5950124922b8459096a312094926169813117ba50649245501a486145433787df1bc6578ca805327ad0e26fc25284230572145411f82f9264e0714a9c843915c2590609281390d8a1e942e185f4aa730be41699687137e1294294842304220ae428485150cd219bc4828b2115c2578c0988bdd24924a9408694192a720c5c1fb854108ae590422d9512a64f108c9938905087254064b185d72ccd) (ReplayFast.packedGroup 6 0x902040c0d903320364b128080827b049409e945481035a1c33080d9280e26fc0bd84a5120a5404a8180812b9a0c245954081ad0e198406c9407137e05ec48284a501025404a81958d128a490c334814f062a513c17981e904da09bc14d818b022e00ec1228de305c3596c10f429bad0e198406c9407137e05ec48284a501025404a8183150b7e10dc34081c508b612843b8876f0f421e5ca97865527aa188a0bdc0d902f6066619086690cc2120c4a0417b81b25a1c3309407094a25540bd936b120905ee330940712ee26fc21b95cf12a50366b4386690cc219bc06c817b059e0d1c954834d05f20c3c18e81bb033e06841598269254a066414d89e713c21a043db80df130e26dc36489e885370a6c5198a35141e28bc2df8601086e50ac22d845f08aa28aa14dc29b05c22b3c59894092c2a116c22a8b2485c30b2c34084372b82037c1ea8b2c85372b445708b34833316040cc89e71202241c48989e10b7e1804236942a83330a6c0cc89770d8225ba14dc921124624741658d3d08b6117c22a891a8333253c4bc968d281105ee0409687094a26fc0cc829b05960b8450b8115086a1afc2b8951728da11f456486c508ca05ec57246c5838a580472686cb01b6560a35fc2cb120a59d49e780e12a350b86b4389bf094a0664165868304c2280c21a81e501b638b214dd687137e06640e284a52a02598414d8a170d825854aee8904853709843d18a02849b11bc0b34199ad0e26fc25285732d422554b378953123e24f438e8719060e1c0c3d086f7086a170ca98895b03ca2de42fa819900b61454271821b2ae658fa0bdccbf2b510366b43857301b20be40bd830f063a093417086bf13620ca42ec82bf130e26dc4f4826b0c0219ec14d46bf838a1afc5058ac70d8258545609525157d1b0616595e48d7f15cc19482c50bb21afc51a8a0f0cf609ac30095a30e0e1c24388877f032e0b8a35fc2c505ca58b456942e582460b1413581452c12568c32b8c690e0d0b864f38ac5038a0cd451982e515a22cd40ed826b15c10936126890e853751c438987110e121ee40cd93fe849b093421a95612d2509364f389471242253c4bc81bd04d657ba0bdc0d905f25a1c25289bf128a0934170831702f6108c21b890508fa0a6a0bdc1c502460b140bd81390d7e1c14ad1826b15910b861699687137e12944a282c527190936b43824d137d0a6e33084aa81b30204b4380d9259a12944df894505a60a6c96689bf058a045471f80df1e710a6eb4392cd049b58842528945058a176409196a12c5d05ee2ec82c5177e145409182c52ac60a7c02d81ef053504de98784d881b30204330824502f6546415c86c1069606ec0d080d9026e278433787b10ae2351209bc137010209140bd951905721b04330834b0376068406c86690d0209342b882e1130e27a4b0f95f285c30f540709369146a5634505424d8cc20d2c0dd8081047a0884122854b049a261ca2e9684849b1a04a8c82b90ae610dc170876d0dee56f405c824d03de57149e84137810209140bd951905721b04330834b0376068406c819f2d0e04dc4f086c51286048cb4b81390d7e1c14ad1826904d64bf44a54137810209140bd951905721b04330834b0376068406c85712d0e546415c86c51add0366b43866f13ce25d459780d90f62037c06d8571165e28cc09b8b348d8b19bc6e346c182f60b4ca8c417b81020914b4386610a2a1b141a3821504222acc2b88661048a14e411e81e90a2a1424362834b034606840dd83470572162c1dc866924c61b0455d817b01c2275cb018b2126d2289a55dc9e116323512360c66f083e0dc41e69459022a01141ad86c082f7275c0bd96032a6a2aea931c6610a2a1b141a581a103760d1c15c866f1b8e35bcb4b4ab38cc25a1c04082450a2a1b141a382b9066a15c45594dc78846107c6e34ab38cde5692362c4a5120a26fcb328681086e2514162812324c61e943d387730d8a1c84170945701c259ba4a2cab31289286e77482491df1191e180830314350a6e169821c826b0c34b0a40e3ac0a0bd204fc42f28a9020604f80b5251e04d404896870cc20a6c957935701c6020418e8347259a0d2c15c82cf13c2067c3234081a55e5a1c09a829b01024e3c966946f25b20e9c08a85c31f4e3dac5e38ed8a71f4abc09a95fb13c14d5e9579687026a4d5c4b7834d257e0b3c21194a9121d4d5e9579687026a4e3a957c6612d0e04d414d80910cd224144df95f526ae4abaafad687137e04d4482829b01224abc21a95012cc207147168a172c2a5772ad4d6172c9a1732947c0b5026a0244b438661053657d4947831d068e4b341a582b9059e27840dd819f271e191e21a8a2f1582048c32381390ca61afcb048705159e56a4ad1538f863a4b344b74647824619a43309613027216ec35f86470e0a116cad18287271d4a3eb4381350cc20a6cafa80910cd224144df928f26af11f4a3685710c920be49ab82cb1c5a285c56481452cae10e42554e2d85961a0c716528fad0e04d44828661053657d4048866912aa11f4a3685710c92545c17c85bb251e4d5e21184aaa51f26fcb1096a116f224644a4814502c64d5c36581210d861c0c3d0813b251e0a5ab10c1c7037a2462afdd687026a0a6c21a81352d0e0a6c1658a2f166258a456082cf271957d6b438135053604542e185cb1f19))))) (q (q (q (ReplayFast.packedGroup 6 0x1a54247848d081a572c67e4487966e56f41b5c0e1190907b65b58c6d09b610146ab84c103da4c1c5f741ed891e122c2248d290f361c943978bb5070e361403d83ab175d01de09b80770a9613f40f6804700ee123c246840d080a121c392869506d62f5c679448798024b0461a8bbb185600d45cc8b7e83db121c0f6803b0a5201d20f6d525177501de59b840518021c94396872f0dca1a5461d84f11ab6338c5fa84c50986123c245803b020600a403b83871a5602140468bb103da318a671c48f091a011c1b58d0698772cdc60087250d2a123c2468bef1876011c1b58d02987710146ab8c010e4a1cbc61d8c6d881a35d261dc4c509861304247848b0076040c9838029089201dc1c38d28966f2cdc61d448781a6121c023848f091a1224ade83d90e921a54636448781a6123c2468489090e56f41ec87490e961a5439392c1000231b61b58c18890f034c26d848f0912121cad48360987f35e45d883a11a55121e01b8487166f13c461f4487806a00ac26284c3090e2cdc5d78bef01d603a43739396988b037c6364bd7a91e2f5a09bc13717f52ed6247848b0a620e125bac48f091a52ca2c8c07b070d04de6228ce3026e34c42c8874915b7123c24483d68b23123c245872f070a0e1c298807b1b160ea45da4137988a338c1cc8136872b040c0144137ab8235fc6228ce300860d64247848d09124b7c1ca8393071a164445f8af524a22b6c6b883fb1abe0fa41ac8363026d2b6e6228ce3091e123424483711b120dcc1eb8b751a1e1d2434a94908b2335fc6228ce3008656b41b895ad084651bc32c848f0326066c329859127de2b6c4e58b0b2b9f0b34a9d45918f32044c07f8455023619743348591144611bc58655ad89564ca4256865d0f3256b296fcd7f188a338c02195cf25be35c4994879907f6357a96fd5cf091e122c24692df15e710e457952dfab82311467183712b9e122c246843925be2c4aae7d5c11afe3114671848f091612342448b1115fa0e44ae783710b2a2c92ae7c0431ae20fec6af9469260d573634684aaa5bf1a3496f55cb80960daaae0cc450736338aadec48f09123004ad4d51707b131165748c44ab4b1d343705525891e1224a9243e78b4a0f9aad1c6a90e9a0f629ffc48327fd078e345834681ef078c07b535b839e4d6a9ccc55b2731566e33083d0ab1b3b1c1448f1c9d0339841448e80ab0b16c413b55838b8a170c47f55618b6616bc33b553f8afe54f634795318ad6165aa92cc012a37545c1eb45d18cf618049d885d10c4d54661ef95178e9a1ca2a83c5a90b4e19daa14c5ff08c6188a2b6c67d08d2171430094290939092e05e824a8abf157c2b654fd8bae10bc2fb54c5883e52fe0d883d0a4df313c9378c0ea53f0b3494f406987de1162033c0690002019a0f2c2c703c92916522893304c2299aa54c53d072d513e2e1944ea8bb037473c545781b20ed2a2ac5b50052031c029825ca89f1714545425f83ce097a19dc1cb067531266248c4aa887171423191bca81b11fc9944d459a8a3c3a5bccb791e21502623185bd1f454ffe19093d18ae2192a69ac3090cfe34d4a28538f8cd219742c9538d8a46149c9555369816a062a9abc6690cba165a968c2d905614ae602584dd25e94abe33e8aeea53b2c945988467145d4a3e27394f08daf041436b526788ba499a595c54316552b3e2778ace973305fc5cc4a378a9628da931c1c52c41437e304959aa1170b14ad1507f8bca578a1e3c577078d3c3627494ec9d1b1794ac243ed82560fb218cc319288510fe245843e8e8f123c3a34e2d8d0212826e3c9b10bda17bc88c4d6f873259da6a2cf0508163c5a646c3a7048931c646b83e311c51426284858a8f7b1ef499883fd1f2931a601d95e8958b014c5624c29809a52fa5dfced9080a3b3a4dbc9b71e2d2de678b840d1e091b6e3a5878f0aa1143e287820681ef14dc36d80f6965f10a453a4b2d97ba10ea595c50f29f92c860e495ca963301f4a624ae588120ffc7c84ae18cea19cc646469f809a1a7a56acf331e8a101479d4ad3874e190a568c4e324552b3e27384e120b92b1e27184e909de47b2562c50f04112b0e96884ed09de4392560cdab1b5e10146dc473b8e760e2255fc3e31f0526b616189ac957714c48454ab387fa102c7144aaf8096012483f4aad8b6e5a5251bc4e72579252e8878fdb051e432248ec94b123928561628aae935f0b14b09491dacca2852459cc29123a0b344d7487390e622ca51acf91080a3d92513c14708c231c2508ce7322163f6c84684e32ae5283e86f8ae91fb521ceb4582cd10e5282e0a38145155926de95c8f0c9363432488585eb221d26161c683cc92b70d641bd494bacca071c0e08984928f02bc1d849438452053c18a82f4928308a418b823e9247040c2dc491d98522b0a132c50704c922ce45988089237246c17f830b1421246e51b82fd15a9241e27b8d8292030c0494e940d04051ee670480db1d311ede340953e8f6316fc340842b2a0e309a3bfc52b04391c4e19182448e235404b22965e8e1319d43398543046659f404381b885c74ffc0ca82e28e0f090417382448d9714ac10c46c98b7a10c4234942a8d8b11f41db4081a712020235fce8d01b637fa32ac56b2ca116060f4823c85370c344ab41f5859610bc2eb81252a7906669528bdc82f701340fa40d9a996) (ReplayFast.packedGroup 6 0x171a09bc3cd12c204dc21180770b76196424581930336194c244835b0872164446e8b2713b60f445568cc509f613cc1be805b0ea2562a4b0c13700ee196424581930336194c24485ab0b2310e44ed8b2717ba0e4e55e82c52c5d04de03b898507a204dc2d589c6826f19bc385410786b613dc5d740778b22041c03b95af026e01dc2c8865f072655ec2564393820e11cc03b436b8cc2197ca62413780ee041c247848d026e32fc57c413780ee041c2c88137091e12341b585bd072612ac930847503462ad457d4393826e16f403b8107091e12343448b3686d701dc08385910cc256ba03bcb3f026e164408380770726123424483cb079a19bc0d8841f16fe2e4203bc59106d604dc03b896106ea2bf203bc591020e2cfc1c683cb079a19bc0d880c9019a107c59f8359020e01dc246848911a233141f783650051258609b8591020e2cfc1c6848d0912114c1d38b0916860ffc4b08b5e96872cfc2c8848d09122d8c4b0cd6f01ba271c4b04b0997420ffc5d24b01871a0f2a57ecd6707fe355a2aec15500510e4e1c9840b08120ffc669844919950e4e6678405081a35442248d62870f0e4c23c855d0759041e2c8848f091612342448107070e2c4457e89c7883610640d8866f07a10e1e245848d138e0e1c5808b16870f16441c349c78b221c32083c5910916123408389c716121c3458b4b09891a122c4e38b01968604da4e3c591020e0e1e1b58387026d1c36344847d09550e1e95f848f09160e1c0d081a3083e19bc1e88ad91602271c21a8b54870f498432f86610d12107ca5f8386820f164403b84890916123c57e848d162223741ae94590e1a041c92883f706ca0dec9178a7c8e1b4c3c20f866f0bba0f2c1c784d88b2304dc24584890e1a16445844b8787960f343378b57836210822c8c59116ae2e1c1e583cd0cd206ac22c4b8796ae16441e5859116ae2dbc23c8b570e1a01dc09b848d09122e1c5c8c5c516392e1e1ae83e9198a23b42de88f096ff11e45b7c3cb079a19a4a00445388a2114c334941a96cb056c9cd4b578e1a2cfe09b8489091e170c5834b3988f2114259bccbf15f51c3621c81370916123438685c316291c3621c8591026e1c3465f848f091a2ce2386c6890e190e1e247848b070d1c3623a870d21bd1846306861109b1164659b838d091a2cfc247859109122bd4a378ad708460dac57c89c516ab0b345ab4b3f96aa2cdc1c6848f091210e45834b378b222cdc59f4b578cb2064c0cd865329292d562e1813696a303141e84b3f891a122c2448b1128de2b7c211836b162a122c24686590336194c4e882cd19f617da2c8c137091612342448591167e2c4423e8b17168716f458a4b3f891e12342448473071a2bd259ccaf90b7a2bea2c8c591166f04dc245848908722c262e18b268ea30ae43a4c2c524e62af22c8c137091e12242398479071a171458444db802600940894487801e2d5a1eec50b0bba13621c3cb010b7a2c0a1b5c13709be121c09b84df06d60e1c66e840d1a0e2dd434a85910e4a34ac1b0803509b50e1e1b583dd070e0e8c5b2438787460e1a2c8c48f091616421eec36b0e921d441c3c137070e0f7409b474986d604dc1cf8b371722123c2448c4507b21d2434a8b42966f137c2068ba9006a0d8459f87248ea32e4466181ed0e7a1cc45a1436b966e0dac1d4839b16722e9468e81ed0e7a1cc43a84b3996a21d2434a872f16aa07b459c4b5586e612345bf8b5496a30dcc5c3873d0e622ce45b78b7516a12ce61b9848d167252445ca4b8786e62e1c5b781ed16a92e1e247848916720f640708b8696ff52446744b6f891e12245bf436b966e35b4247848906e62dbc6838b750e661d341b583d8966f04dc59b84091af20e9c1cc8bb11a5607b439e873116ea341a59bc3a9074a0e6c09b84091752348c0f6873d0e622cda5d7c53d09b12e6e3a6873296ff03741ec44db870630fa1c3c4df091e12241c3951b06c10e1e247848b0912000c1c384db0e790f7626f8b7f173600d41ee951706c10f761ee8c7696ff08ec60f829119610f76247848901be0f725b5c68909551bc629886f117692b6e3a5873c8ea32dd467c4487891e12241eb874b0e9e1e3c3c4854f0aa212e42df851680ef0d8c24380770ea22b6c1cf8cc295b7304c2788adb19b11d462438077091e122466e875116d61d241eb4b6b8e5e2ed41d08cc28ea301dc09b8b9117a6304c2608c450066123c24483d90ea21adca68829118aa0a246578c8b0202310a36dc5c517a1121e03b8137090e33642788cdd19a6186c24784890db60f5a243c077090d2d966098adb19852d0e5ba8cbc95b7123c245848907ae1d243a7872f0f120e1425c85a0890f304c65e850116ea1a543c185a080ef04dc03b8487081a2b6c3a48b3f8d2a2cde5ba8cfc89b71d2c1eb448780ee136ca928487006a0d84392869516ea30622c8c7330d2a1cfc392838700060d82243c0772a4a2dfc2c88b75090d164624784890e661d341eb4487891e12241eb84db091e122c3a4874b0e5e1c9c1b08003070e0e8467441ed891e122c2c84077826e130403b81ed09e22d0c3928b370e5e121c5b78bb5080a2d545af8449260e2cfa243c7270e961c94397848f0912121c5da83d901ba2d945bf83a1183d2d9626d85a29687136c3cd8b6f168600dc9604b37966e10345b24b378e4a)) (q (ReplayFast.packedGroup 6 0x2e5430c85530f2a1b947864ba18492531a5cac32f066614cc2988c5b2996346a506ca130c8e28325c7cbe7171e30ba5c8c0b503112e3e197833128660a1464a475d812e08dc62d875d18f92e360c0949296ff2f3430c832296df0c741a54b6d84d644725b3c49527911c5623693b1028a1c5407986cd012231025b1c30526552d7e346953096af04545bc42df828a0b7a4e8c1d313a12d5609885e524e60adc0fb82d8969b1b9c08b4b4397fe279a59fc04b0a0e018c5e1943c872b00ec1ca46d58652048c36a4b3788123c5a3abc4a108221d5c3b74b278bbe2c6e16c82b4962b1a3c1a34b13863a078a588c56b04812c263479510960b12f499b4b0386060b8a57fcaad17b92bee1f1946095f319bc56282b495ef2e345be4af58cce1082579c3af29520eda571d58d1ed52b6627784e322e128e6213843513b1289626384bf0a591cee1dd873a943f132c261852c899b1334262852c84bf07a412f47058d06049467d94fc8a5f052c0c2422398d6025c56c8a39169a01242978c890e0a336c5128c530a66287c60884e9005e48e436e86ef24aa088c13581f095b314bc6448c6b144a287c382832f0cea199419883330b262a541358a8e947331ac5128a1f065e0ccc56c8215147228ea56ccc110a5e32241408ca4947328942978c8918d6287c198833304d628e256bc0db01312af62988ab6944b0ccc19794cb19821c1466d8a25171e14c46088ab789d252dc7864ab5aa161b8a512cc11046a302465647058e0a3024608470598d632b411b809704762e3c60894e500661c140268cba8e0b314c04b8705143f025c1248c528d3f071c0e5890c8abf157c32241e183c21a7a339c673186d1ac606d92b88ce733fc3398bf10d622ba466a839d1a4a0ea46bd8d43183a315a339ccff15d233543588d43073a34943398495092e0eec57b86b115d233541ce8d251a860eec3398491092e2c141b884251ac919ce5748cd50d620ea433986630b2d28763c8927a8d632eac3588b67143a33541ba8004943b1ac45b38bab143a36046808d5507fa00141bb8d64943b10145f68d051aa9276e9fb879a8d632eac0198c8101b62874692807b0132276c3584a1da746317cab984ef09d233541cd8d7a8ebb09243ae49db809633fa39dc73b1801271633e8cd68ecb3cbc2028f248ebb01e4382c705096e12d43aad51d04491c1691c86a30dba12e437782248dff138ca7093c117d51a8e5b6923885c70afc13586010b7e0b8c37f8ccc8cb3075425942e38e0a1c3c171465788da070ca15465188c61eba27bc465280511d61f185c508c6103c3d787630ea9080e232820327161eba20bc1a125510e4e328864f07c6105c222819b8eca1d720cbc6a30271064e6c98d9d0512364209bc57b0b3101de2478077026e122c0cb84f7091a2bca03bc197084613dc09b80770b76196424781930336194c246847328de10e456b8af92b9e27120cbc4f700ee28740cb847308ea13ec256819f2956276a0cbc07709ee04dc32b848f0916065c0c98653144a4afc56c85bb08fa0e4a50ec4f7257e04dc03b85bb0cae123c24581970326194c50e8ad9144a2ad41c9cb0308fe0e4c50f4ab588fa13da512c48f026e122c27b84ab0d1a2bfa50ec077143a13cc1bc4a1d89ee2af423a92bf026e01dc32b848f032e064c329848d144a2ad456b8ab714392af623b9328956f2bec2dd8392956b01dc2d385ab0b5213dc20e81a92ad9289627b8b1508eb1a2423a84aa93b7115432e84aa92c311d408d44f7891a1224247813715ea13dc03b86590326066c3298b070b9a16ec2d689c912c2276a2aec4790b9505660ac855c93b710d4a9d49d186364f1a4b0c2b9058a49cc55b44f7826e01dc27b84f3091e12242ca8b048e93504c313433d8d0e171a09bca25026e1d24348833d12c2276c21c89d093b704dc3a48691067a25841b589d08f4f075c1a24749826e258419e848b0912123458882b90cc2197c22989db155a1d2219ec961157a04dc33080770b76196424581930336194c246848916122c441b583d10846276c06285f32b16259c55a87a701c2171c390833d0d162b8a584c48d026e1a342458b0916252c562e3807692c32584245848d162925864b08b09826e10e41b54adf83b212b255ec137157a1a345128adf091a122c5894afd8e42514256fc13700ee16ac330865f08a52af651280770b5604dc330865f0916123424484531621289609b86611601114e5ab83d087930e345b74137826e114c55e9379144a2af4229847d026e0f242298abd15fa2c224e8c48b091a2b7c16689d0961351bc245819b0ca6123465f8adf24d6274257ec48b091a108c21a84ab08ea274255ec5cb00ed2896245848d197e2892229c0770b96122c244848d026e2c4403b8479091612242468b110c120e34ad085ab08a51d460ad861505e50f2609b8b1b026e0f220b6c2c702d90f26245848d197e2c521c9c30b281d04de09b81a307920e4c3a889618916122459343938912194c0cd81930916196403b83c912c22ad403b86590916064c0cd86530912276c1c98bb917b92ad62dd84fb09e60de41be842300b6276c165958a92c304dc0d18751887249821e4cb010cde04dc0d8842107d601dc2d5835d07922dbc06680c9035634349b885910b8e00a427d84f3076200e41be4137930a04da2c8c4c509ae) (q (ReplayFast.packedGroup 6 0x74c9d3831b13a20c0c1a2887d1a560ae444184372ba5059e3e984a30f9e116c0df8cd527660b8c3698865109221c418181450c02059c36687b525ca220a424c1bf079e0d745ee876b10c22124420884d059610bc24780bb064e0514b064865910a1dac43246d385c64ecc3e783cf004e135414c827d02be1b4c4668d07113d1b4e0df845b1a1a222c24780bb061a0af41948147111e11ccb1b88928653048c19486d3287134360df845b2d110b8e9d987cf08b60b8c3f8876b003a1fd40a2880b060a18040df815f09aa009c261801504f6044440485c90cf616fc0c7874901b63c5a171d3b310161fd418282e31011340e337825899fb197c210480190022d943fa4cd58fa654fc3e98b1305724ecc251847d0f9e116c1e78cd5012233e46958807086655aa67cc1bf1182224c401848f01760c9c0a28ccf0da6059266ac7d3063a15c41224ccf86ba048c0928ccb90fa2f7446947cfaa7e1f823e1c7cf17ba1f5a251c7d309461f0c3f184d5004e130c00a85cd022e56d23e1c7c328de1f723e1c46b08ba1f2c66d87d889471f4c3e184a2993b23dc34088ea98e72c0c43e485396061fc218fc1d3063e4be23e1c0b50636333a251c7d3079e335404893b31a52128ca378d3110a61f0c43284d5098615c418e85cd0c952e3e18e864a8f8733f43e148539a3a08d469147c3837e1f0c5c788408f874ab43b793b710a5128e9d9809109aa009c261876b09464b341a6953f193a0be411a831d246a0ae42e484231a461c3c0a287c31016567c44247c3828a1f0cacf88808f872004a0488088e1f21c43fa889b2c52227a251c76b037e4ecc04883cf1a62332c251888b10e202ec3e1889f1a1e1c3c230888e8f8712249db876f0eee4ab43e182f91a3a1fd444781470da91f0ea318c731a191c3e3fa87c31135128e1e78d312766009c26a876b04fa06fcab3830119f2118463986c7255a1c3c3b78e9f09461a044414cf9891233e4681888499f3343c589887910020ae4a9a88e499971dac0df93b30122224c43e8ccb11e633e45c786c70e1e09aca384ccb804e0d6c1ae8d0f063a48d446f8301199534c61ac835b075a15ac4758d2b87aa2312694d3b3079e208440c880f0ed62054695882d07aa34a2695d2cd05f20c7441a82e3107134a63b58815105a20d43f582c52a69349640a8bdd1049348e1ad835d284a11440d5866904b534761ad835d284a11440cf865d0695346e73c8e6905123952687c35b06ba3162686c88f02825092683c48f1a0709ac41c8027002a202c0888123057a582477f4cff8d160c4cb0292fc99f34ecc67c4cfd99fa119c23688de99fb20b422f882899f31dac67c8819102a2c0c41a4cf988da224c43e8b0311dd22de2378469105922ae1ac835b114315c41d647d3915e0d641ad8cf9115e15ac3e9488981220ec23e9c7d306b20d6c40ec0b507611f4e22d83cf11421f4c45793d911560f540e6881d25164ed433c88b709461dbc956888899f70d641ad8cf98ad60eb267bc5c5281d229e5749042911311b41ac835b06ba0ec40488b8f11122d94453830d18e52ce61ad835d0c122ce2679c47b19b50f3e2c4835b019e0f3a674d21b23c210149114ce3816a0ed266ec57d0795336e0a8942499b3491499a4cd78a960eb266ac35906b60eba669c2911fd9333e0138015022e062a665cf4b1ea610f47a74cc3a5224a94084811a998316cc1f84cbd85fe1b2265dd19120920a2c8dc4cb199620a445d24cb19db20a1c760444d8cee11346584cb7aa2e0f6a658d56107ed32bea6583b4811f055c04749ef93e227f458189ee995b070c2309324994b022c1cb444f8392113a64ac5390a7619da647c8430f9a098441d4c8b80fe5752644c30d0d8132168b88ae92005113e2e28433089d32067ce8ed105123c9a63ec28f051646ea63bc56f0ac21362636c48515e52716a898930889f11a44e2444b8896113c1d74c6b9502266c67889f898c756cc4cd4c5f84a2090262dc54708920e5a62aca6f07aa2a02629c433121d311648f82611405310e5e1810d24e1310625684ab0346198412d4c3faaae2a1a567c63f076d2b1e5638acf205213748134c3b86364b8a58fc429163d10b648289bf085a3742548c2bd15212b361868acc97e71a2c5f94c37a2d6037c7434c35a2da0ffc8ba45a18b424f0431d4225849214cc69c8009044930be83e91ed172a428a615c6190b95307e3c88550983300d41b093f5006a304e06f94d0976b133c5da4c1189c2497a604c4e10a0625622ccc6870b31041e2d5810697eb0914041823e97df037c1ef4bed8cbe19bc2cc4be78ad208fa4e5c3d513952f5e952927297a716f48ce4bc38bca57225ddc44915592ed6116922c9763140c6474baf8266328a358c02d0d612eae10592ef00aa096a5d4c28905223c6a5d2cf59050a3cba5d1c4270bed2e3e0a2830502d106660cc92728ebb003c01c93808aa71d746b58c2f171e32dc2a98ba3046a316c04b8c7d172b13a4124957c8aa731f43ae8d6b185e00cc2a98097065e0ccc78686dd0dc61bbc35a8ba118b6532ca578d1a8ebb30bc5c78cb7012e08ec5d180330eba013467b4553971e32dc197832d02be0c8c2a985711ad5154e1968b8f196e0cbc0af83230c32025c5ca8c2f09d2154c5d1823518b631f4124957e8aa730bc274832d065e2e3c65b815f0646) (ReplayFast.packedGroup 6 0x30ec47788350cfa0724186846d09421dbc9568a2716c6220a32bc2b9003a16fc165834d100630ec3f5830d0cae18042ff88009997135426184d109960d742eb85d90ffa2f743f84c2786ba175c2ec8cca982f123424588ce981b02ec05c8d0e90030d6c1ae880097f71a342cb487586ba21d45ee88b88f870d743e1484186ba0494091884097531a0400e835d0be6309c5d2c5d910812dbe1ae85d70bb2349250fc57718191bce00e8657285612be0e487ea803b3474211835d0de6106c0d0801d2bb6197c2578803086a23ba457c68b16dd1bce26a84c309a2132c60b8d0c82db48cc7b283fb1ec10076379801d17f605b2379c01d02da22bc048845b08461bcc66a8473257e11f447287b111fe051c0e093530616502a379c01d084e05b200ec01d08fe348a00ec42306ba106c0d881a12bb619bc32f8bdd115e0d6450f86f307560de41bd8ba5003a2ea410a938927220d2c6944ba580e62e925d4c4d1015e0074109823f04ba534a50fc42306ba2f745d48873083606c4aed866f0cbe22bc1ac83ab06f20dec2cb8a1f042601cc10a825d1a53490c683cfcd15d243025d4c4232bb6199c1ad835d083606a422c92bf1a5212125d2c597143d05b65d4816d2bce1ec20b6cd0702da236c5d2847d11a505b641284d10996130c26a87fd038e22bc048845b0cfe05b261acc3508160ff48ca4d1d886634725d2c49909aa130c26884cb17f62e926a1c3250656027c4344d3991be2d944494d29804e0d6400a835d090618fc6944d31848a090418782329a5304643b24d0f91820f3c43448af915e305e2138c16915f22bc6874d239a4610d421888029a4723bc2198808915f108c1ae841b115e34a469188f7086e23aa691c35d08360d641bd8d2306f134a61ac837b06f2201c691c52b2c16007268ec4311011343e26a84c309a2132c686c7fd086a2362683c4d50986134426587fd086611fc4694cd9890620b266ac47f1069305e214880897f7109421488029753135426184d10996234c5d2c4330ff92deea5a833a8faf235c9eb87d6915f108caed865f06ba55e420d46f385721bca441c89b16ca23920a7c14f05dd1bce1a48872813b0274379832109aa130c2e78027002a219608b88448de7135401384c3002a046437985cf10891bce1ac809d06b61bcc31e863f07591bce00a8027023221122e8d16f050244ca04ec09d004e005408b8f50813b174404e828515d20d6400a91330ef23d8a350c027002a04622e8c09d044e0a4426a80270986005424185cf022e3e72113c35906b6174204ec6f3205e0d6c81c83592046009c00a82271cbe01ec04e86af0d6e1cbc3968361096e01ec432409d813a3b440af8110844f089c7e386a10de640441ad903906b2408c26a84c30472414c29883510c3218742e490548de70d648118027002a00d472f8b7b1da11a860138359002a0d748108ed102320604828422786ba0d6c81c835909aa009c35086f3044e0b6c13d8fed05ba404481090511da2009c00a94ba8d430d6c81c853700fa40bc350886587120eec820486189ce14c42a7878d0f261cbc395925706c1214e01784e9182d2136144910e9093153c93a879a80cb4aec032417b8a0e05ea422c35906ba4cc47ce45938a2a164a420c88517ba236a407c48307591f4e59c802306b2120c0568af28f7b0d6cb3b47b1915e4e2442245a58ace16923b2c4230f791c562e286228e1f02b42b583b08d830d641ad847f0ba302d41d745a586b20d6c1d643c3828a0c143008cf686cf0d6c66e42e3815e08f20b3c67d061a070c67b409f813e059c171836706b20d6c457856b128d0d9e013801502220f0c9eb883103ae0d2c330935f0442135426185c9259a4ecc2d2836711e655a447745a5861a0c0444f4367a7660d9c44f889b0d821fd21b3c1d701861c541b388fe87870054013811109aa4ecc13d83cf06b216944648835113620241938145037a1744441826b057a048c78f83c31e3917461e788c909aa130c2e4835906ba2f743b588d90f62049468f8ae30787123c26a84c30b920d6c1ae95831f2a3e041fe83c32821169617c8015004e04449d983670f9e1dac4074367ab06135426185c927660d741b3889f0fea19ec21a82cb037a53243878bdd11190d9e26a8027276609ec1b385a510a6202a2d2c145037a3cbc13585a511090d9e0a2832709aa009c9d9827b079e091c1ad835d17ba347c1b382cb037a3e045fd85d1119a236c51c83c32c1917460de81450b4b180433d8cf686cf0d645718d1f09aa130c268834f09960d6c1ae880b0ff61ff423787651db20d9c2e88f951f02169427780f68f9f206441c8b0310291ec6165886085c715c417146d380e60df2171c09f06b20d6c4a34167a6fe027e3e98167013e54fc17193b3259223ec47b8b03112d128e1888cd8868b2ea45d241e18a620782171d53f1061027e0b387d309461f3c04f82e30fd630ec1e793a713a2200c0e68d2b11020ae426a84c309a2132c1ae8bdd0ffa202c3d8880885c7027c96487ea813f027c171876b2592203a171d2c91029027e9d983cf08b61f3c171876b10824ecc1e7845b0f9e0b8c3b5886109aa130c01393b304f60f3c22d87cf05c617243b5801d06ba2f7443282cb08b60c0c300867b0b7e4b943d987a1068a027c412434586364064706817f17490b8e40a888510e2)))) (q (q (ReplayFast.packedGroup 6 0x2084b1c87fa87270b7426a84c30b8e008c27b8027002a0d6c1ae85bd113e2d9447383e311b62e1c466811318dd0b7626a84c30b8e0d641ad82dd2b06473a16ec4d50986171c1ad835d0726560c901840105ba11ec26a84c30b8e0d741ad95832406100416e839308fe135426185c706b6560c1c9835d2406100416e8f8102fe47cc697801d240a0d641d8854b00ee13dc1ad835d08762f745c383e50cf6111c61388df077e2302223c4f70cf6111c3f88879039250a49a487ba888f13dc33d80770046176419387fb10020efe1df934b28510c9e2ec832687cb0074479880b110a1a040e489ae8727009c00a835b06ba0e4c20281131ef10e4e26a84c30b8e009c00a835b02263e0216ec35906b60d748e69201080a4822161c681093909f63058317262105261ae888d17ba21c2011c0230d82008c16184f7072616f426a84c3095e171c16d801d004e00541ae811906061f3c7ac8bdd0646209423a946f08e620a2011c2c30c020e4c27b8023105a22dc2de83030de5008e228814909ee0b0c26a84c3095e171c16d8027004613441ac835b0b7a11a429a8fa3088e027c13e823322aa42b416e91bd02fa0eba193c2c51951052622d847b07ca111c27b82c30c0216f422885350f62074c0a485d91996270417c93c71101052629a809f08f6116c193814910ce15dc45e836711c50c9e24485bd0cf61804193835906b61df43d686230a9620720a4c535013e0d6c1ae8831029214d43d881d308b618041b3857505f24f1a2bac68f0b7a19ec00e86c90c4e07343d987b50f421dcc38b952f093a4dcc15c83bd2a221f5229ac601039e32f2228c2c309ee111c63943e5888e0b0c27b801d07ca234c61388df10fa066e350819b0ca10f9616184f7088e0f945818876888f0d745ee8445803a10ec04e43e5982e0b0c27b830324ce175c2de867b0c021b2431381cd039e1eb43ec809f290e1ef4433857711790b0e1c984af09ee0d7441c82c317ba236c36088f324ce33cc47342c3895e0e4c41c82c3069f23cc9d688fa858712bc44283931072114427b8a27064e1224340865711ce052422e86030eda1d8c3be8447088a0b0c46683cf0ca50b0e1f2853508ba180c3b887a10f8e0d3c1ac85770aea0f0443788fb013e0b0c5d4856b0b82101493f91c68caf12bc1c98cf31071194e329886e8c071eec0e4880a88a30d6c1ae85fb0c0631344734393895e13dc00e865708a20e4c479868103861dd2329c5770da90e4e27b8327095e195c2288145003a0d743c0865b0ca61a0c47d809f06ce33ec43788cd08e602f4473839311b62f74442880b058a21040de9410872700743f183928f030d6c1ae85fb0c065414473465b895e195c32d86d5919a0d9c47d465b89ee12bc32b8451144e23ec67d847311ce196c9ec886e8cb7123c0a2832706ba15dc05e865b0f021c5c3d788db17ba221440581bd0da91f8e420880a88a30d6c1ae845b08ca11ac473845111e5195e237865688a35094228819f0cba12c23f0c48f143d195e18284f70b7a19ec30086270f6a1b343d987a1028a0074a1c8657199617ca257cb39095d1c561ac835b0ae2338a257c4af0b270d641ad847d114112be3f084af2712213a257c7e1095e0b6c1ac835b0ace0ec404883ad19b2116c1b380af19f21f72257c56706b20d6c407845d09ee499c34083670ace180c2458687064e00741ae871516de20844128bdd102a164c04f88110aee1df43b684af0f75164e34093330ee21db43d0877d2bae15cc2c9471588ba13dc00e81c30e2a1ffa3f0c4f7003a0d6c1ae8c9d11d6238c933845d11ae2f7444087e30fc212743b887a1100e027c418c86d0aee2e1c46248078bb2007416195130be60bf42dd93ff10611f861ad835d170e231469585770fc221b43e9809f100e4cb441847e386ba499c46b8bdd11021764301848908ba0c9c00e835b2a1a1df4418876d0f7607345c387d30fc11dd698d87158ede4ab4b00470f8246589a369ccd911551a861f195c68b4b0d6436944f791ee2364477835b06ba13dc5b28b39113623fc300867d0b4a11ec41a81c3060a051467b45a591b223bc27b8b3911fe19f41ae835b16ca226c00e835919b620d40e1830519ae4f9227bc36711922364477801d00460d641ad88e508ba13dc2d288ff0cfa17fc57983ad0a961a843da87732636586c41a80ad0fc51a8646c88ef0cfa1c522d2c5a509ef239426a84c30e1e120c2e68835028e236447781c308ba0d9c464801d0d42222436392ad0ec61dbc98d849f0c9e13dc3ba8c6f87763492444c56706b20d6c44481648e1f236447284d50986171c47f848518de0d641ad870e98df0d7446c88ef06ce23243f183d518de17149054c6f86ce232446c88ef18de1dbc3cb83d50bfe19f422e835906b634a40bf83b10a961c52694c3591a3b3e342028f5e91b3135426188f719f611f423985c711ca34a468e88d89a5323dc9d6801d004e00540898439108934961ac8f75080a3d6a68ec8f706ce23241f18d1d1a470d6c1ae8f791f060eec7b64d1d91ee4eb43504d0f81020f2a18fc31f0f611ffe34087fe9a1b0ae40f14cd5a67a38b25d2c68b2a212d8e0de81c50f95289e1ae85d71749220e75e8eef05123bf2188c311029d202618482c90e451fe61ad835d0efa521c2ff8d388caf00741ad835d05721fe432b8809069a) (ReplayFast.packedGroup 6 0x19a40d581b1287621fc09382c11009049e34283250e464d6c9de871f08b6108c3a283c50706107c22b88d511c2176c093843e8997111c0f581e703d216d495882570cd258f444a425f84be079c0f492b11185066e0cd844711d2130e0f381e9256112be21895b089430f549ae449d89b6135c01292f71036228c66f88a488eb11fc923445188e60e5a12fc0cf0b12097a0cdc4470b6a079c0f482570346198425884470b6a079c0f492b104ae068c337943b03d606ac33482f70cc24984211937708e610e446a889510fe238447c85db0335111e41d938910d511168de9013051244b2221c1eb03d20c5c98f4417816a16020a7c1eb03d20c540a743e5812259421e7c32107790f0618e81e917cd0efe18e83bd83d20e4e2b8823e85c70ac4157865f082d056e0f482e2816f056c05b43678c5a193c315435d886e34f21adc4b924ed0d3e28184e30a390c7e7878b371e210c660d181ab07320e740c342c3a6621d947ce4227a48243620cbc40b07fe47720a4c409080e0fec8ef40bd88ca11bc2358b28816f07ac0f4861505ed027e67a8336813b15ac11f4027877640ea011c72f1631007633e84a0802b13dc1138023002a0b3405e401586ba0d6c0118b650292089c04f81c909ee1a0405b801d002a2dbc16195d90f750056011809d063202dc00e84d5004e130c00a835d0b9a045c13c8b2d1089008e0a48227013e072427b809d0046007440c834f1672223c22e87bb0ee21b0c09c8227013a13dc15c82cd063d052627b809f0d02089c04e8023003a065c98d8b390ee2223c3af834f267e0b1457d8148869f089c0118123024a05220cbc4f7044e0d3c166819686b3016cb27434f817a065e27b809f0d02089c05b801d06b20d7498d87710f424cfc9e7811d00b6256c21d84210ba651cc2fb40bd813a1ec41898d0c813f089c05b809d09ee00746a18ccf1672237c04f87dd038a30340cb82cb0179065e05b86d3013902f62458196813f02dc04e8227199e008c44984f7003a4bac416809f0d0649aa04fc0b7013a2ce446f802311264bac4168147044e06f43de88c10916333c6a1801d013e1ec4434868b0626075c05e834905725042113c0b71006089c1a785150b4a1fba1a7c4f7044e02743de87d30fd6070c05b8b390586332c2e185f085bb1184aca4227813a089c2418714844f027459c80b7044e0b0e161845d08d620a2161c82d08ca237a113c0b709ee089c401801d0d021eec98d81cd0f95089e01187f50ee21e8405b809d09ee007426a84c309a2132c1ae822710061a043fe8ccb17ba0b0c2f982b910e60c4c0f142c38b8613da113c413016e1112032c03100c902de2c9809d813a0b7405b84d50986171c0138359002a044c68e8d22813b0b0c1a784f70b7a19ec16182dd091e02dc26a84c30b8e00741ad809d06ce089c6a18c2710fa200c162952f0f3a47fc8fb83c10ff1089e04e8439044d0d9e1ae8bdd044e0d7459642c3803a13dc05b836708d20b0c3bb87210ee21e84ac1802309aa009c1ad835d10121ec41c98279077a21c45b2887928ee128c40a43bd8bb20afca97439389320d745ee84d50986171c00e8027002a10ec4324367ab0602dc01184f7003a0d6c1ae889f16ca239c22e82c30ee21e845d482cb1015027600e809c85bb0b7405b84d50986171c01184f7003a0d641ad835d06ce476490592110802485468e83930cf60ef444588c116ca0b0c45e84850ede05fc3cb83b10a9650a21dec35b06ba2e1c21d439386b60d7444f88cd16ca2e1c47383e311b50d9e27b85bd0da90b7627b835b06ba089c5c383bf03aa11fc1b34227816e008c27b8027002a0d6c1ae82270b7a227c46d8b650d82239c0898abe844f02dc26a84c30b8e009c1ac801506ba476490584011a3a485423f8112816f135426185c709ee0b7411383bd08b602dc1c983e508e60f3c1dd83bf088619ec36a4443804613dc1ad8443117a233c400967716c654da221c4d509861344265835b07c6236c45c88250ffa59dc5b1830d29010f3e0138015079d0f9605b83bd044e0b7426a84c30b8e008c013801506b60d742428b6507ca222c1dd83cf82263dd21c9c0b709aa130c2e38227088502de11384f70b7a20e41ae835b0046227c5b288e7028e0e4c2028027002a02dc0898d22816f20e403b835b077e233446d83cf2cee0f3443787e7016e0cac0df880b10821d821dec2270726135426185c7004e00541de84430802044c7d14443804e00541ae81131f290ef6013801506ba103420281131f210d9e011942f1115089e113958308fe0b7426a84c30b8e13dc00e835b06ba0d9c90e91f9077610ec2098b8709390d9e23d847f05ba135426185c709ee0ef423a83e306cd0ef623f845b06b20d6c1dd8d0b1eea05fc0c083b10a960ef42b588e2877b0ef403b844307c6111c51388f30d024d14301444780ee00741ae867b28521ed43d687730efa176461383d526661f0c3d893d70fae2f7444043938726111c23d958309aa130c2e3835906ba477c1c9844706b64bc423a83e309ee11fc1b3c45106ce1272228c4f708a21276466887511820c9c3fd445186b60d74228447586b60d7445e836708a32e1c6384447844e0e4e0138359002a0d741c981131ec10f961b388968727135426185c707260d64013801502263daa1dfc35b06ba104c5c38875119a)) (q (ReplayFast.packedGroup 6 0x49c0ce811d013a0be405d80b903ea07340f0856b2ca2024407286b9255a050c0a2816282870cd40a141e1833a07849f8809c83c307d40e680bb0172049c16d819d023a027417c856906560ca440d965101220782195c0bb013a0be434283e526c10aee05d80b9013a0be415d83370e3e1af41f280e483eb035c08e8127033a20ac32a83bc828707ac0f3881b078220dc41987e9160607d44098bc31045049e0ce811d09ae07ac01284c50026050c1e081268287050c08e425f823a092e9c487cc83b70f0412f419d83360472073c09d05f202ec45488bf0cfe4d8419d871f0e321af43a286f701ce0f1c125802d03ce07ac43d8bc311a205ec37688ed0d5607d4651419b8ad6066a0a1d3890f95047606b809d023a20bc0a1831b082d050e04e8143063622b20a1c8e9079e23e404e82f908d24d7208ec0d711d2027417c8143023a23e41df88ad02b711ac9ae411d813a0be4236935d115a0c3c08e4143813a105c18e830f11f20476ab3889481af008405d8247003603443e380d72cf2230c0ce88f9023a105c1a6815b10ae0b3c44a88f5160621fa08ec8f90fbe20bc0df80bb09220cac26b80250042134c0a1832d03b61a440ad88950c020514233815d0c2e06e433b811d0ba61f8433d88f488cf076c19688f90922135c262801308e6173c5a69420877b05140df80bb0172027417c81e181ca1ae4956816282b70c3c04e414391f21f7c41781bf017615dc24787c5013a0be41958323115a02dc33f815b11c24d8438f87190e3617fc2338093012a1b3438b87450dee1e5c3be86270c52050c93c9375078e092c282859f03c1067606b88c30f8e20bc04e8317063a225420b88ad028a1f7c41781bf017615dc04e82f9100a0b1c04f87ab0e3e1d140ce83c7024a048c29040d78f8e16449c480bb048e027406b831d191d035e04e8569062e02ec3e680b906562034423883f037e123c2bb814501ae11f41d987ed07060ef43a340d78f9a20340df80bb01720cac04880d7077a1fb232ac0910ca91f2e05d8247191d1f1e04e83210b2316440f580250026045c69647c38de6061a3dec14b030d1ed60668028815b02b4a7d47b38096038497a47b181b600bc55a8f0c8bbb1064a1885dd04f103be1638429024a567419b40a3814603ba39bc0432919148639b817a8a3f148425a851e802b005463b47af802a509a3d6c01517690e5600a83948abf00542af4611802a18421eec01507b9056600a81588a5f00542974137802a04da3d4c01528a9052e00a814a8f3b00549ce4781802a4e323bac01527311db600a96588ecb00546624761802a4fb23afc0151bc51c8e00a9404818300540604715802a51f22c1c0150b051bce00a93ea8af700542bd46d5802a48b2369c01525551b2600a924e8d8b00549284029802a00a226cc01509b10d9e185957527520d9a360c61b0aa11a8685c828922311a7e04e84430642205a32dc4730f5110fe21f83b08caf115457945818386160209fc435027d065e20481968ca70c5c974465185f232c2327c08323c513de26b84f68997135c2654155839e1a7a034c15500d1191e34292ae80ef01dc5ef462d80ee331a315c07716b5188e03b8d468c0701dc6a045fb80ee32422fbc077184917ce03b8b9e8be301dc6a445db80ee34522e4c0771a6d170603b8d4c8b4b01dc677459380ee34ea063c015048e02ec06342e586020b922c0c67d27c915d62339480827f0b2c09f45738572371a126c1bd049914d6166954889ef177ca3244db861a583a26ac2cd2ac51346274909c8997177c93642fb85f6191a261c5670d89111e0668058853f0b0414f443f876e11ec1cb441781761f7c13088ac878b537ca3a43bd83d6079c0918125107a2f0c42543498d124eea194c887028a206a04ec3bd01390c46194846d06210ca6413845f10550c4623388dc829f0bec0a7415b8cfe0cec9dc87c8829f0aec5b6409d813a10fc0128013029e105c41b830702220ca20a7c581016a0ae4184831102b607a411f80bb03d6079c0a7924105123f041248fae829f55d438d87970cfe152c0a78624865302ec0f381e91e063bcc1248ee086230c2405d84d7098a079c0f485c9062220ca0a7c1eb03d217ec30082f10ad6225204ec14f013a22d405d84d7098a079c0f488b10b920c462df90d920ea092484c415b817607ac0f381e9212242c4124906c829f02740ad809d116a053c186881a82b7105ca6e4141806a312a04ec15b02820f141a4809d10fd0506223809d0fbe02ec05c81eb03d2027440288f5038a2c0c44a80b706220bbc470882f0282122c233830d0651111e04e88f8887f135c0f584c52c210d260f581e7059e0ac4157865f03420d221e2c09d10ad0e4e239946e813b07a404e43258cc2068c954425faace1f920cdc0b52ca102ee223819b017617e412f83d509861f7a05dc4470176079c0f485f925621f7a05dc0bb0336111c0f581e703d216d412b86610cd206ac0d182f7064a20fc421834b280e0c74406956710c50c9622385b50cde50ec0f481e7256221fc223819b017616d4337943b064a0b4c0f3821700b61fdc9d288b0864b16d40f481e704ae068c330834b0cc2135c0f58025098a004ca03831d024f04442e48d2c8177066c22384cb03d2097c26180bb05f20bfc1c988f8817702ec0e681e703d216d412b866f0ae6) (q (ReplayFast.packedGroup 6 0x127600293e8892f001436c4495800a181a249c0050a211246002929a88cf00142cd4443800a1b9a220c0050ced06e600281b8882f0514300874887cb0f942198b2e87cb26542128998879f00140b7859a878313242d782b72cfe4df21a7c4b907110ca6029821326f50b6e01186dc836f130429640b7862e1212055c31b05b1001698180b7000a02ac33982db294a06da16dc005015619cca5282db016e0ffc5fe42db800a0b6c0558673192e30c45f48181020204640218328835f3c345ed832a816f001405586730c7e288416d80b6800b0b6c0558673069e06bc25d80051836040408a817f17150d3e1a782db015619cc1e08b490b5a2d04080949916764f8c00243c1835e0f0416d80ab0ce6001425d9303192e58745d343c1835e0f040d78bf10882138c1e7851d0f161b94a7043cf892212544e941af835e0d3c27982db0d764c0c64b434f85b602ac33983cf069e311c6508bfd02024c0c6b99499176e306c5bb83e50232057c1fe8ce5074a36346a784e901ba55c21f2c04307fa33921a7c491092a0d3c1f2843b19710f961ff83ce869f0f3c14883e5069d0fe61088c7487cb0a445de82db18160f8e0808fe6879f0f3c6168d61052232d21e7c3e11a0234140db43c7820252ea16dc2db050a4c0c0d78c30878302ac33984bb000a300c5c043bf921a242c215891085b709a40558673077e0f0496c82da878302aca528672877f124424a930313ae32e21dec10118350d7601d8778816f12ec05b8bca869f101460a433b8076044219bc4c726f90cae20a929286532ba4668431181ba276a0dbc493092a0b6c6738be4835f124424a89d6834f149426c40bd972e0d3a055c0ab017a0fec0d381af06e204545f441af8156045425d41a7817a10041fd930319a102f605e8d01015604545f240bd8cc619ac22d925b0156124424980bd034e11742318a30834f124c24880bd145a11a451440ab8156116c0d381af016a061a055c32b064234140db84630156124424a8329062210ec6a94311892a12440e3cb1d084e2cca0dbc0ab06560c842498491165217140db40ef838e03ba0dbc491092a124c91b85cb087635ca055c32b092611a422e81b701560c8418d8ae6836f12542498321162d02ae1958321084a1174234832b05f2124c05593bd058e277a055c1b701560c42195c45b034e06bc5c84329892212542498b1d07c62ca2188c45d0926125c17f83d50d2d0bfe234896c85b70fe45fe42bb88624c6a14fc5c508de189a12fc1c7053e425c09181ef0a2a571426a424b8d0e4f820edc9b512fe0bfc4c0419baab23b5a0b1c00f2611056e01c93e6825704ac2188433133904ae4cc84351505049e1308a42823b10d42198b0681af1774095841a816f13cc6c1402182b6049c01080d70afa02dc04e801b0026165c03a819b03b604743e680dd0476058a0cdc01b0026049c03a80b7013a07ac01287cb0636066c0888d2d01c21f320adc12701ae02dc0f581e70cbe1a3c3e592d102b5066e05b809d03d60094009818f06360442093c24b0042035c093819b05a5049e09380d68497008406b857d03d6079c29592d30436197ca5f967e83371a3c96941438c125542077c12516c1035e3ef88f5033602dc0f581e701ae03bc0a181e197860b4a0a1c19b016e02740f5802503d2004c40281e1023a050c75f811102fa058c06e81da83c3201405b819b01ae03bc15c809d05f2016c45688d50d0607820fac43502750786217939e81df03bc16482cb0fed035e06b819b8336027420b887f10ae23d4167831d063620141a688f9105e3224474419b813a066c47a831d061e23e4581889481af027418d80b701ad076e0f5819da16a440c1448fd683370a6405b841713560b4c077416383d6346a0adc2d1136603ba06bc0250026044406b41438286045c78b414380be0a2427690851dfe04440be815f1cd2312491c411d83d604d2077c1eb01cb433c7e68289215d02de26b84c50b99008605b811d01de050c01080e507aa4e2442841359b761bd46ed40e5823a02dc07781432712211a010d3ad004206fc0724021a75a1a3426b8025098a004c088802128de12c4255881b033e10e42e6849d25ee508408d88b480434eb401280130222135c0f584c50042134c23e84730b9e0e5c0ad8f81026a0eec68f4135903e232c45d8135118d056e2e285c311f9050e46188ad07aa23a4a37847f08fa11cc41788f911c223d40df813481df047405b80bb039609840a188c307aa23a40ad882f013a0be4077847d08e623e4470867f0b8a15d2077c013004a056c08c882f013a0be426b84c5100a03bc46a84390e1a23e42e7942082b7027417c81d508fe12b4402843901de23520a1c19b023a15ac05d8261004a004c08c84d703d63afc77f859505124f8c78b41278a5632aa08ec24b0fbd039ea58872f0e8103960e287e881af07ac05ccf171dfe0a2475f40b7813a0be405d80d7023a067405c825f01ca224441580b7061e110c0df88dd115223c42ff826101ce0c449d5854b0575039604e81cd01ca049c0a183c1061e2274236809d05f222643f982cb06b9050e04e82f9110e02dc22188a5116a051c33e8cac824f027417c80bb04c2056a072c09d05f202ec40b869f016e0c3c41b881b062209849ae40b9833a047406b809d05f2049c05c87c90fb6076c0ad87d08173) (ReplayFast.packedGroup 6 0x904383875d0c53133c31440cf8b2a0dd4459857f28a6033c3fd8075007209141208229045a003c21f832290df21bc79c48a58b5a2292459d3950ad6593c1ba80af116651fc346926917f631e405f894708e6388245fc291050e3fba45ac2b32bf21b22459c0af2c9e15ac45a88b32c1622fc3e882b71102211c15948cd84821c1c11948bf815e22fc584856b116a22ccb0580f10fa2165415a88810652092c9a8937f0e2522fe2b588b305424cbc45a82d90d1e075c961830f119e090243bc58d0b1e143443b48bd94ca2a0c1668998916f466474885a11ffd22d62b58595117a15ac45a479dabf21e7245ac0af1166165445b88b491674e2445f41b5916606d217ac317046509ce04e827305e9042608481b8917f02bcb2788bf161226cc46648d185024512467d60b0e12165a466c56b272a22fc1bb83750fa2582c20f88cb93ae22c2464c5010b41231e5278a8515062c0c52c48bf917e0b52462d3db02d5230e69f8f5084e708c413982f285f70bec56648c18d8a10722a4c57b0a9122fe9ca88bd842a593a044c089046522ee2eb8ba291731b1402c48b783ee4cba45ac0f12c160ca415a82af0cbe19bc28587d103d649342ac48b1a2de22b65748ffe84cb0924132445d88ba11022c0c3050b0122aeacc827491531a1c32445598662163c2ac87751022135415b48a58b56043a448c52709b11d8621d848507d62f72056d4df00d6074444880ad0ec211ec9838b2d06f1228e91f8f0291431a042e195f70575227e28893e2913b19a4324489b955a0f041fb483d8cce20f244cd4890a25225e0f782070927025c24946258cfe18949d49450912b422486a906521a201f48694893840a09b40144891813a06240c5803b0295223e9d6843a8ec302741d28760911b0fd4161488b86621b2401481b902120ada444c12328b5221e235846913f91f9e3f487e7006e395a442c5e10a2522062bf8ac490ff3f448728289216521f6a8c94f090f7264c53882cd14c1022e0458159072d1fd67db902f00fa40e229bcc2107761fd203ec53700fa0eeca458c2090f30124b2548778662136440884d502590f6e1dd8c0f15b60f6a43ac99105922672439c99f05962a2a438c1db1311191634386448c9b19340bd473b8a6e1cea436c2b310da197c337924c90df3b341478f8c90db2044159486b8362155412e486988e64e12433c1f706ee085a432c3b1076e218e239930090a3204415b484f83a6539a41cc83905962a4241cc839134d15262a484d8909750c44eb483f8a0a4a9a406c83f10c621442c0880c908f1e1416c484589d613bc51b90608c270bdc307861290870dd41d8481d84a2085a003c00708da117c515449189222072420c6710366107a41ec54907b920ee30782f6906f199c41b4839857e268241bc5491021185630a954e906b1444a1f4833924e0af4481483197ae49c2417c43b06fd20b6167821e905707440c34279a9aa09e2414c8110881209e02a820a8ff7005c3fd482581c224ca411c1c3037e24c2410cffb1fee0eec7fc481fa52a035a29dc53b103b183c26c47fb801a1fea22ecb670bc213620dacab1036a2baa17fc45d05fd206e0e489088c27184c26c481981b6019a3ffc7ff1b6d112622493008217042c97b48179c86394c2028e48902b4c2c1d64813881a3cfa408c5e30bbe13621dfcc7f077d115e308815908ad02a60548028901f0a2473e480b821e031a0dac2c5137903d60d281b501e9021e04380d0900f068c9df480581c2592a401c5130da5200604e86870f0219123ffc1331f3515de0f7809709aa0ab42bb84d88ffb15dca0c47fb80321ea23fcc4e7196e1e6a0f9c0e103e51fde10893188feb2e6c1ed47f389e2163c98c427384e613623f8c6350a211fbe28087e883e7012401880630d4a1ab492a872d03e612d43cd47ed849230423f5d00d0776402a3f4c4e112b11f9e27094f881e7075c07947e58d0e172a011c4e125c20eec01187828fc713841dd925906c11f8608080288fbf013c1e647dd89f652aa3edc6110a891f6626782768faf06940da80f28fab029c1d987d3811a09023e8c65f0cde165a0aec15d03711f3e5ff95ab16850b0656e82c115711f36310861f24311f2e8bf90071d320eec25b47c98f221cca3d5c0df1e1a56941ef44b78f8612dc3d547c7a5061b023e2c4e909da3ea23e1c0df006631843a447ab81be01ec5a787488efb1b1420d47498066313a3a3c389096e48e23a2d0410e83484414491448e330984520471789aa09e22a2c545072d1bde31085508deb4a949b38ce68de70eec937415782ae00a2373c2911e2d1b662208643065e0c8a35ecf3905023c8a35cc0f329be043c060469f8d32147a34bc02d15ad19de25684ab034251ea339c5c5086211a4911466baa4e4a8c94f4663868a3b1232ac433264518a6985853f0761189e02b80550371185e08685b717c50c4601883108c0f137c92945ff87760f5a2eec5030b41174e2e985dd1f2a10347b045dd8802100c7b545d3946a3e8a067c0cf264116c67688d9f02663b0a2d7ca6d08be29ca002c00527cd056e002815a8b3f00143e1459b800a56122c8c005191515de0028c94889b00142264575800a2d32290c0051a2101fe002807e8a3b0014ab04511800a541a282c005283d135600285b0898b0014a24410b800a042a25dc0050de5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc1e080c1093251bc9669497294a2b0c782862906c21c9c3a583d91e120eec78343c18f4e08dc39d40c1818600ac1b9887505aa03041d794a50159030616a8875005603cc965806f01860dcc1d79497075e2b0c782862906c21c9439780c1046e1904a2787fa818302fc04e8651018209b4a7140ada596582c21d8bdd078203cc037809d015a4f4c3b080c08057030c1b9802b076119ce3928695297219ca015c875005651bc67592cd0c82525c4bf4a2b8a92277e5748f0492ff513c78b402b81860dcc43a80cf11d60f343ef83cb28960ebc0d180750cc22b14675834b00564b645618f0506c21c9434a89de90eb076443a489399d63d7c5748ecc90eb21d406183730186108c067805b12fe28ac08a83af08b6120c4494a2b822a11fc1d74a2982023f924bfc2d9019e2a1c2b892488fcf347c5718d190a021f9a45bc28705223faa449ca811336191c0e495fe90eb34cc061484381a60262339d063262e3c020ecc875058e0b2c53440c392fe1f5ca6f960b0ce6076463c9467281a4afc24b80bf0186197c3448a291086107c06782d906f200f4122832311260ad44d99555116d28a64bf867328ce197cb05841f0d122b7ca0680cf14520dd40db943f08e60fc408a82c29127079ca448893056528a64bf867315be0e941bc4a2784520c8a426cfdb109a42da3fac103067519ce4bf80cf0fea04ac5138cc90b9619cc1d28245150e57844cd4a27819e0dd450f4673950e2a043398a8894434894144914e943f0b6461f88b68feb033c4bf8a2106f201bc50f81b7099a582c1d893430a1615c4a1f8a2711fe28a416a87f5046e1e9a514d30f28d604044464a27ac160b6445882b51365287e1bc960b143e0ec2511cae923a128860678379263213c41d84a1fa6864c3c4eb4a1183d62f0a4bfc0cf14220dd450f92bf13362a1c16c82cb12fe22da50fca11007a01d43ef80cf19d604ac4758f849423033c1bc8a1119d6266c1d8870d036e2a1ca1f95468e130f341e5944b034606c43844a1186f2237401080cf00b606dc1d8875f19d60f2c2b88a112862239e4738a86942306dca1f88f0941f4afc16c870d0b9615cc54349df9e0e3c246108eda93b7033c47549d393ae3c3a4dad0dd15d23f5a16bc07500a6014401082d7164e23da4acc03712b120a61988828928f19bc47a48e791d6251a314c03711cd131e26384bf0c5126c64318240931310ec9398bbb17b925fe4cd8435150d25b68668e6b2196430ca798fcc90d30edc63c80bf10d1256e01a8e3692b300cc72147518ea2532a4a3ca5115024e944cd490dac1651ec96148ff818203ca47ece73221a442c87494f31fb51d463a8930088930ec422483b6836f13240db48fb8802487247cc4e32ae123de522858311eb058c46e87a9148907a60f4810d294e08bc01448f3825628422b9c5731362432c2f490ce91e34bdc16148ef9446247c1ea8a2e91db27e45448a810b02296a475cc55126523a63b283d091cf00d472a40cb81961c8a472cbc30875238e1f48c6c91c304ac45bd19922f2140445b48df90221e7246ec0112095236e26c85870a2523567aa82851e55127646a81710939178e45980210f3a177c2f1877528f1198e83f843a800f126400346518ca2198a3d7c4dd24f50a7e186829e858b19ec162452f813a14ba0fac2cb03e90f062db83c0814702fc05145b58b6a1eba3d6c4bf0f591c1616687048e2b17e438a46d58bf21b523f9c2110fe50aee34082ba80d3183403445f98bf2008246cc07100da01cc0108028892707bc2494355837e2dea162c2c52c5503de1aa80f684070c041014705885e1c122b6c3030ad91fee87b92f31632423a3fac7fb15d21fd23edc39f0fb6195a067c56b019d235e874908d21f643cc03e906891ab0cec07f849c919724d448195b9126d1cee7e68e6b2182430c8639087218a01e439d488185223d123aec0d1037109ce014815382a609ca067c59511660084067824b110215e49da837506ee1f443ae803900ea005c028923b11aa08fc18e8b1b05b226cc38688ca91ab22cc01085950a4e092c2bd8579276a1f449ab823529a64c442d682b70c9e33fc16b89b3033e22c4469c4b313ad1d761208245062e1d74984965c8ff742848e5907b238601f48e847f59f8e1fd482045499fa63f547d58fd700fa3ef2228c8b300421522158c2350761033e15882d508a21e142bc868f0b2a0ddc95f82b1019e0ca41ba87d111662c54954830f03421d7420f8075002e08cc3fd88cf93ae22c441c90a9119e2ba4b3448cfa04641ec5ca90a08ff7275c5074451856216541ba83770fa222cc01082d71366114401c8075002e006491d88b10ff6573423983f30b9630d23fdc59506ee0dd415882d7136622c4459802108a200e43e88075002e57aa228c59505620dd41bb82410ff61a34ae692690b2e15e41d8808d08a11fee2ca837706ea0b5c4d988b113ae16541ba83770fa222cc20f8419035206840d881b3000a4c8400783b118b60eda158c595019e0ca41ba83770a4e148c3e888b300420cc4158868f0f0a15e42bd8d690ff608fc12095fd067e00e40ad807503560f3c00c952b2522506416147fb8af20cc445987fb278e09140cf864f04de534a3fdc30f067e1d7404480048563033c16c859506620ca41ba85270a461f4445982b1056a06a40d0815b000a) (ReplayFast.packedGroup 6 0x3f14269900e83cb56dc20989d683c701ac44941d78d7200aa0e8ca232081041e0ec806b05b245ac5748ffa80df26d4035c06b066e00ac037810700d60cdc01580cf02c607641a688eb0736512c35c406f80d600ac03781d126c60e6c4d8837315bd0746035837300d60dd419b88e080df01bc19b80cf1266037c6758e3e820f076496587a709a61502037c06b06ea0cdc0158373073625b447e81d9069a04aa035c06f06ee01ac067955e815b0b2c4cd406b80d6041c06288dd066e033c0568c3b06763b0c5748c371265041e0e8806b01e602fc01592cb0d7200ac19b806b069a074407980bf2a22198432e865f25961e9c26982f9174a537c03784230a960e7ca5486570632226494a861518761fd440681070fcd07460678337078201aa056c33700d602b406281d12896058c01586b90042058c46e839f03ae0f642e5863d03c5075e196833b03a6167c97141d1818a0ee41e240ad866e01ac05688430f4e074431483b683a301bc03580ad108603cc05f83372a2219740158ba529be0d341cf94a90cae10ec2e583eb18360f62056c06b066e00ac8608e6b219600d427083610e5a1adc05680d325961e9c2698496815b0cdc46e8c1b1e0101ae0378423066e00ac067805b015a1f5ca6f960b00d64d8c684944b16a2074454089f915f2266c339864703ae079452584da8ce715c41208245062e532a0ebc64703ca29aa035c1d9066e01ac0eb44cda94a0912035c0ad00d60cdc067885729be034c01584cd093231e405f839f26b2197432b83951d8638fc7998ad910f9133601580ad2c16537c03780cf00b60e7c266843b1836007c0818af50cad13364158a87150259d46314497913639aa056c8dd015a033c2a28c1b0ff511267828ae925f50f168608e6b2196430c01a84e10ce60d82056c1d9019e0cdc05681d7848209141db8449294a4b6456a40ad950e07642b88ceb249101be1bc80ad066e00ac067806f018a512c0b188dd071a2c4c61d86b9067606dc99c93430a161c2c431406f86f2075c05692bf066e00ac06787132c164b2c3d39511174a03cc035806f0652134c266865f267202fc3ce841f078a0e7c46743c5ac160cdca88865f083e03cc05f865d29be4afc32b839513ae0f120ebc0ad03ae03141bc944b02c600ac35c80cf036e031446e816300424afc19693430ebe0f440d581a3036212ec98789d283af02b495f832d066e033c38994df2c161e9ca8881d701e6197c32e8497017e21a4266841f13a60e543b04869815a1c4c19b802b25961e9c26980d3257e23ca389c0ad257e276a05bc1b727c502b638987d72c16537c0568d0903a24d8c015886928960e341db8241048a02dca6548698e2602b4067885716a20de40db875e815b07641bc88cb0e260cdc0678a25116221a4389960b13ae02b420d48cb86f2033c38983370056582c9a1930f116227541cf8ade913753448434713819e1c4c2a28ceb0ff7277c75f471382c600ac06783790ff6291444d83b70482151c9808229087e11e4389489b819e291401584f1073e276c25584ad0cc2068c98c825c8ff70cdc67587fa90eb0f6478047fb83b23c0235cc2410a8e34c22a2d44b148915061cd824089a70c3ca65447bac2e144219bc2d9065a00ac16a854129be582c03781d701e6342405f8337063251bc9668691294a196c2a283971c42110426784d3054a338435c4319805601bc196960b29be075c684833701e602fc96580cf063213341bb8375036e289419488ff072e275c9f183c5022a040423d9437056d0f164468c80863300ac037832d2c16537c0eb8d09066e10ec079802b019e0de41cc8319022a0c6c1e24319863231aa2a0c54106ea1fea431c3f305851fee16a80cf06ee50c446e8ceb036e4bdc9f182c28a830b64015886328961504a3792cd061e532c3fd454190c60b6416a802b28960e341c788dd02c600842a08d310ade2044060c43b026203022a0d44b02c600ac1bc803d00ea013c1e88541073634c2431c2d9108700ac4ed946f10c61fee1cf82408ec3529432b459f82e2167a062c0c501e50cde07980bf2596582c2f28421066e23fc0f38a10866f0fac0868397066e2f0a320c271056d030e1ba8d448183512c44d8420815b1124120402b819e030c43a802b06e602b415c87a7174a0ae41a68423018102b606780c310ea00ac1b98423015a0d343d38ba501830ec461d830f018102b60618373019e21d4211805b015a51bc96682f9076211f42a5899b15122a1cadd81f4815b033c061887506ee00ac6648373075e0ec42a5842305aa02b4187831b11d900ae01580c306e621d4320946f259a4b64a37847d289e1cea320c02b01860dcc067805b075e116c320473ba3b22ba4824464188462a044cd81c9093e1dc436181f5150d00ae067887500560ae41a6832511d50f061a688ea8057030c1b983b101860dcc43a83770056108c02d854b078251bc96692d90c820be4a2788cb01be3a9c5748e648783033c0618875084623ac1e58661079a068c1a5830f063a501c060c54b11d900ae0618373018221d401582b901860dcc1e087a7075e18a696c94a507b33afc1478f16878321d401582b9064a0d344ed4325879a0c941e5402b81860dcc01580c1a1fe39c486e90f109c200d41b0807b0e5a1adc4218ceb1e1500ae0618373076200ac43a80d30186)) (q (ReplayFast.packedGroup 6 0x1a3c58985230a4e145445980210fa24d5ca29878524d215e42bd85e3040a4bbc104837b025a011c00b92990b5a16dc466894b01220e741d3887308b207941fb849d0cfa3e143ff84e9027e03841ea85af1c5504fe3e0813f1269178e0ec859f9ad201ba2c5d19b1c0643248c580e122f259c47ff454994d209845234545816601122a0c01f0e45148627487c7247113f6298885285fb4dbc91c41db83b621c44e182fd137100ae48d802a85d74b7486342af926a10d4481420385d644820f1c2af03c5079653a89f714b229f4411820282c748fc0b181e521b1136e1e880cd26f512ee96e86bf218d12762d8898320a1125e28284d8890313d498c444b90220ad2212c903126a0b3449543f7933226744bd8c07132d0f662868baa878310944ec4347825a4bba182c29122bd01be037899d057e2632037c2cb00dd0bae8c882891ff50816a188205040e04bc98742e39c0a186c70342d785063f2a157cc7d20220a3482a41e5851e3f3a0f1cfff22c20a448ce4163a47e42fa0adc765079500ae0158acb060a2bc20a7c13117ba06e422583f68217512c5794107977e3b1a075c22d102103a6643880281c7598c81140cf9cf60a2475340c3a3de0a2489b408f811e00a2060c435132902868ec8289226101d68f582892269014e81f8405209100e67798ee11e9201f47a5402b92362862002c02b015e33ac0028039005602441ba8182807300ac01c80af004100e601c8005019e02da01cc02b0072014c0758075014205d494c40a18056014c07588dd000a033c0db837706ea028447840ad9da23e741488f50814302b4015803901d6068c0d08005019e02841bb805b286248ec9b2866f11ea4afc47340538056028401c80530182110c1e784ba818300ac01c8053000a033c0db80a106ee0dd4060810b05850306a18923b0cbe0b549548106814302840b140ad800a0ddc061406b9396243a029c1ab01d2056a028c61108a9001600280af00550016002837300a24afc01580cf03ca0e9c9828c6a80a300ac01c8163004200141b9805303c648ec0678545073a01ac02889b32aaa29bc8c5917907764602035c02b0072014c00280cf06c60b5a029c00506e60b6406781d92192283c095404f8cde20da002c02b015e0304015803900ea01ac00282d518764a64067834d009e014c02d80ad068e19841e888e6815b08d411d8a87015a3b7c7788ec3172a3d0a060c005019e0b54aad8d0680d7001416a806b005600e403a8053009e23740678a4504ae08a411a827514a2299c0a78a5a80d7076400282d51a0d001601580af000a00ac01c816300ea014c060806b01c61e7432f834681c700ac002802111ba00e403a80c100d602d494c837901c6033c9668053066208fc175834305c60a94157826f05da11041e092cf08f20f1657f843a8783172c01084fd0eca0e4e47583379f1a3d341488ecc85c703040158039066e01d2071d2cd00a608e42b78561102254ac157826f002a144c330866901c50abe331827a80d700ac01c816311ba01d4029800501820c3c15780cf00d60de2157c2e3285a1e72035c02b007201d4060831b00a6013c11a8257061e058c01086c911ba0cc41a0806b130a0f041c982ae878309ecb0b8520855f00ac01c807500a62392060c2d900a1001601580af066200ac01c802102c6237403a86c900a6001406082af0f3a197c3378347061e148219dc97716620f54586433780a64b3447240c1800a0cec015803900ea4b3446e80b52532033c0278379066e0a9478588eb079a0e340604337800a00ac01c8075259a02d494c805317860cda175c02b007201d446e81630662056c1a5865f0cc254ac3d482eb04f6133c044433b800a00ac01c8075009e00840b186c911ba0cc411a833f063a0c6c187834102b6127403580cf00a6013c12b833b009e014ca95866f07a20f041d0946f11d63c2a1e0c5490b960e2e5748ae2867709ec68b84c9099e26142c54005805600e403a833105b2076400292991e01001601580051e010cde4eb843b1e1d04263628420820b04140844319875a0f446524005807205bc0ba800480a300ac01c807500a601440b182b50bc6251a0f2c0b50055078e01580390cde2fb447a41d7aa3e0b8a0aec15d133105868b490952a7241c20aec0f312f5041e4cd81d909022a1a079c98f2ace267a069c4e3071503161208a27048902fe9b392a480df0af4529406b865a0cfc187815c805700ac05f87d300d602fc01580f300de0dcc067806f00d600ac1cc8adf06ea04ac50f406b817e01bc01580cf06e609141cc8ceb00d64afc18d8c6a80d701bc675836300560e641b981630042031401e806b019e23d447b866128d212ac1f28f84818b034c06240f3a5961ae2069c37300dd0316037802b073201ac73880bf2202031487d8adf025503167eb837521fe138c873803d00ea0dcc02990fb20ce3c3436e86df24aa1a640bd8bb105320b5486340bf80de0e6c015406f83c6041c07980bf2596075c0f18107005603cc05f80c52952196c1cf80d3020e4b2c194837700de01ac01581612382474483c81e50492427c269890d13ad05865749043080e4102069c10700560e7c96580d300d60c648ea901f1d46474c27195712ae6058484f84d323510c661cf92cb01a62ba48228e5d2086138401a83610e5a1adc04d94d102c2) (q (ReplayFast.packedGroup 6 0x22fc2b0801507ba0fb430682750172172c040851d0ba5061621d84230b9600842788515047a14fc26c83dd07da0bdc0af94070cc2061425193c504d24a5422d845303e6239c3da875c83e7172c0f987b5289a17d43d2879f0eb21c042088ae9052907ce0f98ae900a507ce707901f1d46476427680db2ae106160e9843b0b96008413a818512d207cc47b4185808a061498988b90a5d07ce2e5896903e50bde010823d0a7e13641f68115008a0bdc11786c50052108422388e285ef04542e582f691ef538ca11819d0f6a1ea47f141f3a9c6091ca1181790f521ed47dd902b03e6373a17bc2750ca10ba629d82e904de0bda375c26f0dd523d6a65870891e723cc21d47fd8b8a170c59a41e186fa0dec2b8869309e210ec16c82110a4a0b4c0f083310bca1ff45ee48f3a0fe0b4a306c39f090a18341f495d1088123c66408ae3119f102c4674273813a532c0468272907f18bc31a883e91db38bc2028e2691cf435488182911fad23964828dd9094923867b588cf95d23b62455c9ef13f50956a6b859b04aa22aa1e2c92112f2559c4a740bf97ba02fc1e2445d99fa1172465c77b07da09d245fc6d507da22de06382568e470944391489b83a614ba07bcf891ebe3bdc7728f0b1eee140c270824901ed22665458a8308da27ea449c97308c6259a3ded0fd1d5e036c71141fd894a109c6e84157846e08ec169815703fa07543de488d83aa11fc3de487d997e045467692d70b71023e11b823b08fe0e7c1919393018e023a438cac101b6205a434c1d508fe50ba431c1150e2258ec25247118e220a6a044c1d50111215e08a8650811311fc0c492e70111210e1f68014906f00c46cf40b185b2553410d40a5814a02c4014482b8542535a23dc47b0b99208e5fb94e090272ba486d475d9fc62ba487242a78c4e0a9c3ae42ef85f60bbc2e941e183c210ea375c6eb0c5120360fb821a9017241c59e885105a5201612b81ab0362202a0c2c1ab03460612320cd030c81200e10d82d882af15bc19182d3247a07f40ff80150c264e4c0ab42e983520ba415b47ff84b21b5412b866f0cd2031c08089228ff725a408b86c902020ada320c6d504ae06c432080c685b70b6c91c42fb941a284c17d42f189d60bc23dac33b0b7e5132064c0c90f691fd619b94c302f11ea63d48ae90fe91c6635c841c82f31c64894417382f205cc0dc4713820e2ba403e450588762f0c3898bdc83b714149a1402b83b610d401547f5a012449c14491ac8c531b2415b45b38c123302178c0790621065e80c8ae9235905260cb814905e2103431442f1829223ec8f242ef99662ab4177419799d2065c8f583fd243d0bbe17882ef0b66564a3f3c6670cde1172389c71315591f4e0c592e729851f1e82a8ae923c91c4e65992a4888b1c4c22247a9850a0a443d3cae922711e766e782871b7901f67af8ee31dea3d7403e8f5a8ec31d843bfcec515d23d1a3b0c28515d23c723afd2950ca11d4e01a8e5c8e3322dcab24713917e416c14291548e171c2c389828719a51c4e8a8828520a91c2e8dd912b0512404235cc6670cde19c422e46298806476a308c88d0ca1167e19d830d11dd1166314854e867b3e9c7c984051ecd0bae3088458855f11bc4fb416181b649ba09fc56b0b2a15ac09f81610d1a49a44328240827f1ae410b81d90d7214540b0868d11661f4409f8423275a167c08a870b05f208d417583a109623b0c0dd8ae91e020abc19e470b814e0584346928b0b2e08fcb2e946d289e37c21fbc3f70b2d1afe2bd85968d730d340b0461f949e0af44cc459f814e02cc3ce4559ab2e469c30f91a082c315640b0859f043a07622cfc5590d1e08740b08bed0b3d156629585588cc738ec06e8f0a8ab3198c0b081d90a46163c278858d1166008495481a10ab201ba331c52b027e05840378e8d087516064988915126e160449441618ad605842ca465b92564ef4498433d925624d484b8926855f45ac0708df882c314ac19e82f90cb60abc459816109760edc22d89c512550586295813f0fa20cf44598021046a02d405380b30876104c36284210f323b0c7808ae902c10bae1758ae91bf245cc322c75310a50cf619e824487ef49a4710429b9dda0a6c48c433d855e0fdc2938523087602cc05380b50fa24d5c45980210d8a10843cc833d074222a4a5584519e66204c7a2433d816a4d5c4598021075a19142bd84d908a2165c118833d254a3f92322c5ab07d21914242465b8b2a2c541bd830f0d1e149c45980210b2e15ec95481a103460164932865b01b303641d8465b9166008405380b300520fb421d4629a4ea0d8229bc6290a6e26f2314c2cb058e2baa29bc2c913c50d6e1b0835b0fd10bae7fb8fbf1ff63eb403e8ff8855f15ac211877f027f04fc2ca41e583ca240a09fc13f069a07641bd813f0d1a12cc29181a109561f449458597083e15e4157820925de005c15983a711990abe34684ab25160e9c1a68399055e41cc8c591792302357429b42af874e22cc15782eb0c5207942a4842f0c8f1c6453143f18a3a0fc2314c935120610bc49746159fd20a0c81545e38bc60a3c1418dbc8bc737d41408dce8b5f447c7fa828922e9162e41d823505e50fde8648e0320e601241fb449d846213621fbd16f233620148c541e5932209844c5413f8256162c0ec94e7033e2c5417c830f1876) (ReplayFast.packedGroup 6 0x379406e8e7483ff28cc21a898682b32cd421a89e881ef0b642b0802301ee008427c821100860e4a07bc02300862794011873701ee15842b88043004213e408b80fd02b20dcc10d81ef012e0fac0f78097022a05dc0b88969004210e4169881103ee07fc153887d09b10566011804309f21584010837f041e0e4a084c07d137e113c48240f780461cdc0ac857100460ea41cd83a50086008408a811702be491c07f818903aa0bbc1b983cd01ee0cec2e2810885df0454021811701fe06240ea896902161df44eb41598ac215c401183a9074a13e439b815884e707e439141f388d21d5a0acc1590436010c01082b9022a0dcc923940d04e60bbc0f942738e2a09cc12e415983de025c0218021022a045c923924b088607541f5815885d30bfc4494159841e0dfa085d10f2212100c88241099bd2446473c8fe301ba23e207bd10321fa100c87c40ef9bd25174881408f82061df2022c4ab100e12b2011c0450046021e10a80048073178400a40238ae2172c02280050046056401c80810cc2501c5ab80450046056401c80810eba15bc084857100e60bec03680711e160e7c1d5808f02164b343da4023808a00140ac8587008a01cc01080150b3a083c2b780ef00720b3c1bc8661280e045421d92cd28de08ec11b839f01ee0ba468c8d1f15c6008c4414039808a0014022808702b200e417d856f00e600842b8807105a6202ca1f86c928b2585a043c045000a00e40ac8081008a0bec0438239016a0e8c08a8a2a810f01140ac8039010e02042b78b7900da19a4039802112d223641ca827301fe1d9432b42fb841e2b12043c04506f2001401c8159010226d43ae807100da083c1d5839f0ade01cc2b8808f021608f4b0b80870f6a10e423f84a915c231a44db408f846e529451540398ae2172c0478045000a083c0f8801f00e201b42b7815900e600842c185890b0e14e4334866f0ae20f7401c83a3011638841f787da80730ebc11c823b016a4e4c17d80391e9909ce334866f07b9023e1bc833d09520114002820f03e215bc0ac80730042160c1d5807100da15c40478272867b0de40228005041e15bc0ac80730042160c077843a80472ba40118eca85d34a5419e4273803e19bc11e825311160b4a0acc04500e600841bc8005041e09cc0ac946f05d2029c1f442e9808a0de41398159000a042410780730ae20ebc1f88341065a20d4a3785610ade008421d82e90d7211342e943f180e600841d7946f047a02341f4c8d908760ba6442884282b309cc0848045000a01c403683ab02b20c6c44d4159808a0de42b8800504e60cb4084807100da083c03982e906820eac2e5802102b210e423983f106790ba601092cd02b109ce022807300420de4002820f0ade158416988110a2600542b885cb021201c403688f304e602d4446427380e6008400a856f0ac22044038806d07d2197425382e904e608e41d1825910c628aa139c273075d0ba611b82e9064509ce11e8273011a16d436482712cfd0fa60398021066220a426a853b0646194219ec817020e3b9c2ee833c82b30e7c2b7843b090a221400a83e902b104260228379000a01c4039802108220454a0393a7291a25a432f8108882301140028071041e15842b7807300420e4a1f5c69308761f9c21043dd8076306ca4681010b710e4e16982ef90221fea175c0c907a10426084843a8143028480f41f3920a26fc03e8889128905660ac82ea83e301c446c8197845622da0a7d0e115d23f7a085c589013a19a42c2823d04e60f343848153019103be03888bf07da08ac46c407380e60012044c4a50b7e01f6a808976808b593c1be814f06f6011403e81d508fe50bc05a93a70ae208f417c82d90422108c28a854b057210e49b585cb0cf2198412c80890eba170c2e289eb164603bc57840899ba212944df88bb0ffa54dc382879f038a1e5c4a495c312ad01f623f80b50ac208dc04493df0456042a022c045046e08ec2b0802106fa15c40a784f1022a065c348830f28de0e7c239807d05aa4d0caf892d5105101f6348832d0b96158401084f104221494515801500fa091c040851d0e2501f619a85cb00fa07cc69685b710e101f62e5923104c61c4c03e86fb28322ba475e86b51a5a304c71b4197846e158427882d305b22044108852507260052022c37d0ae2053c022823d074602cc1d592cd09e20b4c2e5811505b20bbc10888950c82218a022c239029e4b342b0802106fa15c427882d30b96045416c8299102248c402282110a4a005437582fb0ca216dc1388f0303e216d40cb43c5896a0dbc352439386460ba41694343894a551c4df4067ab46019a0cbc7110ffa065a17bc1a3096107c64db8ee715820204024824703e21bb4355806301c20cda0f0c435163d0616213890a829f053c05a814f047608e41be81e125da06141bd41e1829e0df42b881e10166029c2b0823b013a13c41678525002a0bdc21d83dd07da1b1421092350b961d7a17bd469022a172c308414fac9e053a14ac3c512e107ce07080df1b222ba46cb41858a0a0b520a7c37d06f615c40c29343160a142c0db84f12be24bb40f0832d05aa10ec5ee8bc3155a0fac952830f252e0d0c0a781f31b321f4a0f9c021022a01140648392830b00840f0832d0ae20df427882b9059e084429285cb06f610ec0c28237061e0d0418d8115008a)))) (q (q (ReplayFast.packedGroup 6 0xc3c167833f068201a412a829b022a055a14dc3a528dd055e1d2815683af0c6c08a41d3a2ea0a2488f414b9d6e39fc1448e5e817f15c400280be826f4844820828f231502fe157814b09e202fc00a82370042075c1a6813706864bb41bd81d3148a0e6c33b80c111ad04de11b858f0b1a04dc2599081033e069419184d51075075e157814b09e202fc00a823b0a9615ac2b092ed036e4ce414d812b03ad0abe00a814b004208dc05f82af06ee0dc4278823b06860c841a68a45089e076417843218296008400a8237017e0abc2788377036e4bb41a1856106e2108c11d82370a96075c52281d925b60bc20ebc02106360c3c2c084bb00de075c22542af86ee0dc4278855b0a46163c2c6813f07b221dc1e7934f036221b20a5c0050295062644382af1509052e00a814b062a0c8418d80bf0476152c0ec84bb0311052e2b880bf002a08ec0a581d90976245449b8903126a1e8c495414b817e0d3422e80150476074c08a814a88bb152c00a823b017e0c3c1a684230b0212ec0378199105d062649b8929120624d449585bf0c0206220abc0391a5902fe00a80ab0ad6005422e85cb08a600542b583a501ee51bc08a800504760b5405f814b825635740a540bfa8de0e6c00280bf02ae02e222ec31d0c7a03da229c56b004504de34685650eea148c09b40158ae200520a9c01f02a608ca227cb05268500562e5856b00290bb606d8e46854f1ef417682a687d3045ca4683ea875f0a048ae428d851a530c7f242c187d20b020d6c1ad075d01a61e98068889b183c2c540cd819a0f32189c31317e5111e2fc87ac885f01ccb27442783d61f821f8c66f10790f3e0f58576875f067c1e7413d885e04f213ac09d0abd07a621888a083130c2431240ad80621fa201cc8ef28420cea00ac015000a00e457680ac829724544988cf1120502b600a814b03d200e495f818905aa045442580ac83d3052c2b88015000a03dc08a8274829707a41b28039002a00140e98571281a052c14dc0f702563574212893717a624d20f4c039002a078e002837a83a70e941bd418b94fe1184541414b865a074c21340158296045401c818b257e00520c5c14b022a00e40c5828d015a1944167881f13ad062e0a58115002b0054146414b83c60ea414d818b00724ca41b280210e6e045c00c81010296074c0f482d324e20eba0f4c1e903150ebe4eb870a83c7078c01180b501660fba0f1c1e3004606220f1c0230ade15c414d83af0a7a00e4010932925c6492c34981e313ae0fc47f241e38046078a213d2470aea062a1f8d30f28321c6214dc3f1074a008c14d43f187e201c400a841183d20a320f1c03903c50fc61d2803906f50fbe14687791fc90fa61668a1485d337246e7840d1b850a6e9718189822a0a320a5c14b031107a6514811680730fa41d283a903d200e4a3780f705d20a3201cc39b074a008421d8039051a0b5432880bf817e10ea13ac1d9053507a61f4837307520e940f492cd04ea0ba67f3811501fe07540c4427581ee15c4010936905360ad413a429b89760a6c79841e987d2008421d81e900733f9c39b80fd07da00e421041e987d210ec1cd836506e20dcc1d482e903d20fba176c0e101be366a0f4c56f0ac20084167832d047a086c32881e911962e1c9d982ed0dae2cac22e43ef85f60fa2174c3e906e20dcc07b821d074a4da448e839b06ca0ea42b78571004209d415a82e9289607ec0fc8f390976115c2cf833b289a243ca109443058a28221f5c0fd08410fa62b8802307d20fac1f781d9289e0bba1f5c3e907d604544b480b508ea11fc9ef936b2b362bca1f5c3e900460fac1f7d2e302290fae1f483eb0ae21a4c01181631fca0c1408082ef01121ed419982e90b121c5a1f5c02300420ad40c8816285e3430473590871bba433c17890c687d3008c14643dd826636b2143c2871f950e8e26485df025909d613a88a285df401c5749174851b0e8c1778ec5051a3b621d1cf3111023b0a15ac1d9056a26aa1c9c65f0d7109d60c88274860b0c1465d828d051e403a17fcc9f05fe483a1a1d319036e1b5219ec98b148e0b3451e430599760c147fd42ff8bda17bc90b42b5856a4fe4adf94170cce19bc29f852910510bee1b88373043d0bbe145828f1eb10ad69fc81f70456085c15a80710d9106460c884a485d3219cadf4275abda1292082c10504e903060608a7908522672060c427018109961e583cd0cc20bda106c585079507fe07080df1b1d05667c684031f05055e0c788251a5904264fb89fb085627d207bc01505b101a61e583cd00aa083200ac10900460d942b883a507520e6c07b802109f2055c11b8159042a0dc4292801500d20d0c18f4069916e22fc12c80690cc212ac4eb82e882b30d9410d8373063e086c02d82b905a650c4320826482af008c08483a501ee055c0ac8371063d056610d8373063d055e01183a901ee0e949b4810906ca15842b884f902ae08541b8923105a60a641778159284207fa0abc23d0042086c1698863102208ac0f886c92cfe09c446d410985f6008c1b28571074a03dc010854b05fe055c17c82d303ee042217fd36905a607dc43142fb81ee48f405c42e99aba0ba47cb42ef9a963ba46d88b3f1edd099603e84a5137e02246e8867b085e04f4855908323f6071413242018832106c32f957883d307a41009418854f) (ReplayFast.packedGroup 6 0x3e9c2c68e5307523ea476c94e10dc21e44a7485e08b1b3e9c04885f91f52016c2c645f98d623dd2215c39b1f010da628087310d321d2c1b4851708560f5a2f6c5310bda36e42ef8fa71f1a3564a5145ed80663e3406e86f28bcf138c92e8ab68bc30e747c045df9db20dd45748f6a8bbb0a04024434f8e5e1a5402583bb069e0db22ebc1b10566209a2dbc6c50841001e003929c815b00c405645b595d2088a2d1c22301222ba45c9459d8aca19d433285968ab315648b391630c3645922c7d4cf046516162178014887f08ec1fa40ff816a10fa05fc0ff017d129e70482891bd5047608e89c8817b00cc05e44938cce197c24984a6874b0cb42a9884111a62912024cff10b1e00dc01991391d0a01241d4915a8093163c7f8804922b2138c1d2906f0a06146c3c387911fe200cc7428037227201248ac94e90b09163e1d2906f009245642818b831fe1012689e83a520de16746fa80491fe200bc8a6858f2272168c03186a50d4e1a5436f8c2122820e6c1ce915b1e1a3a122d1c59d1bea453407090bc8b3b163c1ba91388b0303843e043a59fe20e948ac84e30b4616d48ad859d217a453406f85808b6b16747f890bd074a45642da913d229a037c62b8e85183a16122dacff1074a456427185a38b4644e22cecff10f4e3fc41d291590b3a16d46fa459d8b6e16741d2915900e60dcc1079151224a17bc4ba45b78b3a16dc6fa8073126516de7f883a522b216d6ac8913c8b3b22cc1d280150b290e9685e859d1d0a167c1d28df48b3b16746fa859f842600122ced0bd1fe244f4025859d22b60ea43d3459d9fe213a43e080e122990f1620a804b0f820f14031458f95d23fc227fc4e309fd12a602584a887d30fa4417458b8d6a4a021d2cff10f4e0e942c5915b01b63fc440c86a90d661d241cd91408b1b03c400a43a58b16456c06d80910b1a44e402d8371074a45448aa8133229a03c4892849b0fe6084425589308b1b3fc4277957102be0454797458b81b63fc401784e91e1a1b8c35a80990b1300243e0458789ce212222cc4e708b116161ce9140815b137405684b908b116061d48e848a333c3455b86df097214622bbc68f05b115be78186e71d7d159645980148ac32fd446c455f802a09122adc5511e290bf627482fc8aaf0b4c3b682d88a7f0864002453d806652b4a7644bd898212f45ec44978d0e13cc31785570b1a1fc424b453b886e07242eb87b68a731a1c94545358cc219bc21c966c804b4e0c012452f886e072466a8138804b001407840138026009408b4513ab020452282c95912b513e627684ef22e9137e0408d068493141c12444d58cc22272259c20f00090a9622082a50b3512a6017928c821f06ac08744a78552081a251c31b048912161d483a70c9511d61d48ad284f312f42608278804f009c819443d8e9e0f7a0acc1591f0d0926124804d0ea9039e21e80e688c3139426e911881d3190c98a80e888bb14cc55d44519a8a0e9c18f43b587fe38420c5c18b13f509462b886730769032e12880ca8337066c7d4444f908a4af2210c3930841112e3ce8285052237d21e7ce251b8a0a246f7439f91aa3b521a1c4ed0f810c86190905d09ca417a190c4e309be137483043119be637341448e3485f748ac144915685df372c71942dba0ae48a4144915282ab1c1c3ec88cc81af055406b428382aa0a0c0e28950821f06c408780c8856b08c411f42af86520dea14dc781271d0a0e0aa80d713790526a468148847750c440f41d1850a3bfa0abc1f7284503deaa5895281af073440d40bf82e2044200ac571002901e667a898080d31af47664039935a26ea00ac5cb002a08ec03480bf00f200e406b839b046e055c07b90cf1cf24bcc84790f71fc643bc58c80330e861ab43728baf0ece37a41ba911881ef03dc43a828f0506010c4f28fca81ef39ac84390c31f9a03dc8624157a11a39cc8878fdb21e643a407bc4ed00660eec16d40d7a1f63f5c7389103218e439c27680330bda48e437186df0d561a645d78de106ea2fac87f4039802a01a403c856b073608ec06b80f7056a0c6c1a68325074a045401c40f78ffa1f2c8c340d7802a01a403c80bf0ad608ec06b82b506360c3c1a6815701ee275c82482af050245320abd211051e410206bd18b040621bc08083a500861cdc08880d72652275a03cc01502ae2b0c034823b046e26d43ae8d0710ea0a3c1418e551f7a3f447e58079299a0c440af835d1b75055e05f80690ad6005411d823702ae074415a834d05361f1c425955a85370a3caad943113ae397c8118fc709d630620e8c0690ad61ff41774157817e01a42b58015047607440ab873b056a0c6c187834d01ef03dc437415785de102c8b540bf802a02fc03482fb0642341c3ae8157084615ac17c85c505362cd2190c157017e01a417d856b0ffa0bbc15ac021056a064214dc5eb0b7a179c4f4853515dd055e0348015069a0c3c18d80bf05f615ac08a843b0332055c192839f2ab6114214acae91e65055e08a886f0f6a238207bc28f01ee0a0c1ae8fea81ef0a3c07b9529052903de165828f0b7e54a448940698b9601a42b580230736005405f823701ee0c6c95f8115074a055caa0829a855f4a9406b429b91ae3e1401c934d1a1d055e03480bf041e08441bf40698b9615ac0118371002a02fc1b9821b03de025c1cd80f70636)) (q (ReplayFast.packedGroup 6 0x12c86141f98b320dc40fc8ffb1ffe36fc7fb8e57009600b44ba806308621aa43a683de83f307e47038e031bfe365462987aa83f3166c8cd917d009607e41a191931772469a2cdc02f09d21f0491c800900961b8c8bb858b1d1116662cd85988b3b012c2c0459b8b363fd47fb950f2009166e57491732ce245a22cccdf90b232ba46df434f80f60d3a2c4c37104460ddc09f4557853622a2258c57106ea12c40788021042213d435d8365048a0c740c6863f0faa1782258c557096218fc12245578ace1622258c3b3016e12c42bf8672896302dc343855e81d31a2423e85a308fa15c4074868906c612ac2e684b10342067c9bc8115114a068c9d0936d004218641b2818d06e616442ab87d5005116462e685ad056626ac08a8f431e8215443c7869929d63cd211ccf351e7217e479b40e988fa1a242d180e882371644572842a81d311f434484ab087203a42d9925a81d34de408a847d26ee067c1b1868909560dcc0d1859927424db403c80210ae251b411c8643190e03a4302859b073a046a2cdc65708560ecc11a825b0b860a3c2cd84a50ef63c0208dc1150cae19e42ce811b02b2037421585c3051224844a7890112d50bde17b88e88b3358cc2cc45b59d8610ac1448f188b470dc4255459d885619a46d9459b9a32063c37f8d1e8b233e5c21584031f1d15d62be838d2839008e0118574892f008c24b42a580460a9223dc02308f50416011810483b7008c0ed4589804620fa0b9c02302e5157e011889e8aa7008c313453f8046166a29ec0230b2101fe011807e8a3b008c28e451180461442262c02309891256011849488cf008c23344438046110a220c023088106e601181b88a1301cc98244db8b8610aa248c2811e55114e1408f1c885b0a3c21543dd87ba3e12203c0231b0e03442ba43c58cce12420cbc00f032d0e96114823e832f007c0cb433390de52840344331859e2c4a197d45126aa07d2112c39d0481088e2be944b09b508761128f55043a3d1c1118f57065e3d2c2988ec506ea214c6d4432f843a3d1c1ce82251eaa08747a38e41065e0dd46d4432f9d8a088c7ab8f0d04463d5c76284e90dc61ad47a6832d81ba162494042259d8a08946d494e1044a088c7ab8da91d8a1b7c34c94ef0972214a13fc5e727823c32112cec5043a3d1c1118f571e9a08941cc83a71e963904a7a878d0e5e09fc60742259e9a3d4c10e8f4706e63d4424d8f4904463d5c76294f329d639043c4839d0e9e17fc7a541538dde4954112409d813a1364119860f02a50b06206842a84ff0eec7a44231804a0052111c77f002a01cc9e1421d95d23b120fcc02f078907be145827f1d81027e0af82c7118a027a0e4c1f9116d070611482310a1106ce367875a828313a4271911681eb13bc7f04039858200e44e6409788522c8a03cc1c124c601e2011c59d01ea0504011809703de06cc3388333065a072410d807306e6107c4df8553085237420e4c59d02820ccc19681a5885e291207ac14101ea22cc29581c881eb008c1ba8141036619940d2867106660cb41b8841f0aa603d4930842c83930ccc01181a506e20e920a0c141293e319a0a0c14118ca2d145e241838392157a0a0c2811809008e0a085a3293e008c28a809703de14fc0118515012e07bc199832d043a04fc9598a448047008c2d187d70abd036622982448047008c0c180910fae00540c18091065e0ccc06c40238d7a008c0a0c5b51809008e5b8832f0666050422d80230ad6515a011cb710282116c19783330446008ca2b4223865a2dc43eb8333148a0504111809703de085c1bb84070aa505060a08b71168a0cc45c48b7d05122eca198c141168a0cc429e8c331afa0a2464c453d865e0cb45c6433182822dc422794a50cda0cbc33a86650ce20ccc19686d91866057c29e8241299634820a0cb710446025c197833325b21ae41988c3317921b7437186ef0d6a05046bb8ba1195e31720a0c32f065a08dc31e8c5d0646057c0a0433184460cc41968401293e52744d58ca68d7b088c5748c388d732bdc5b88182868f14341a34321889e0dc419040c981920f32359ce7701ba4402356c39311811a9e06d80e11d611a4e2ca893280bb012c2838d128017024c02e800a8c1b4c041d9458d89ba18321b7c58d1d99034e2808beb01a61e0c000836e8bf3012c2fc450589ce49f200dc01b0d2506b60d581ac803b11a400e428386be141206bc2830932035a051c07301450c660d5831886b713741ad4693801a0baa12acab311d908f6a6c8254847311f49e841c9848a08e411e401d839210cc00e469180861e620d3c529034d07060de81bf0382242233cce4d0856100c7244669880636ba32bced31db2100c767423980e608e22f6c0052c9d08e611c80f08bc318a416945df890e109a2c6c02f1b5913862c6904509c2407a2c6c4e309de475217ac24505ea0902215c8e10bc216342ef8db91eea012c7c68f1701c23b64017858100c612d43528695085517862c68f751f1a177c6dc8f171db2012c3e2858088570db41dd842a8b1b17b47298fa70b1a36e476c84e306e601cc7ba8f8d1f3a00547d4860d0bc118963c1869524b118361dd94e906d21e3a2f6c58d1b723b643068f8100e63dd400a85ed1f5118361cd860d1f51184603980148c1b3e9c76c94f31ee917e603d802d01ba0d3ca99458d9e2e) (q (ReplayFast.packedGroup 6 0x594a14ec1230bb209ac14e870e8bf311c476d41a38346566a28cc4e90a31179e30885e68bef1a7c3c745e7848a2dc410e43cd82b60f342d585ad021d17762d682190b9d16d6a228114833b3c2c7eb81772206067402190dd081a43f4a52829121a9155627d8bb8833b52340ce4405897a4c620cecf0b0aaa440c87c84050aaa0f8c0ce4405880a43722aac1771e15150658985ca87bb0f7479c44b5822a01ca253cfe1051242ea1edc5cb0bad0eae11c873286db0db4456916f07520eaa1b6cfff07b645bc1b68bc723310f6e8cd836d23320eac1ce91810a622d4c8bc43aba1923a448c580df06da46642c2919b22f253ac1ed87890f0e460435a874f0f220e6404d83df0aa211b48cb436d86da380c456837522dd0db602d88b100c7462c701917900963ffc01790c901c2167403184b509d21a948cd869506d903b6066937a814b13a48b9406b80d62782011c0230342084c0d880a501da1554155c52b0a5200540784129894e36fa052c0a50aaa03f403940a580ae15540f380a5246a01ca011c1290a1a015c10582ab0aaa06c40d08541004605dc80380430b5e3f94a52840d075515062aa807282531554094807302ef166408a41298a1a001402b820b055604a42aa81b103423f9407285b5250e529401181150756010c0af85af09f210343dc95711d3105c60b881770371136e01b8836896f136c25243f1852210aa1ebc28f0bb90e6e21a944c870b0fc491d4295a89623d2132c61b2369078e7598033242e1d9c36f86990bce486208ec52b00090336066852b256e1a3c0ec88b1019a4adc295868f023a07648c58005289645e40f1839d2301078e70190c901c214ac45983bb12590476066852b000a4adc3478565116635742128e031d22466c8c5858b1ffd033629592b70d1e1a3432f857f116604740f18365019a005c2a040cd800a008491d80cc83c74adc08e868d0cbe15fc459802127e60104af5411d8a56078a066c3bf03b212ea039cf39052a3ccc1c28e3f00e60e7479b4073852a3ccc03984f5070a38fc020838307363cfc1d483711e863cf424d8f350776033408e870d04ca186c21594ab07f63cea132c9cf086a2c3a066d677019a51641e58265004200a43b283ed13ad0e6e14a8f33070a0e9c71f40739e020a540398f32870b0a54799838500e63c021c2c3851b4e0a541ba8f32870b3b0c78082951e660e142748f4307363cdc25b83bb1e690e1678082951e661f0c79b839b0b163d0a14ac35f052a3b0a1acc6390a2108e6298874d0e7e1e441eb838508be1532039c2391b4e3ce47a0837300e63cd479e8359002a3d0a1acd4eb0b1a1e2479b874f07320e7479f8e3f09362fba11cc2391e72038402d8359043e1a4a11cc3a9073608e471f45f381c2349a2f8c5cb0bb7513c08a842a8baf171421545c9a94a55ba143c291050d17062b292688b4b00d401880371b21168e6cf859b885a369a2c5c0dd09d253b43e086e30012162a2c9d3890b2500e61ea80388b3351142e545938572213c0ec458fa426187490a45838572213c29581d88a9f18c431b844086db0db41dd839b2301049e09389308a7b3564a744483808616b43bc84831695125e9a084f30d0e125c35f450f98be020226cc24504820c540c08cae8893186c31091ac87ef00bc6d542ed8d4e1aca164c66301c20bb2156c7390e661b9439f8746854b48f4401426d803e09b411942598c9a53aa10cc42f0c7a1b440278ace83d70e3c0ad41db8656392205dd44d059203da027c317288a16b413d831d046a09dc09480192aee07ac0ed84fb073a03a4027848f0eca02ec0ee853c83b716b413d831d046a007c31f8cc304ee4a9497f86390c660eb41fb81db091e0a9415682590432291422441db8b5a09ec11a831d0c7e0eb4661801f04ee04a400c92a525fe19bc710934d03b602042244219a7c608620a6c8b3004215ea05dc2470176160a007c00f0299076e16c8bad27f907463178635092e076a06ac5ad03a101de03b80d4891f18e43198440891b3afc01b8f0483a33c0c0e88ebe8917109c45a4489849e163a238c0b9054221d21f3c55304150eae8d190010512448a1d1c57f0746143c09f425b800a04fa118c2a1112d07b62eb825b068d03e6279851109b101de07c8076830f07543cc40f996e203e457485f6823311dc0a881d5030d03e603b85f30b4a08c424584890c5a0eac3118b750e6a1ccc34e87690e7e07b42ed83990c0603e40af8c2b08e103e6021848b091a1a443bc81190b9217ec07c83e687570dc41ba85930c56153c39a87330ed21cfc0f685db0732180c1d5815f0d220fec2e443ab8462122c244847107f618643ee85c884630eac2e085f30462123c2e48b9900ed123e20283a70c5908c630182310be2170430d84e5075617cc206862d073a1bc42ed43ab8b8208c42f883ab0c0617dc03b85a50b361724206862d091e10242c9448f891e0dc4a478623104618aa1d5c5c1046217c42cd85c90bee0eac2cc85da8757123c1d54599851216622cdc4050c5a166c2ed84030732180a2cdc4050c5a123c607873d0e620ffc2c983710c462dd42d243ab89ca1b6a118c3ab046116665dd85fa875717041d583a90c5a10343014127824e29922a7c48f091a572a0fcc5310776153c3c687950e5e1b9492b923881e303c425d81f9219a37747e684e90f82) (ReplayFast.packedGroup 6 0xacc1949445051a1a1c13e814303320fcc94c844f10ea168c4378581020d005e9bd800d25de0acc0f3850d04ea1b4c00b8475015e1a1c522811e802f15c49bd801705ea09042a1824b09010ace10882d8851b4c6413ac27504220a3414fc31d05b109d6294827509820a3415e94c3053e008c27a84f1294a321c98a83b7056608d41ec42bd80e60a7e146831d098212fc0f381a703b10a362948275288a130414684bd10ad09d621784f11282079c25f84c1034e4dec18b800d25de09142868275062609f452282d9023d09d6305831704e90a5e2c1802285270c5c9e54015885e0054251426d9d66203c72e42698a2217320fac61907b507ce1648da2823f198405385710cbe22d4010811f0796512c175838f020209b411f821910e9047e32f86870d12029c3459445033a23bc07b88b501760c1c85f82190ef221d202fc61f10660f544c982bd1499002e2f6893313360714005805f14a20b14049405f801617144cd85ed1266071408f805f14ce19fca2882c70e3a1c0c149826901260b64a9b927314ed04e616385c528a21c7438182970e361e5c38f86cd0cfe11bc1b3829f02d5017e02f800b0b8a266c30c85ed1266071404985cb0cf654dc2158a770b9217b44cd800b0b8a18642e58933038a024c33d953714ee10d408f805f087246ea08fc05f00160c3418189f910d2296a02fc00b0b8a266c2f68933038a2a04aa9801d0cfa1dc40f986c30f42024caae952f03ea17d42ea805f0fd1002e5449445022a266c0058a67058e0b64039400b9512511408a899b0126557403982b9151251144fc8493150211acaa9899b0bda24cc0e2885910aa1a043dd852f279e04e408f805f01ba002c2b88795022a15447c5429f853e17f455b4493a59a0c74239c15f0be111a66228a1688832a54130894c881f1b4c34592a087ef512c68740eba7f603ac9fc434b903a4fe216bc52b0b1215dc934426f8aca08fc5fa8245070e22cc010852b05b20b54347834b0f0a067cb2e82d70c9d08ce267826f046508c62e580d5916600842b486870a46200411f80d50afe08b407c40d587ee15a44008515116651140108557048a0e9c06a845b0b761e0434382b90a56124c194823108820dec2fd8423024e599404985f5263a1eea1fbc569048a200429385230d0e14ac1fb824b0d7617ec16c43f791660084223857f01f10f1629582d885a32c6c16843878a5654fc16c40d5a88a22cc010811501aa125a0f1c1e3209105c62748ad0825f275c1b640a982e24a62051c12f2c16028c054420384061884a9041f1896607c20a9c5332946054c3c642d784de0ad43114287842214a442842838422178212ad21120820a448d9424d84aa0b5a047c01f011d088e18d835483a708fc0be8240839300c401b8dba836b0a1c9204161805a05820d9c52b044506b6274927a831719741e24169801a07220b3c2830bfd051601b83f68037006400d4121807e06b204fc0e9098502561eb81d2807352f401c81b48127027c2f8809501264e9c541409f81262a0c9b68095950e024c5418095275a27ea04ac15f116624d40498a8327b2152404f809381262a2c04a8a5d0c0209344fd814502cd025612684990126226454589fb024202545348a87116624d42a481b302d229fa04ac30f085e2a1c9e3819f0d1e217400a8563012a1e149ab857b05e616b419b813b8c5e2792090c24d0c65024e543824d13f62674049865514d1024e24c812b0d0e15a404a824d0932103c0c5831d162a0ae430c8092812b22cc49a83d524d229c2049c99d049a27ec45989350386217c42d849f16420e1c3b8811f0242024c04a86c30d3604ec3c8811501b6156a207c5690c1211e499343e18d1e1702126c24d150d0d5605a8182849b09340ce89d1116624d42a4856b032a0934a228a8b26ae16544a180cd14ba108c2b6424da88a2a2c24c83e1126a0f545438a71032a274400a8a6908d209342a485950b120332126c24d06a90f864598a86832b274416c41398ee21dbc36192ad027206540b2438788d6551204fc09f15050d561aa93ad013d0d56541930d133909361268309151509361269445060e27ea126c687150622cc49a935d07aa170453841b3828e1a14459893506160d520b4ca83116624d40b48a8b06164d741ea8a710afa2c020b4c8b3126a159c23c8609115215d417c84a114e1027e4fd88b310ba1a3404f845b08de11949d784ab151629fc0cf856701d2050c4b083870b5610e431192f711ba0df204fc9fb133a05a40a38a7f08e651bc53485f108e622cc2b3834901d20edc17c8091013d05a64fd899d0d1a22cc49a81bf0c6a29fc23993af095651bc0cf842314d209345458567069203a40a18961076e0be42dd83e1012205a40d9840e8c6b27ec4598935037e18d4545856701d211f426183ad01220e0c0b286c70ec6511ca368a5c8c6b18642f84633950e15fc32985f08bbf4a6431785de849b4ee418593db049918c627684e9243118965c192e1077618921dac28f1dad0b5e70983b51c31039607283d705ae3f8a317c585007e010c316c245294a0eda315c3b713120ec2313c36306f1188e29188908c430f5c10146118c2200dc0198ea28c231d4c80f40c9acee008406445a58b4a2f3c6e1802d1cb5183e08a94451679181676980331c99180e1cc8eca8bff256476345fb8cc2))))) (q (q (q (ReplayFast.packedGroup 6 0xdd45ce804506da00946ae89030596024a022c05102122e74a528737004a00840888237008a053408a860f12d259520a6c3710e6e010c0a687d12b9a10644eb414d833a29141018c3b0ef101161b88043008a065c3be83e482231614120410986ea085c028c371008616140428375033a014482086310e8a1de4944815f1a9655c475640518212067439b808506ea593c010852b00860dc427a80bf0a4a5294028814d02224afc10081fc822300844eb88e5011e0d04a038110829b16143ff944b046a1832084c4f503a202142c2873706e210640849357029a04ec2dc414d89ea0dc40e88737083204242c2814d108d042604281b705b20c3c18e831b257e530c5448a8114b61d14ab3810883a3161428587d10a5906ee119849d04f5017626982b08007017400181b3a72a002a001c05d036606dc2178003033a2a1c0dd837b0106476452285850b7e2a2418e83130fe906ce0e881b3010a16143c2960713a201742ed41d18366017416c41b3836606ee02e800483670dec8b5808303ce476202ed38900b902862c2856080bb01740ce8003085e26fc03e8f5e80bb01748e080a122d6085480f91d509c24b843c58f5f0dca18ec5b88ea28143407c1478f5f0a26476202ec58523ae4704707804b033a407c274805d01b61f0202ec58523ae407c274819d1c1e00bc91c86e30d561b7492a837d23823a8c0508235213e017483c821103a245aa050d01f06fa46a4145916b010a0a448ec40038142407c12391c10b0a475c274800322d606cc259821520f256248ea41b3a382383c1be8c2304221b74ac390788007407c001828b2351000e80f858523ae13a405081bb048e47040ce8235213e14cc26881b31c1e07a410990790a0e013412480030d4507a62c291d7046a427c29994a323a906ce15c901f00b6087c1bd8f5f01064a241eb40a1a03e02848b5800506fa06cc1bd41e7851e407a050c2d9048e470480f80051c1e16148eb84e918461b7492a8c7b0dbe1a64a7593b328a647540429079263253dc05041bba03e3a8c30881bb0b0a475c12391c11e1a1b7437192550d5631ec83c81e70422083c8ea84ff1c1d079e8e0819d000a324c70741bba03e067475191c103ce383c02580db03761f020f3c005203e45ac3088ea32382079c8ea84e11935079e0ce8247085e06ec91c86dd0dc2495437c8c7b20f2084c0fb8e0f01b6510413141bb89d206ea0e8cbaf036647420ddc58523ad06ce041828f23b1068e25581a3095906ae25584ad0cbe58c206bc8cf1d8d01f608a89690c5e01f40dd80d7080e11fc0e8407d822a511403e84a50cf606cc1629537128a2f746e84079948a07d403e944508d201e425280812982064425b85c300e6161416981eb03560a4c48281e703d107aea22807908d20c0410e848f0bca3744092953700ee5a820f3c585120a59d423593cf1f4202b43ab41d1a88a01f40fa80b512d216141d9838f2ca906ce317948c8357110456441a985023cb20c2c585191905765b88182821f21d494480e480bf1f444598b15069a213c347800524d235a4589830f00be057408a83dc81f3061448840b7885210d44b240b38a560214041813f019a0d1a051c7811151021604180a3010a166427986bb022a230a057c4cf03d5028e042808309e64f8c2e5818d0b561c344b189d705a610740d092c6810b021418e85ca810b13cc2ee82d305b2084404280a7015e02cc01086290cbe19bc2af408585b2084404382d309e617742cc92d9022a1614b2884f30b9612c41288545088e065c4088628810705dc07c810f09e6028c0108085010602dc2d684cf2b1e0b4c2e5828703424dda087c08509e6028c0108083016e133ca2c8377293a0dc408740f989e6028c0108085010602dc267945906ee52741b880f92b1e043e2a285b7087503e627980a30042021404180b70b5a5164a258377293a0dc42a2810f09ee0f444d584de816f07ac0d34083a7c6020c05a80b3014e02dc04280a3004216b42d3828309ee26ac25a408381060dc42c283b725b2090a05bc0830b0a172c18e823e8117513403582cb00e5020e2e580830116021429584f30c6e11ea041c08b293a0dc42c280a3004213cc05b83b1010602cc11685b70b9611f421d40b781161574980408b86ee52741b880850b0a028c01084f304620edc1d684cf0b5216b404182350ea20e5c22a80b3035206acaef808a810b02dc2c2852306e20ddc051802127c6133c2d6808507461f9407c408583a2079c0d993e30b5a0dc404283ad076e08d41c3875083cf4f8c26785ad06e202141bb81d1075a0edc0f681e7071a0a542be83190899079e11a81e70ea107b6a3782d883a34b6413740858146008427985cb03a207b49b6868908fa0eb41db808504fa4a9caf881b7144a142c247824a84fb028c01081d106ee1f4424a86230b2e16b416c83a283db028c01081d103da142c3e892a683db028c01081d106ee02dc24a86230b5616b40f68b2d05a909d6522819c84970d2434482f7072d07b6264813f07461f440f642318a4a2052051c5cb274213cc2e693dd0876135c2d583ed0842068405141e7827e4ac411a8230828716446fc837106da050c70280730e6e0fec70041438b2237e40a192d91bed050e039811f890637ac1428dbe814b13bc0524047898e090200bc571002e4dec00c804725de) (ReplayFast.packedGroup 6 0x4b8476441bb885e09d2010c0210375022e217808a815f0084057407d885e01f203cc42f00f10c6621794c0807310bc01c408f8042023a044c42f01110c4e010840e81d7008407540bb885e02ea186c02107990c0e010862285fb10bc25b42f7885e0e6a17ac02107090aae21782aa824f10bc093418b8042062a0d3c021034d0bae0108850859300842db42c5804218a207bc42f01ed0646217819080d710bc03542c180420e4a0fec42f03f9079621781e4857b0084309415b8042056a05bc42f016d0ace2178424856310bc19d42af80421df214dc42f11dd0a4e01088de851b008422b428780422042141c42f11d509f6010839484f710bc4aa426d885e26fa132c42f1209098e010923a84b710bc2524251885e5132125c0210da5092601086c881a310bc06841dd885e0772121c42f121d00a60108028846f10bc4974233885e2492118c42f122908be217892a845710bc4944215885e245a101c42f12710806217893a83df10bc1df41ed885e25ba0f5c42f120507a6217893e83cf10bc49b41a9885e247a0c4c42f12e9061e217897682ff10bc49e4021885e0082097cc3d1fa9043e0878162825b0be4b1b40f9887604ba04bca39012e27aa05bc0b701f103567a181a91dad017e0ae821c809f03549ca401780be013c00b80d5863a2c4c96680d4809f017c295800500be013c04183a706f5005e02f852b009e0e9c9da8017078a14ac12d405fac32013e343856b25164e242b586871166008414d8649250a05fc02793950a46020c3e8870d068e04b4095836d00be26ca0bfc0852729058621493468147445c88c861b222101a67ef8fab18123f42033c0a327aa0e9c034901100ce0174807901302c2126c1ef874b0f1e0e74a74900c82c3179c6e0900f01c23f3a033c06720260e9c80785e71b8239641cc900d0fd605847e740678a9609140349011201e126c2f38dc1073a1fac2049019010a3fcc7e7813301c2019a034c5e71b8201a472c900f07520e9c1ce901720260dc402e84dd201a402c3f580ff87562da2034c0690147161480b406981224f5202ec5e700ba16148df405d80ba152c705901510a60914298839d2361017680a8ae92355011e06682ae804b01740348047004a0cda034d3950ad64e1c1ba8047004a22cc042806880bb000c5748ecd008f00942b5824500ba000c2b5804715d2411a023c05d0006139c023817f0742028c28287930f2a1cac3728bc901fe07a400140ff8ad64e1c28440a395d240da023c05d0006011c453405d9166011c01293950ad64e1c010835f06ea0dc403083a7241a573405190432426388c542809323ea13a421b84a8808f00949ca856b270e22cc010845b008e01740018371014657340c34069962a0dc40ce80cd00d101769ca80ff00ba0214160405d80ba0094023845b272a15ac9c3808326ae57344548187816a062207fc04708b600949ca856b270e22cc07f8b15030e020c0ce93572b9a03344548127016a221a0c3c05d01ff116c2b58025272a02143259387008e02d401f840d080206249058187275d01760128304808f15ac1228025a72a011c07f802503ce410c824840d00b9079e9ca80ff004a2ba402e40ff81fe2ba40f341e98f36371207fc0451d9a4e542b5800306ea01141b78235073a3e2c2748b4701fd01769ca856b00060dd4022836f008e3e1c7668f8b0a4210aa023c05d008e0e9c0f1405d808e4e542b581b7004a2ba401986310006011491c8f8b0dc21e4493e83991eed011e9ca856b270e3b34022835f03ce011c0128b1107620174a6582e705b2080a0f3cecd008a15ac82380b3046a3f1429985871b89078e574800281ff49f40d690a4816704749ca40478afe15aca2988b3272a14ac023837106ea4f6412280cd0fa221ac17c82b9083e275c6ae865a808f15ac29c856b008e09041159453289603fc062406987ba0792012c4f30ad609140f185dd010a14ac04180cd0ad61f440598347004a01a20f1c56b048a0dd4a9641d18b0a0eda0dbce5d15d206dc72341c789f617720dbcea3008a3a741f18e7d050a39720c6c5010a0641da0c2c7ef205906066fd83bb1bf905c610e81ef00e5055687694b920d505362768170826f0554120822f16b101de180807681af035c7684113881210aa088c1c708660f02084c1130f320fac21d40a989ba497417e40618152000c0228585021230ac0308265237104268db904700c213ec30c85cf0b5a0a148a540a9800601140c240618f9a163a02bc06100121a5a022c003008a02a40bb811502fa0f8c2598057021238948fb904909fe485a084c585079e09b4088902d208a04248234111851245248a5913b02131ac40ce40a980060114009805707c6080c27d818d06e6010c2e580e907d1004e0018013015213ec2ee914500260db414090408153000c009813680af042402b80550151042600983712082042404283f90e810426009837106da410427a81090bba2342084c371051e4842076c50d01da14b2009c0130e6e108c08a811112c60c6c16940138026010c08481168223060499441098202080a028c043078d004e39b84fb0086108c08a94a50c1e004c4b493290d5a275a022c003008a009408a80b50b0a05dc0f1404580061cdc1f194a5008a40fc2019042808b1cdc0228289228501162018289228d009602883710212)) (q (ReplayFast.packedGroup 6 0x20ca0684b4809b45d4002834d218202cc02685c304b501367fa84f9042641c41239169009a141c351803300e63a1c05a835d0b5d034e1ab8c290655032e00491711fea16148b9827f1d0e025e05a84b480570b041314009811e032c1b980d3001200ac1ce802b000a0db41ba806d0732025c8018ff729d61e243c386b50e9e1e4408f409786ea025c74a8e891d2653ac0a18786812f09fc09e402b86ea00ac1b680971ff2460c13f8e8a812f04dc55e90030a7a3fda015c375272a00acaa1836c80570e9c05992bf06da0dd42c2932916d612b40cf867706c6025c09482350bce156401585c71b061132094c677257e0db462081fd02524312004c08f000a023c065800906ea04b40b4918304fe3a2c9ca836d13ce0e9caa0867703c105a604780cb073a04b41b6839900da04f428f827f0f0e3a4c0a1c791035a399c04683fb00e609f4747413d86ea3a548cf849b0f56432a096c0091ff20dd4801851f0f0e1e443c4874f0d6a0e7408fc3751cae15449ca8fcd01be060c1ef809b025a090a004c36d06ea14c408f900309ba0e0c4108ff70a020da428b873d0f060e2434a800906a504de74a858d1d1104a6865858d2185047e08b84e924fa13a41ba878d0f2a1cbc372923924ae0eec8bd41178bee53a2069c37306da0dd48c68ffb09ba01cc0229177022e034c2098415060a2dcc8c4411785fe039e27d86bb225d032e047858506ea46940659185200a45f428085a1073a3a5a065c08f0b0a0dd48d2918f200a138c8be85010c49023e6ff812b1b7e16446fc808f09ea039c09b859b0086045c08082e7298650cc267811f011a532c0658292823f023c09e8d950b0a047c70482e31c0e13940948dfc827b039c11a813681cf047c70285911bf216147038dd51b7e13a409e8d9500e60e746fe812b011e382439b82e301ce380209ecdbf0b0a381c6ea8533156d04de09b8e0900be0a446df4137811e04ae10f81b2823f01cc08f94a500bd047e2c88df9023e01cc2c88df90086279408b412983022f4203cc07904d9049e2c28312824b00940dd408f810a050a008c011011d02be25f80ae803300640b440818102008204ec2ab043d007e00f809c82430afc14e41178bc604a2082c241020a04da084c42d1d8d03ce317811680ef019c804406f95d23d9a010c1b30016008403b826e8043002c2b5859500ee002c58a856b00de0ad41228bf5047e03cc0df85230a4e02740c581091fca00844d992ef000a1564646813e8213360c179812102e101be03b800b0ad608fc5fa965d00de0494130807700162c5400d8a6102122d7c1ea8126824b01dc0498125066a4b3458a8c3b02de04f2092c1a5025603cc0df8093045e01dc092808329fd04960d280f302d604940df822f01261e8c0f2416b834a024c0b581e481e715ac03b80f282d7164c1b684370cb2049a095c09302d604ac03b9395045e4b3461d816f950208c4644899a82d704ac09ec1e7162608ba095c335272a0692079c017048901be049806f148603cc005804f13a2262c5248c8913d903ce0378a4304660694079810880df08cc0498077259a069451e856b0d06072c2ca898b067a145401280e10f7e01bc0ba40f387aa006c51f406f8d1a15ac037409f822a07d203bc00b00ee027c0929445062a03ca092c9ed13e6098411840f38126027c0df85bf03ca0be419181bd0c024eb44e08126813f15ac03b809305f2013c4e8830f115627f44bd89f10b7e0b2c300809f01e627dc2ca807f257d03ce04989fd0b7e270204fc9d104620714049804f13fa19ec1a6819913ee27d429d80e1027901de04982f9025605cc04f804f069a0c3c0b780770b7e03cc33d8999118e0b2ca64819914e903ce04985bf02de1a04644846d03d6263c07980df082d01de049899f03ce21cc52f82e500ee2954092819914f5027e095815f02d6027c2f8416b812604ac17c81270d0210c4235931b2b2a1dbc11792ad02d6037c012417382e60b6204fc017013d06fe5358a4904c2079a0deca571476098411541758c8e08da0b9c12b009e11ca0b7c1bd037e07aa095c15f034a0c742f8411da8960a0a082c10504a614fa084c025034903b60bc8bd5066d018e0e9811480ab4e5401cc063007215ac02a80728073018c1b88377027e10e42b585270a4614ac00d803924e62f74a0c85790b2e1a3c0ec4039804a15ac10394530071018e2b580630d1a01be29a859680c714aca18806f023a14ac0668205027e04ac031401ba72a14ac00d83e105b1006e2b5857d0f0a042400d95cd0a4e15f407689d7138e0dac28e80af060503b6084852b03b20db200dc01b0732337200dc5270a5604242be801b000a14ac076813e821315ac16b939480ff020c29582d9009e27442ed40558a56042416c837706e204fc0b780550fa201fa02ac37102de14ac1bb813f0a46223c21c817500aa05cc1db416f8a560ddc1b8813f0a4605bc3469299251608220b7c37102de14ac1bb813f0a464a640bac3710c56082a0b7c52b06ee0dc409f8523007e05bc32f86612532082410593f3091505be295837706e204fc945929926f504261b8816f076e05bca3780b5007e1f44084416f96e252940c1407f807e1434295817502de0a5c1f3807f0aa6122a0b9c29702e50d1ea7093c10151051626d81451d8d0cee6d984ff1ee10ca6641882a84eb) (q (ReplayFast.packedGroup 6 0x4be00b8a9c8217005c0f64103802e2a9a07dc017031103d600b818681cb005c0bf40d3802e2a52066c0171541032600b8a028183005c4ee40af802e2a3a052c0171551028e00b8b348133005c54f407f90263f4a004c0a5001202bc03f8fdf00963c4a03fc0a5001201fc6dd804b1b4501fe052819d0012161400d807f073a118405180991fa6012c78340a39faa012c78440998a622da43e4854c80ff0e9c1ce819d0b0a006c23080a3013201fc2e292f321ee03fc88a40af86e6029200fc0c9015e512c106801e814b0e9c5b8831e8013043c05985730256161400d80a50c4e03041d9809300da0024015cf1304fe38ea004c017033a0d7c02d8009007a00ac12892bf281a1f3c3bc81aa805700f40578391034600ac13e89d70215030605985730b0a0e640668017016604ac0ce8573007a0d7c02d80090c4e0e640608251281a0452066c01b1e26045c78440c182b61f7ca2c8325099626aa059c3730255029609583731fbe04ac01e8fcd1fc617ac7ed80a508123f72052c0171fa63f8c0ce8ebf07fe3f641cc81031faa03241dd8b0a813337a430d8de480ff43bc30d90ea80f7005c20240659efe3bac7b986e91df5015600b95028017005c005404fa38a13741dc94eb0f061e2c34a86e524b248e4812401189d2152c1d68011009e0dd4903927d0f1a1e5439786e52472495c1dd91fc809f152c1d684e9009e16740fc8e1e809f386c2748c2301c21b8437c879104ce0e7400b80b524fa49ec2a881a9214e0c2c11a91ae80230044027839d00aa386c27e91f080ab13fc62b8c1d1c3d013e153804f2b2253cc6cd404f84fe3aa2008c017007a0044005858506e601b402a80b5022a013a02ac27f04823aa475c8c57183a18147558e81011a109a01fc50f06b1004600b8515007e0dfc005858504fe013c3ea88d90022045499480b513aa3ad2027c27f1f2e3dc4726858d073a3dea01fc37302ee0cea016c373005a416c0bb8ed2805b16ec6e48585064200fc0168ed316e2398201fc3712086415c3d99030806300c42c283710c5900c62c2803106e2300c1d6403180ca08d401883710b0a020c22783a100fe00fc02790612052103482c404f95d201ea01fc08307420dc4227803f00aa2ba4224804e80ab0dc404185510f261cac02f8c010522015201fc0170c96113c04c87930e5600fc6e1813d01c2061a04cc55101321b0437b90188133404c30e905a80ff0dc4041800300fe4124206904280ff0dc40f1407b9c2e16748e340658b0a018a02ace190b3a4722027ce150b3a471201fc79b05d100c602a803f0b0a006c0ce83710106019411a89e5009e36ec7f18fd11fa63ef401892c10a661c94a42872f0c363f741d0812e80cb01542c2837101060194025816280cb006c6dd8fe31fa203e401883510a623f541d0840d1fb901562c2801b033a0dc401985a51b763f4472a80dd25821cb435b949b0135013e072804b80960dcc5b880870b0a006c5748e6f21c253cc86d404b8b0a2dc40194047836a089c01cc285009100ce01985bb052200e468d8e6d07c65294737840d1ce900e601982890036011c01c83e304fe42e2023c371007300cc14885bb003613a40ce8f0d0dc61ad4395803918a253c40af85df10fd00e66ef805f081a52946f24033803613a401981771bd200e4872819d0f361cb435b949b18a100e61b8827f223100ce0bb8e7880373c5400d81772235006e00d8de71e2a00ec01c4025a1da006c6f3910d004a438c023911b1fc2012c1cc83a7033a43d473b83bb006601ec14790cd09660ab40aa404ba21a011c88d84092225011e8868047220e012c1fd91128097011c883801b1bce00948718f1521da3f840ef8399074e120c87a8e77217600cc03d80fb01a641ac25982812199011e01290e30e6e3c52012c01b1bce3c54a4783fd220d006e0128e7700363f840a0911729c21b8c35a832d033900965b88f14803743b4012801a807327942534025a1da067401283a7073239dc17690f5005a0d3c03d86af0131009678a8371221a010c8898039281a1e640124039802e067478a8371221a00e402380a50812446a023c4f502060dc402180c9071a0e3ca2c802b19d900e6886802587f6441a00dc04b21c6006c88d84eb2a123f8478a84a70522040486b928705d9006e025808501064334886813301ea019200bd3950036013c2e5801b271254fc0108025002e0b5403f92bf022a50c44e9401780364e24a9e85792a7e008401280170ad634c4243887480374e2416c8039018201542b5801700364e249ec80b310ca008409f804701060bc2060d38903b100e69c48371007207649c480c106d90096012801b27124eb40a1939513a2033402a4143a712065209ec077205618748144137885a0ed4830412d8dea3202023c047070104a6225805e802f02d40949395002e01fc9c4953f0042021408a845082534e541e2801681f33f847e7861d1fc5033615988bd07aa21ea02ac03901f1005e02a80170b96033401f89e501c9033600b85cb10ea01569c48021272a033402a938927b2008202ac0550875047e13f91c681e7087c14140a580d60bdc042808306da01ac1658250812f0044079404d811e0024065804d012e02942cf80050d96020caa0836c814b45d42c28e871fea0294a7686e10f2245cc2e28550809b002404780cb009a) (ReplayFast.packedGroup 6 0x37c01280ef01d2037472a8d1b005e014429082a681d3010c4f2813481bf034407080df0276064a068c1ff03e5032e12a80451f0903060998072811b023418240b3829a48e204dc0a50612050a04ac2811bd900c6018809196e2005408a40318122002c0008031043d02460008091006202c403e4091800200c40d4407d80fa05ca046c04510dd01fe37a818e80ef175c0c4406d8b5e025430a406b826e01ca029c107009f0fc410e400f997e4ad405a815103aa04c40dc84770232003c6c394c316aa0342016c4310d02170c0af81c308d60aec08a842b0eae1dbc2e5835f255a013c0168f96809f03cc0e1858508f20ec40488165028e0302025c479079100d6003808e804f1c3421c9379022a03a423e85850e1a1a24013802d810600041be40278c8616cc2e940178b8603ea008c0010022161406b8ed102263b3476a8ed31dae3b242c68602802310b4003c05b000201cc026836d07fa523c7fe805b15d20132000c37706e600140368585002e029c0008ae90022001c016803520ae0e840138861207500d657484011daa09f4826402d86ee0dcc002806d0b0a005c053800115d200440038ac7005a3b2497087870f2207d42a8402d96e2005a003cae9158e417481a92e10f061e2434a872b1dae1f8c13e903d209e0e842009058800300041bb805b01960dcc0018017016a161401a962300aa0d34589802d071a001c8f3804f23d100d61d080cb00aa0d34192802d80d60b2c0b1401780020ddc02d802d0196005c1b98585076e012c02990292036396ca75878b0dfa00d47e84053958e014c36f869925c2047c7504053a47253b41458167294a3a6a025cac7204e3a94a7686e10df200d4870402d802e16141b983b700020ddc574802d190a4174731928f0e5a1bf47ef803581be03ec0aa82cd04cd00b657484cd02ce1fbc0349034802f0dcc1bb8003036e00d400b4019811a0a4a00bc00315d206148224001800a0dcc1bb820f0002000c5748011208a3ed43088c088003083c2c2837306ee0064000801b00fe053ca758b530f161e1c29986e50f22005c2a8848d02ee012c07c82351f7900061bb83730032083c2c2800116e200b411a805320523ec481381531f85014e76a80531f921fb47dc40539d7a054c75d402d9daa00b45638ed700a63b4c1d080691d923074765406981fe1162029c21d0dee1e3c34c8274805b2b1c8148fb12036409c03b8b5317f214c43c3901d0f220e8437b9024800316145638ae916e2000411a8f6700a61e1c3c88f69043a154461583f0800330bc0c6805317061e0c000948324aa344c7714019841e16141db8019099a161456382b90846059c0168ae924721b8c37086df0d6a1be43c8869900a647b4752855101be1eac13395a70135014e0c6851a805b059c2c28ac70846036417c802d0e5a1e2c1b08fb117f2409a016c1670dfa3b540168fb31812406a016c7ef1cb640a47d880df04b203ec133825f02a900661078585003601fc0a794eb0f16036437294a502ce005e563923900d1004676681771d9a0044824840d00a62e648214011808a03b2004c00b00820d8c00480a70b964f742aa80e9059210ea004c37106e6086c0088009074e02d408a8d2d0c2e0562008c3710165002600483a9074e0d8c00881b50d1606fc2424011805a02d4020800906c60e741d4823f003e061c07b830700bd00261b8839d005a05c41e98181005a01041d3839d046a0dcc0b883d3016a061c1b1821b003207ec146800908d6119409e400987520e740b5800902e20e9c016837307a6005c0e080f705720be421195130022042c0708e3082e30e740b58009005a0dcc05a82f90846008410f82b9032a061c0e081712c8603da0e0c21f036a0cfc457419587ee0082016c0e9036900461ce83a7002200b20b5c16b01d2172a0b5c373010604ac020837309f6020c2dd80b505f20e741d3842301220ae40bb85cb061a058c31c831d062e0a7c2aa818701ee05ac0ca891d18b259245e0880d0bb2282a0dfc4d504d100c61bb8030837b0ee43fc403380660dfa0ddd03b051244fa0dacb710367172c051c42b03ea170c05141a9801600cc10f40ff89721fa2019c03303523f440e48fdf0b0a006c7e892c10e4e1a641ad80ff0a3e16fc0bb8fe2835300cc574804b1e0903fe2c2801b25820d6c39386190d32147c2df85cb085503d610c85ca806700cc07a81770b0a006c0d481771d7d03d60ce803301ea161400d81b31caa3f7c7e983a7073a13747ee8fd5077603fa0d9c03302ee38ec2c2801b09d206740198177074e0e747848f131e223c1c1dd82390f0e4b8207ac1771b4500ce2c2800901ea36ec0198da281eb1614004819d0366012c72a8fe301ba17142da80f48367002471d8ebf003606a613f8f1281e718fc1d08182802f005c0794079802e01e208ec0170239022e00b808a80fb005c03e41a5802e1fda0d1c0170631022600b80888177005c05d419f802e0bf2078c01701e1066600b81c0800f005c0034195802e11ea07bc01701ed064600b819080d7005c035418b802e07f20c4c0170561061e00b829a8303005c141417f802e266a0bac0172a8105ce00b826c82e3005c132416f802e591a0b5c0172ce905a600b955a82c7005c128415b802e14b20aac0170485050e00b8a968283005c4d2413f802e2a6a09ec0171649)))) (q (q (ReplayFast.packedGroup 6 0xd4042806f007a012c01b8bc90dbe1a640fa80a8809700b40008585003e00a402d8035007a002c050810d041e00ec0428ac71ec63b8c5fc87870f2253a47ae83a102d900f62c28ae91ed100ee2c2801f048900b61de802b803e0fc42f3401f803e05dc00f8b9d005a007c02d802b07ae00d4a5284b30b0a09041b183b3022a306c2a3831b01fa0bac169402b807a279200fc02d002600ec1b9802b074e155400f8f991f3e0fec7c9401f805a00ec2aa801f038e00ac025839d074e0dcc01e85850016083c11a87d500ca013440282af00f24afc4eb404d9dd2054c77c404b873a1614009801b1e2608d422e8b531e0d00ae016801f00760dcc2c280130056002c107804b1f32393c7d28f89157a1eac7be849b07323e7a025c585009609fc27183731c72392c7228bf90f061a542aa81da809739444648f728077007c01685850026053401d8d190172066c005820f08560a2476e804b1c7a08d40a98882809753b428c86e10b7e307a01dc01f005a004c000803b00a210fc08d403b8016083c009842b0b86171401d85510f2a1e3c37286991e1a147c727403b8b0a004c7288eeb017a3e92015c585002600ac00d401f805a1614009835f00b6013414083730076007c06a8f270bde09fc08b8e3d073a3c8201dc02d00b60d7c02681c7085900b6000802d007605dca528148805b00b40008585009623c4042806315d23da47b380590f161e1c11a86e50f221d9c0d6948280c700042c2804b005a23c40428ac702ce48e436f869915d201665638f6700162fe41078ee2809700b4574804a805b0ef4574805900fe00b403184b3010a161411a8f691dea3b8c0a98f6680c7000400580a700c62362016c05b006a10b410c85ad268200042c2805b006a3da42748059005a3d9c28f82350f0e287477a405981ea00042c2805880ff0ef44ef4063821a0b0a02cc707254a0b0a025c05b08a60132016cf670bde3d8a014c28b0439007e2488f40803b4ecc007c01d001e5054016400f801e050a00ec0cd00b20334007801d00522a6200ec0cd00c62a8c014807e801f050400780a5004e033432a801e801f03940e583350282012c064801d011a0be418a80d30c020b1ca28871d0d861c0c2e28161199a34d409780af08c6003c04c408d8282186419a81030b7a040c21a85cb013610ac01891ba803b0504066801d15fa1dda025c30b02720502016c0d30096025c00589a9005a269c4d1834d059e023204bc027005a268a046cb031341012e069804b005a02345558aa500164e9c503834d059e2a4caf38120811b00b4069800b004e16145518331063a2a34a22823f04d62804110908b0602517c16f402d80c600a4016404b80960164066404b81a6040c33d800b274e0d341678b03040627fc0e283c2805b016455540298052040c0318142805300a4a228a050caa269a014d445005200b43429527059a1ddca22872106720322014c0e50052040c0a08063086e012c0a18099288a0b74064407f80b20292031c059014a5114031802d805a25f2031c00b066220e407281cd015e10dc3408585024626bc29785bb08b62e3a02cc05903d201fc100806310121c7c3b984ae80ff05541118c890429018e0e181cf042a088c100405982060164031814102860b3421b866b12be00a422d845f07920262031c09f0282002c61d82cf064e02ba02cc09f0446050c0b9805901c20cba02cc14306125452028c3a706f100a61ea813e8047194494a8052803f5114064401786da00c40394013803e005c1b8835f00464afc187802900263e144eb9431066500a61b88017003e008c61d830f257e16140148325052a0892014c1150115008e02a80290016007c00b83710b0a0dd41b6808f00a208d410b80590046155420d818b00c63c02028c01700160dd404e40298016007c00b83710b0a13d41ba802913560db40478051013a01661af8235021e0234070815500c60302028c01706e2002c1ba84f5005226ac1b6801f0aaa4b640288235042e3104011841b13ad01461b680730976025c05b4029869603aa00fc585048a005c1b884f50052150400f40298082104200fc58517ea01042aa82af0b961614014823f0082009c1ce801f13ae02ec1b6402986be039c0464017810a005c014815d066d00a600b807f010a0dc41af80450052512c028402986be005c022807f010a0dc40148051833a032c696823b031500a627a81a5002e02142c28029034206c443582570cc2066411a805105460412028c35f008a34b2014c05109ea069422381a7032e01fc1ba80c704ba016433782d3056e09c41b28028818f13d40d28051088e069c0688287056e09c41b280c681a301fc169405189ea069403f8017024a056c285805103620b4203fc017010a0dc42c2807f06be032c95f80451a5a08ec4eb407f81da0912028c1a52589009614382c4802f13d41b88085002e2dc4020858506ea0e9c1ce80a7004a08ec17a82350ca1009608d83f5025a01fc05c80e1016d005e028804300a20dd41b8808509ea06940128017010a0dc44f28097016e213200bc0250b0a005c4f28311155e034404b81ef004e4afca0680c5031503468298343244d005e39b80fb13ca03740a5801701a2162c82a40dd886a0552068cd9d1c5e374c7148e1d035e373a028c37506e202140128017085500962c2824501a2) (ReplayFast.packedGroup 6 0x2c00f82cf003a194413b84c90982049c051401f863a06ca001c0550005006e0ec801f1355003e049843502fd000e01b82d905a6000c2c2801b022a18bc0bb89e512d201f40e980b504920914007804f2a460baa00dc2d905a6000c00d802700020a9403f821b0ca201e403082a90a9e172a013c585003608fc1228003016a0874024816f011e00a200dc01b000616140138235009a00ac0168057015a054c01c84b300a5009e00d80030b0a009c00082a500fe016496c8078804f006c0018585004e51142e580948037000c2c2801b048a019c05a83a700f2026c0b7401b85b20b4c00180410036000403f821b00660222020c23500820e9c1b18079003e01b200dc35f05b20b4c0018585004e5114a0685cb00360224259809900ea310c03b89d70195009e0248175011e009c046405982ce346457180690335006e15281751901000e01d82d905a600fc08a9445016a161400d85cb00b2060c08a8031294a18bca46940d008e000c938811080b3016414c84710bf200bc10d8001008e17a4303878324aa05ec7834037800e04aa007c037001d026e1d2800e801b091c006407d848e01f2001c003267501e612380788043091c010409983e2003a04bc11d001d019e0018066812b000c06b408f848e068a046c0c5001d0226123819e8103091c26c407f8162003a03dc197001d01d60ab800e80df091c0c8406d8c82003a032c0030b61018e223800e80c3091c040405f848e05ca02ec24729a5016e3b5800e80b3000c7ef405780063b1a029c0031d7501460018ff4809f08b4007404d80063b5a025c0031fa101260018ed0808f000c7ed404580064012021c0031f7d00fe0018ebe807b000c7ee403b80063f3201cc0031b3d00be0018fe2805b000c75e402b80063b52014c229001d007e0fb800e802b3b34001c00b003e005410f801300522ba40018285075d000e00191270516447a014c01f002a087c009803b0b0a00a401c823515d2004c001801f005a00ac04a808e805b000c8b98281226d00ae009802d010600ac0178281212a14cc429402f805e13a491c86e10f22004c001911f212604cc5e685f300c100e60418013007a0a04574801f179e000c015802d1bda44dc73d8f0d00721b8a01ec4f3003e03c201cc6b50d56447c73d813301b6015a016c00321660a04860402b80061742014c01f002a087c0098ae90072000c78e4015800600ac00a8029002602143d4402980060e7c02e8177005100562c28015005a00c40bb803d008a010c01f4045803e2e1412640438b0a00540168177089e00bc91c86e30e561e6c01e802d046a05dc00a858500860e843224043800600c4071887f089e00bc91c86e30e9e01d40218be10089010e0708044807f2ba400180c2807b00b400a803102ee18bc00f803d291a093201ec585002a00b40bb844f15d2007c5e792390dc61ad401e832d008900f600180ce805b0054001802d005601ba016c0850715005601585850006007c1af8013005a00c40bb82ef005e02cc371874f007a00fc00a83a7008a0b6c0708be0802b004c0168043003e086c2c28047105a0cfc05f8553002a0c3c12084870912119a023c5850056004c0168177008e000c17d4047802600b401881770e6e010c00f821b006e52940158013007e000c16d8013008e0a241fd9220808f00f400f800305de012474180890f6219cc0dd403f8006288201ec0030d4100b6009802b0b0a00b47d284e9007a308c370839d0f2249f47be403d8b0a00ac0098fa51c9e004c01684e91e1a1b8c35a832d1f1100ce2c285cb007e4f32015c585000600cc01e802b02ee1ea2015c003003e0d14015814500a2012c027403d8066000c00f803d001201340bb804702521c2c1d394e102f2111437180e1093610f2026c0330b0a0144026804e80a30a1410e404f80063cb2026c02b000600bc1a2804b98560d1a01ec033030500de2c28241049e09cc2628443018a009c0ee40338066007c28a837e806700cc018803d25b2007c0a287670dc21e44371872b09c616140e882350096536c01b8da103ea2f32025cf690f5e3bd201ec003071500ce018801f0a2a086c2c28009007a172c9e686390a22143c019403d803e48c43b386e10f22000c0cd842b051238f428c85bf0aa100ee0018ae900d900e61408072806f007c6db402d803e36d2015c003003e017c1428da48053000c14880388007002c01480030026007c10f821b105a1b44015803b17aa013a015c1830052000c009801f043e20b401d821a8053002c0018013003e0b82001c00b000600ac0148585005a021400f880d074a5282016c0290006013c0808b5d01b100ae00580290b0a000c006802b003e086c0428023005a15ba006c617054209e435d8053020227940068328805b0b3c0cf402b82022d7412240298052000c1aa4029800604540148072800704ec07a802b046a1614227801f028a48e457486e1005a3c143c88003006e16740d691c6806f007c6eb859d213500ae574802b0b0a113c0168f05006e00f4771821100f500f64ae80db1c8500de0158037054248f401dc33f06820c3c11e4037803e086c005402d803e36aa015c42d00e5007e00f8b710075007e01d802d003e00ac00088c3006e179c2aa83a7050a3ca41fd8f24806f007c3b0802d877a00dc368802c806f007c014802d00b6)) (q (ReplayFast.packedGroup 4 0x22007c00f01220022007c00f000600040048875069a004c2c285a300d60424437808b01c206f2007c00300e50026001800900aa001a006d287251250d2005c0010006004c2c283b10482151c00c40098012057400640098012000c007806f0016006c10b400f801a18bc05f80030002004c2c28035008a0144273879b0e521e4400785250a5202740be82352512010c15e8b7e801f000c0078016801300040018009010613cc96c85dd008e00ec01e819d093626ac0d5853680130034000801300620022006c03f0002000c006808300ca05fc02f8217003601ca006c03f0006168c43780e104f601ca004c0470096102c01740038012057400481d7000500260018001010a004c00492cd0ade0cdc00682cf0045003601080968013007c001c001010e000c0ae8003001216140008013016a18bc05582d3042214a409d808100f6018c0124009822a000e00082d90422004c2c2803f00ae013401c8053002a038443c40018006088c08a80010012000c58985cb0021002609580018006161400e803f003e4b3411f8021059e060c0ba802700924f742e580010012017410d800d19fd009e051848500450076001801d00160b3c00f92cd004e5284014800102ea230a014c003004e161400f8183175a172c1be83a709f6092c96740278006) (q (ReplayFast.packedGroup 1 0x14a4038859f0012000c61d8377257e001c1f7830f002205a40058831021e08d400689d7143500460048003001e0014003805b02d1003e00780030a82) (ReplayFast.packedGroup 0 0x180091626172c000800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33093 : (runProg 6 (evenMask 217) (s33093,get4 s33093 0) p33093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h56 h76 h82 h86 h88 h90 h99 h100 h102 h104 h106 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),(R Z7234 u82 82),(R u1 Z3 1)⟩,⟨Z953,Z5098,Z7804,Z953⟩,⟨(R u42 Z2141 42),(R Z6174 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3128 63),Z6823,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4460 u56 56),Z7390,(R u65 Z225 65)⟩,⟨(R u26 Z1290 26),(R (R Z5307 u20 20) u56 56),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2390,(R Z6388 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z6967,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u76 76),(R (R Z7550 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1506 26),(R Z5830 u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2597 49),(R Z6590 u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3564,(R (R Z7083 u10 10) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z716,(R Z4910 u76 76),Z7662,Z716⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6036 u82 82),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3774,(R Z7151 u10 10),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4160,(R Z7251 u82 82),(R u65 Z29 65)⟩,⟨Z1023,Z5168,Z7841,Z1023⟩,⟨(R Z2241 u99 99),(R Z6204 u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3197,(R Z6864 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u86 Z276 86),Z4524,Z7448,(R u86 Z276 86)⟩,⟨Z1369,(R Z5503 u56 56),Z1369,Z1369⟩,⟨Z2477,Z6448,Z2477,Z2477⟩,⟨Z3326,(R Z6992 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z517 15),(R Z4766 u124 124),(R Z7571 u104 104),(R u15 Z517 15)⟩,⟨(R u86 Z1546 86),(R Z5861 u56 56),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),Z6614,(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3619,(R Z7099 u10 10),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z743 79),(R Z4953 u76 76),Z7683,(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),Z6079,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2920 49),(R Z6733 u10 10),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3860,(R Z7168 u10 10),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4208 u20 20),(R (R Z7273 u82 82) u104 104),(R u65 Z68 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5216 u20 20),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2304,(R Z6228 u82 82),Z2304,Z2304⟩,⟨Z3223,(R Z6890 u10 10),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z331 79),Z4636,(R Z7502 u88 88),(R u79 Z331 79)⟩,⟨Z1400,(R Z5647 u56 56),Z1400,Z1400⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R (R Z7040 u10 10) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z618,Z4827,Z7611,Z618⟩,⟨Z1645,(R Z5960 u10 10),Z1645,Z1645⟩,⟨(R u113 Z2738 113),(R Z6639 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7115 u10 10),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5010 u76 76) u124 124),(R (R Z7734 u99 99) u104 104),(R u15 Z761 15)⟩,⟨Z1989,(R Z6110 u10 10),Z1989,Z1989⟩,⟨(R u42 Z2979 42),(R Z6753 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3885,(R Z7191 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4248 u20 20) u124 124),(R Z7292 u82 82),(R Z162 u20 20)⟩,⟨Z1190,(R Z5260 u20 20),Z1190,Z1190⟩,⟨Z2352,Z6338,Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z6913 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z372,(R Z4698 u56 56),(R Z7528 u88 88),Z372⟩,⟨Z1469,(R Z5740 u56 56),Z1469,Z1469⟩,⟨(R u49 Z2544 49),Z6566,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,(R Z7057 u10 10),Z3491,Z3491⟩⟩,⟨⟨Z691,Z4890,Z7638,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),Z6008,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6672,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3724,(R Z7131 u10 10),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5051 u56 56) u76 76),Z7759,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R (R Z6144 u10 10) u104 104),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4040 u56 56),(R (R Z7213 u82 82) u88 88),(R Z4040 u56 56),(R Z4040 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4116 u76 76) u124 124),(R Z7238 u82 82),(R u1 Z8 1)⟩,⟨Z966,Z5122,Z7814,Z966⟩,⟨(R u42 Z2148 42),(R Z6182 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3153 127),Z6828,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4472,(R Z7400 u88 88),(R u65 Z237 65)⟩,⟨(R u26 Z1297 26),(R (R Z5311 u20 20) u56 56),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6973 u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4740 u76 76),(R Z7557 u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1513 26),Z5834,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2621 113),(R Z6596 u99 99),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,(R (R Z7087 u10 10) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z721,(R Z4920 u76 76),(R Z7667 u104 104),Z721⟩,⟨(R Z1894 u38 38),Z6050,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6707,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R (R Z7155 u10 10) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4172,(R Z7255 u82 82),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),Z5183,Z7850,(R u86 Z1051 86)⟩,⟨(R u42 Z2246 42),(R Z6210 u82 82),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3201,Z6873,Z3201,Z3201⟩⟩,⟨⟨(R u102 Z286 102),Z4538,Z7481,(R u102 Z286 102)⟩,⟨Z1376,(R Z5507 u56 56),Z1376,Z1376⟩,⟨Z2493,Z6482,Z2493,Z2493⟩,⟨Z3353,(R Z7005 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z550 79),(R Z4772 u20 20),(R Z7581 u104 104),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5865,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2689 100),Z6619,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3635,(R Z7103 u10 10),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),(R Z4965 u76 76),(R Z7690 u104 104),(R u79 Z747 79)⟩,⟨(R u102 Z1969 102),Z6087,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2943 113),(R Z6737 u10 10),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3866,(R Z7172 u10 10),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4224 u20 20),(R (R Z7277 u82 82) u104 104),(R u1 Z91 1)⟩,⟨Z1130,(R Z5221 u20 20),Z1130,Z1130⟩,⟨Z2326,Z6242,Z2326,Z2326⟩,⟨Z3227,(R Z6895 u10 10),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z341 79),(R Z4644 u124 124),(R Z7507 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1407 26),(R Z5660 u56 56),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2531 113),(R Z6544 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R (R (R Z7044 u10 10) u82 82) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z4838,(R Z7615 u104 104),(R u15 Z634 15)⟩,⟨Z1655,Z5980,Z1655,Z1655⟩,⟨Z2750,(R Z6647 u104 104),Z2750,Z2750⟩,⟨Z3689,(R (R Z7119 u10 10) u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z765 15),(R Z5032 u76 76),(R Z7740 u99 99),(R u15 Z765 15)⟩,⟨Z2019,(R Z6118 u10 10),Z2019,Z2019⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6760 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3978,(R Z7200 u82 82),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4356,(R Z7315 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1235,(R (R Z5266 u20 20) u124 124),Z1235,Z1235⟩,⟨(R u42 Z2360 42),(R Z6358 u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3254 127),(R Z6946 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z380,(R Z4710 u56 56),(R (R Z7534 u88 88) u99 99),Z380⟩,⟨Z1479,(R Z5747 u56 56),Z1479,Z1479⟩,⟨(R u49 Z2548 49),(R Z6571 u99 99),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7063 u10 10),Z3500,Z3500⟩⟩,⟨⟨Z695,(R Z4895 u56 56),(R Z7643 u99 99),Z695⟩,⟨(R Z1786 u36 36),Z6018,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2794 86),Z6680,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3746,(R Z7135 u10 10),Z3746,Z3746⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5055 u56 56) u76 76),Z7764,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,(R Z6152 u10 10),Z2121,Z2121⟩,⟨Z3085,(R Z6805 u88 88),Z3085,Z3085⟩,⟨(R Z4050 u76 76),(R Z7217 u82 82),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R Z7243 u82 82),(R u65 Z21 65)⟩,⟨Z1005,(R Z5136 u124 124),(R Z7826 u104 104),Z1005⟩,⟨(R u42 (R Z2162 u10 10) 42),(R Z6194 u82 82),(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,⟨(R u127 Z3164 127),Z6842,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z247,Z4498,Z7412,Z247⟩,⟨(R u26 Z1306 26),(R Z5441 u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6423 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z6977,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4749 u76 76) u124 124),(R Z7561 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1529,Z5853,Z1529,Z1529⟩,⟨(R u113 Z2635 113),(R Z6600 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R Z7091 u10 10) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4926 u20 20) u76 76),(R Z7672 u104 104),(R u15 Z727 15)⟩,⟨(R u102 Z1901 102),Z6063,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2906 u104 104),(R Z6714 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3813,(R Z7159 u10 10),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4180 u56 56),(R (R Z7261 u82 82) u99 99),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),Z5189,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2254 42),(R Z6216 u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3209,Z6879,Z3209,Z3209⟩⟩,⟨⟨(R u86 Z290 86),(R Z4546 u124 124),(R Z7490 u88 88),(R u86 Z290 86)⟩,⟨Z1389,Z5604,Z1389,Z1389⟩,⟨(R Z2504 u104 104),Z6503,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3373,(R Z7020 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z557 79),(R Z4780 u20 20),(R Z7590 u104 104),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5870 u56 56),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6627,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z7107 u10 10),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4988 u56 56) u76 76),Z7709,(R u79 Z751 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6095,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6743 u10 10),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3875,(R Z7178 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4238 u20 20),(R Z7283 u82 82),(R u65 Z116 65)⟩,⟨Z1168,(R (R Z5244 u20 20) u56 56),Z1168,Z1168⟩,⟨Z2342,Z6302,Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z6899 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z349,Z4678,(R (R Z7513 u88 88) u99 99),Z349⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5705 u56 56) u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2535 113),Z6552,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R (R Z7048 u10 10) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),Z4855,Z7626,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5995 u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6655,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3696,(R Z7123 u10 10),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z786 79),(R Z5042 u76 76),(R Z7749 u104 104),(R u79 Z786 79)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z6130 u10 10),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6774,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,⟨Z4006,(R (R Z7205 u82 82) u88 88),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4424,Z7333,(R u100 Z183 100)⟩,⟨Z1277,(R (R Z5290 u20 20) u124 124),Z1277,Z1277⟩,⟨(R Z2372 u38 38),(R (R Z6366 u88 88) u99 99),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3259 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4718,(R (R Z7539 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1495,(R Z5752 u124 124),Z1495,Z1495⟩,⟨(R u113 Z2568 113),(R (R Z6576 u99 99) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3519,(R Z7070 u10 10),Z3519,Z3519⟩⟩,⟨⟨Z703,(R Z4899 u124 124),Z7649,Z703⟩,⟨(R u100 Z1858 100),Z6024,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6687,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3760,(R (R Z7141 u10 10) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R Z938 u20 20),(R Z5061 u20 20),(R Z7772 u99 99),(R Z938 u20 20)⟩,⟨(R Z2130 u106 106),(R Z6160 u10 10),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3092,Z6815,Z3092,Z3092⟩,⟨(R Z4072 u76 76),(R Z7226 u82 82),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R Z7247 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5146 u124 124),(R Z7832 u104 104),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2236 u99 99),(R (R Z6199 u82 82) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3177,Z6847,Z3177,Z3177⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4506 u124 124),Z7443,(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨Z2454,Z6434,Z2454,Z2454⟩,⟨Z3320,Z6981,Z3320,Z3320⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4757,(R Z7565 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1536,(R Z5857 u56 56),Z1536,Z1536⟩,⟨(R (R Z2669 u20 20) u56 56),Z6608,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3614,(R Z7095 u10 10),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4933 u20 20) u76 76),Z7679,(R u15 Z735 15)⟩,⟨(R u102 Z1955 102),Z6070,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6726,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3830,(R Z7164 u10 10),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4188,(R Z7267 u82 82),(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),(R Z5209 u20 20),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u100 Z2273 100),(R Z6222 u82 82),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3216,(R Z6885 u10 10),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z308 15),Z4628,(R Z7498 u88 88),(R u15 Z308 15)⟩,⟨Z1394,(R Z5630 u124 124),Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z6516,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,Z7033,Z3393,Z3393⟩⟩,⟨⟨(R Z588 u10 10),Z4800,Z7596,(R Z588 u10 10)⟩,⟨Z1629,Z5955,Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z6632 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3651,(R (R Z7111 u10 10) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z757 79),(R Z5001 u76 76),(R Z7717 u104 104),(R u79 Z757 79)⟩,⟨Z1977,(R (R Z6102 u10 10) u82 82),Z1977,Z1977⟩,⟨Z2961,(R Z6747 u10 10),Z2961,Z2961⟩,⟨Z3880,(R Z7186 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4243 u20 20) u56 56),(R Z7288 u82 82),(R Z139 u99 99)⟩,⟨(R Z1177 u88 88),(R Z5254 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,(R Z6322 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z6906 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z363,(R Z4688 u124 124),(R Z7521 u88 88),Z363⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5727,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2540 113),Z6559,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R (R Z7052 u10 10) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z659 79),Z4877,Z7631,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6002 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2782 102),Z6664,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3713,(R Z7127 u10 10),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z793 79),(R Z5046 u76 76),(R Z7753 u104 104),(R u79 Z793 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6136 u10 10) u99 99),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),Z6788,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4032,(R (R Z7209 u82 82) u88 88),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4452,(R Z7355 u104 104),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R Z5301 u20 20) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2382 102),(R Z6372 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R Z6958 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z406,(R Z4726 u56 56),(R (R Z7546 u88 88) u104 104),Z406⟩,⟨Z1500,(R Z5826 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2573 113),(R Z6583 u99 99),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3547,(R Z7077 u10 10),Z3547,Z3547⟩⟩,⟨⟨Z710,(R Z4903 u124 124),(R Z7655 u99 99),Z710⟩,⟨(R (R u100 (R Z1865 u99 99) 100) u104 104),(R Z6030 u10 10),(R (R u100 (R Z1865 u99 99) 100) u104 104),(R (R u100 (R Z1865 u99 99) 100) u104 104)⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R Z7146 u10 10),Z3765,Z3765⟩⟩,⟨⟨Z949,(R (R Z5070 u20 20) u56 56),(R Z7786 u99 99),Z949⟩,⟨Z2135,(R Z6166 u10 10),Z2135,Z2135⟩,⟨Z3097,Z6819,Z3097,Z3097⟩,⟨(R Z4080 u76 76),(R Z7230 u82 82),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u76 76),(R Z7235 u82 82),(R u1 Z4 1)⟩,⟨Z960,(R Z5099 u56 56),Z7807,Z960⟩,⟨(R u42 Z2142 42),(R Z6176 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3140 63),Z6824,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4464 u124 124),Z7391,(R u65 Z226 65)⟩,⟨(R u26 Z1292 26),(R (R Z5308 u20 20) u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u102 Z2394 102),(R Z6390 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),Z6968,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4734 u20 20) u76 76),(R (R Z7551 u88 88) u104 104),(R u65 Z441 65)⟩,⟨(R u26 Z1507 26),Z5831,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2598 49),(R Z6591 u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R (R Z7084 u10 10) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z717,(R Z4916 u76 76),Z7664,Z717⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6702,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,(R (R Z7152 u10 10) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4166,(R Z7252 u82 82),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),(R Z5169 u56 56),Z7845,(R Z1045 u22 22)⟩,⟨Z2242,(R (R Z6206 u82 82) u104 104),Z2242,Z2242⟩,⟨Z3198,(R Z6865 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u102 Z277 102),Z4530,Z7450,(R u102 Z277 102)⟩,⟨Z1370,(R Z5504 u124 124),Z1370,Z1370⟩,⟨Z2478,Z6450,Z2478,Z2478⟩,⟨Z3327,(R Z6994 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z518 15),Z4767,Z7574,(R u15 Z518 15)⟩,⟨(R Z1549 u90 90),(R Z5862 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u100 Z2679 100),Z6615,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3620,(R (R Z7100 u10 10) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z744 79),(R Z4962 u76 76),Z7684,(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),Z6082,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2921 49),(R (R Z6734 u10 10) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3861,(R Z7169 u10 10),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4210 u20 20),(R (R Z7274 u82 82) u104 104),(R u65 Z70 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5218 u20 20),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2312,(R Z6230 u82 82),Z2312,Z2312⟩,⟨Z3224,(R Z6891 u10 10),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z334 79),(R Z4638 u56 56),(R (R Z7503 u88 88) u99 99),(R u79 Z334 79)⟩,⟨Z1401,(R Z5648 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R (R Z7041 u10 10) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z619 15),Z4834,(R Z7612 u104 104),(R u15 Z619 15)⟩,⟨Z1651,(R Z5963 u82 82),Z1651,Z1651⟩,⟨(R u113 Z2739 113),(R Z6640 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R Z7116 u10 10),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z762 15),(R Z5011 u76 76),(R Z7736 u99 99),(R u15 Z762 15)⟩,⟨Z1990,(R Z6112 u10 10),Z1990,Z1990⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z6754 u82 82),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,⟨Z3886,(R Z7192 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4250 u20 20),(R Z7308 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5262 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u42 Z2354 42),Z6343,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3251 127),(R Z6914 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z373,(R Z4700 u56 56),(R Z7529 u88 88),Z373⟩,⟨Z1470,Z5743,Z1470,Z1470⟩,⟨(R u49 Z2545 49),Z6567,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z7058 u10 10),Z3495,Z3495⟩⟩,⟨⟨(R Z692 u10 10),(R Z4891 u56 56),Z7639,(R Z692 u10 10)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6011,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2791 102),Z6675,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3733,(R Z7132 u10 10),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5052 u76 76) u124 124),Z7761,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2084 42),(R Z6146 u10 10),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3062 127),(R Z6801 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4044 u124 124),(R (R Z7214 u82 82) u88 88),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u76 76),(R (R Z7239 u82 82) u99 99),(R u1 Z18 1)⟩,⟨Z967,(R Z5124 u56 56),(R Z7822 u104 104),Z967⟩,⟨(R u42 Z2150 42),(R Z6184 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3154 127),Z6836,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4484,(R Z7403 u88 88),(R u65 Z238 65)⟩,⟨(R u26 Z1299 26),(R (R Z5312 u20 20) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6411,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z6974,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4745 u76 76),(R Z7558 u88 88),(R u65 Z450 65)⟩,⟨Z1516,(R (R Z5835 u56 56) u124 124),Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R Z6597 u99 99),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R (R (R Z7088 u10 10) u88 88) u104 104),Z3578,Z3578⟩⟩,⟨⟨Z722,(R (R Z4922 u20 20) u76 76),(R Z7668 u104 104),Z722⟩,⟨(R Z1896 u38 38),Z6052,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,Z6711,Z2855,Z2855⟩,⟨Z3800,(R (R Z7156 u10 10) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,Z4174,(R Z7256 u82 82),Z35⟩,⟨(R u86 Z1052 86),(R Z5184 u56 56),Z7852,(R u86 Z1052 86)⟩,⟨Z2248,(R Z6211 u82 82),Z2248,Z2248⟩,⟨Z3202,Z6874,Z3202,Z3202⟩⟩,⟨⟨(R u86 Z287 86),Z4540,Z7482,(R u86 Z287 86)⟩,⟨Z1381,(R Z5508 u124 124),Z1381,Z1381⟩,⟨(R Z2501 u104 104),Z6490,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R Z4773 u20 20),Z7583,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5866 u56 56) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2692 100),Z6623,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3639,(R Z7104 u10 10),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),(R Z4980 u76 76),Z7694,(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),Z6088,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2946 113),(R Z6738 u10 10),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3868,(R (R Z7174 u82 82) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4230 u20 20),(R Z7278 u82 82),(R u1 Z92 1)⟩,⟨Z1154,(R Z5236 u20 20),Z1154,Z1154⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨Z3228,(R Z6896 u10 10),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z343 79),Z4646,(R Z7509 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1410 26),(R Z5661 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R (R Z7045 u10 10) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),Z4845,(R Z7616 u104 104),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5982,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2753,(R Z6648 u104 104),Z2753,Z2753⟩,⟨Z3690,(R Z7120 u10 10),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5033 u56 56) u76 76),Z7743,(R u15 Z766 15)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6120 u10 10),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6761 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,⟨Z3980,(R (R Z7202 u82 82) u88 88),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4358 u56 56),(R Z7318 u88 88),(R u100 Z174 100)⟩,⟨(R u26 Z1236 26),(R Z5267 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2361 42),(R Z6362 u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3255 127),(R Z6947 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z390,(R Z4712 u56 56),(R (R Z7535 u88 88) u99 99),Z390⟩,⟨Z1490,(R Z5748 u124 124),Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6572 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R Z7066 u10 10),Z3501,Z3501⟩⟩,⟨⟨(R Z696 u10 10),(R Z4896 u124 124),(R Z7645 u104 104),(R Z696 u10 10)⟩,⟨(R Z1787 u36 36),Z6019,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6682,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3756,(R Z7136 u10 10),Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5056 u76 76) u124 124),Z7765,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2122,(R Z6154 u10 10),Z2122,Z2122⟩,⟨Z3086,Z6806,Z3086,Z3086⟩,⟨(R Z4052 u76 76),(R (R Z7220 u82 82) u104 104),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R Z7244 u82 82),(R u65 Z22 65)⟩,⟨Z1006,Z5137,(R Z7828 u104 104),Z1006⟩,⟨Z2189,(R Z6195 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6843,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z249,Z4500,Z7413,Z249⟩,⟨(R u26 (R Z1311 u10 10) 26),Z5442,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6426,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u124 124),Z6978,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4750 u76 76),(R Z7562 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1530,(R Z5854 u56 56),Z1530,Z1530⟩,⟨(R Z2645 u99 99),(R Z6602 u104 104),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3593,(R (R Z7092 u10 10) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4929 u20 20) u76 76),Z7676,(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),(R Z6066 u99 99),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2907 u88 88),Z6718,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3816,(R Z7160 u10 10),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u124 124),(R (R Z7262 u82 82) u99 99),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z5190 u56 56) u124 124),Z1075,Z1075⟩,⟨(R u42 Z2255 42),(R Z6218 u82 82),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3210,Z6882,Z3210,Z3210⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4548 u124 124),(R Z7491 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1390,(R Z5605 u56 56),Z1390,Z1390⟩,⟨(R Z2505 u104 104),(R Z6506 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R Z7021 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z585,(R (R Z4781 u20 20) u56 56),Z7592,Z585⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5871 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6628,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,(R Z7108 u10 10),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4989 u76 76) u124 124),(R Z7713 u104 104),(R u79 Z752 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6098,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6744 u10 10),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3876,(R (R Z7179 u82 82) u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4240 u20 20),(R Z7285 u82 82),(R u65 Z117 65)⟩,⟨Z1171,(R (R Z5245 u20 20) u124 124),Z1171,Z1171⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z6900 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,Z4680,(R Z7514 u88 88),Z353⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5706 u56 56),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R (R Z7049 u10 10) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z656 79),(R Z4856 u56 56),Z7627,(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5998,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6656,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3703,(R Z7124 u10 10),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z787 79),(R Z5043 u76 76),(R Z7750 u104 104),(R u79 Z787 79)⟩,⟨(R Z2029 u99 99),(R Z6131 u10 10),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z3018,Z6778,Z3018,Z3018⟩,⟨Z4008,(R (R (R Z7206 u82 82) u88 88) u99 99),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4428,Z7338,(R u100 Z186 100)⟩,⟨Z1280,(R Z5291 u20 20),Z1280,Z1280⟩,⟨(R u102 Z2376 102),(R (R Z6368 u88 88) u99 99),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3260 127),(R Z6954 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4720,(R Z7541 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1496,Z5823,Z1496,Z1496⟩,⟨(R u113 Z2569 113),(R Z6579 u99 99),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3524,(R Z7071 u10 10),Z3524,Z3524⟩⟩,⟨⟨Z704,Z4900,Z7650,Z704⟩,⟨(R u100 Z1859 100),Z6026,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2806,Z6688,Z2806,Z2806⟩,⟨Z3762,(R (R Z7143 u10 10) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z940 u20 20),(R Z5062 u20 20),(R Z7775 u99 99),(R Z940 u20 20)⟩,⟨(R Z2131 u106 106),(R Z6162 u10 10),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3094,Z6816,Z3094,Z3094⟩,⟨(R Z4074 u76 76),(R Z7227 u82 82),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R (R Z7248 u82 82) u99 99),(R u65 Z26 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5147,Z7833,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2237 u99 99),(R (R Z6200 u82 82) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3194,(R Z6852 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4508 u124 124),(R Z7444 u99 99),(R (R Z271 u22 22) u38 38)⟩,⟨Z1362,(R Z5485 u56 56),Z1362,Z1362⟩,⟨Z2465,Z6438,Z2465,Z2465⟩,⟨Z3321,Z6982,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4763,(R Z7566 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1540 86),(R Z5858 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),Z6610,(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3615,(R Z7096 u10 10),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4934 u20 20) u56 56) u76 76),Z7680,(R u15 Z737 15)⟩,⟨(R u102 Z1956 102),Z6071,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6727,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3854,(R Z7165 u10 10),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4194 u20 20),(R Z7269 u82 82),(R u65 Z63 65)⟩,⟨(R u86 Z1122 86),(R Z5210 u20 20),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6223 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3220,(R (R Z6887 u10 10) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z309 15),Z4630,(R Z7499 u88 88),(R u15 Z309 15)⟩,⟨(R u26 Z1395 26),(R Z5640 u56 56),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2524 49),(R Z6534 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z7037 u10 10) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z589 u10 10),Z4802,(R (R Z7598 u99 99) u104 104),(R Z589 u10 10)⟩,⟨Z1630,Z5956,Z1630,Z1630⟩,⟨(R u113 Z2731 113),(R Z6635 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,(R Z7112 u10 10),Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z5004 u76 76),Z7726,Z758⟩,⟨Z1978,(R (R Z6103 u10 10) u82 82),Z1978,Z1978⟩,⟨Z2965,(R (R Z6750 u82 82) u88 88),Z2965,Z2965⟩,⟨Z3881,(R Z7187 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4245 u20 20) u124 124),(R Z7289 u82 82),Z141⟩,⟨(R Z1179 u88 88),(R (R Z5255 u20 20) u56 56),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z6330,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z6907 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z365,Z4692,(R (R Z7522 u88 88) u99 99),Z365⟩,⟨Z1447,(R Z5729 u56 56),Z1447,Z1447⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨Z3467,(R (R Z7054 u10 10) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z660 79),Z4878,Z7632,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2783 86),Z6667,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3715,(R (R Z7128 u10 10) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u79 Z794 79),(R Z5047 u76 76),Z7754,(R u79 Z794 79)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),(R Z6140 u10 10),(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3037 63),(R Z6793 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4034,(R (R Z7210 u82 82) u88 88),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4454,Z7357,(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R Z5302 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2383 102),(R (R Z6374 u88 88) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),Z6961,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4728 u56 56),(R (R Z7547 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u26 Z1501 26),Z5827,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2575 113),(R Z6584 u99 99),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3550,(R Z7080 u10 10),Z3550,Z3550⟩⟩,⟨⟨Z711,(R (R Z4904 u20 20) u76 76),(R Z7657 u99 99),Z711⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z6032 u10 10),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R u127 Z2837 127),Z6696,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,(R Z7148 u10 10),Z3767,Z3767⟩⟩,⟨⟨Z950,(R (R Z5071 u20 20) u124 124),(R Z7790 u99 99),Z950⟩,⟨(R u42 Z2137 42),(R Z6167 u10 10),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3124,(R Z6820 u99 99),Z3124,Z3124⟩,⟨(R Z4092 u76 76),(R (R Z7231 u82 82) u104 104),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4110 u56 56) u76 76),(R Z7236 u82 82),(R u1 Z6 1)⟩,⟨Z964,(R Z5100 u124 124),Z7811,Z964⟩,⟨(R u42 Z2144 42),(R (R Z6178 u82 82) u88 88),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4468,(R Z7398 u88 88),(R u65 Z227 65)⟩,⟨(R u26 Z1293 26),(R Z5309 u20 20),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2397 u106 106),(R Z6395 u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3274 63),Z6970,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u76 76),(R Z7552 u88 88),(R u65 Z446 65)⟩,⟨Z1510,(R Z5832 u56 56),Z1510,Z1510⟩,⟨(R u49 Z2609 49),(R Z6594 u99 99),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,(R (R Z7085 u10 10) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z718,(R Z4917 u76 76),Z7665,Z718⟩,⟨(R Z1892 u38 38),(R Z6046 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6703,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3794,(R (R Z7153 u10 10) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R Z7253 u82 82),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),Z5178,Z7847,(R Z1046 u22 22)⟩,⟨(R u42 Z2243 42),(R (R Z6207 u82 82) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3199,(R Z6868 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u86 Z281 86),Z4534,(R Z7461 u104 104),(R u86 Z281 86)⟩,⟨Z1371,Z5505,Z1371,Z1371⟩,⟨Z2479,Z6454,Z2479,Z2479⟩,⟨Z3351,Z6998,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z519 15),(R Z4769 u20 20),Z7577,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5863 u56 56),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2683 100),Z6616,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3632,(R Z7101 u10 10),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4963 u56 56) u76 76),Z7685,(R u79 Z745 79)⟩,⟨(R u102 Z1967 102),Z6083,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2932 49),(R Z6735 u10 10),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3863,(R Z7170 u10 10),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4212 u20 20),(R (R Z7275 u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5219 u20 20) u56 56),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2318,(R Z6231 u82 82),Z2318,Z2318⟩,⟨Z3225,(R (R Z6892 u10 10) u99 99),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z335 79),(R Z4640 u56 56),(R Z7504 u88 88),(R u79 Z335 79)⟩,⟨Z1404,(R (R Z5650 u56 56) u124 124),Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6540,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R (R Z7042 u10 10) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R Z4835 u56 56),(R Z7613 u104 104),(R u15 Z621 15)⟩,⟨(R Z1653 u88 88),Z5970,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2743 113),(R Z6642 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,(R Z7117 u10 10),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z763 15),(R Z5030 u76 76),(R Z7737 u99 99),(R u15 Z763 15)⟩,⟨Z2001,(R (R Z6114 u10 10) u88 88),Z2001,Z2001⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R Z6757 u82 82) u104 104),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,⟨(R Z3963 u56 56),(R (R Z7195 u82 82) u104 104),(R Z3963 u56 56),(R Z3963 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4252 u20 20),(R Z7309 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z5264 u20 20),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u42 Z2355 42),(R Z6350 u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3252 127),(R Z6916 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z377,(R Z4704 u124 124),(R Z7530 u88 88),Z377⟩,⟨Z1471,(R Z5744 u56 56),Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6568,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R (R Z7061 u10 10) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z693 u10 10),(R Z4892 u124 124),Z7641,(R Z693 u10 10)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6015,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u86 Z2792 86),Z6676,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3735,(R Z7133 u10 10),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5053 u76 76),Z7762,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2089 42),(R Z6148 u10 10),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3063 127),(R Z6802 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4046,(R Z7215 u82 82),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4122 u20 20),(R Z7240 u82 82),(R u65 Z19 65)⟩,⟨Z969,Z5127,(R Z7823 u104 104),Z969⟩,⟨(R u42 Z2153 42),(R Z6186 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3162 127),Z6838,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4492,(R Z7406 u88 88),(R u65 Z239 65)⟩,⟨(R u26 Z1301 26),Z5439,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6414 u99 99),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6975 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u76 76),(R Z7559 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1519 26),(R Z5836 u56 56),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2624 113),(R Z6598 u99 99),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,(R (R Z7089 u10 10) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z723,(R (R Z4924 u20 20) u76 76),(R Z7670 u104 104),Z723⟩,⟨(R u102 Z1899 102),Z6054,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2886,Z6712,Z2886,Z2886⟩,⟨Z3810,(R (R Z7157 u10 10) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4176,(R (R (R Z7258 u82 82) u99 99) u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),Z5186,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2249,(R Z6212 u82 82),Z2249,Z2249⟩,⟨Z3203,Z6876,Z3203,Z3203⟩⟩,⟨⟨(R u102 Z288 102),(R Z4542 u56 56),Z7485,(R u102 Z288 102)⟩,⟨Z1382,Z5593,Z1382,Z1382⟩,⟨(R Z2502 u104 104),Z6494,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3359,(R Z7017 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R Z4776 u20 20),Z7584,(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5867 u56 56),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u124 124),Z6624,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3641,(R Z7105 u10 10),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z749 79),(R Z4983 u76 76),Z7696,(R u79 Z749 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6090,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6741 u10 10) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3873,(R Z7176 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4232 u20 20),(R Z7280 u82 82),(R u1 Z104 1)⟩,⟨Z1155,(R Z5239 u20 20),Z1155,Z1155⟩,⟨Z2338,(R Z6294 u88 88),Z2338,Z2338⟩,⟨Z3229,(R Z6897 u10 10),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z344 79),Z4648,(R Z7510 u88 88),(R u79 Z344 79)⟩,⟨Z1413,Z5662,Z1413,Z1413⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R (R Z7046 u10 10) u82 82) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z4846 u56 56),(R Z7617 u104 104),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),Z5990,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6651 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3691,(R (R Z7121 u10 10) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5034 u76 76) u124 124),Z7744,(R u15 Z767 15)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z6122 u10 10),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6762 u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,⟨(R Z3982 u20 20),(R (R Z7203 u82 82) u88 88),(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4360 u56 56),Z7321,(R u100 Z177 100)⟩,⟨Z1273,(R Z5287 u20 20),Z1273,Z1273⟩,⟨Z2364,(R Z6363 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6948 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4714 u124 124),(R (R Z7537 u88 88) u99 99),(R Z400 u88 88)⟩,⟨Z1491,(R (R Z5750 u56 56) u124 124),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R (R Z6574 u99 99) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R Z7067 u10 10),Z3505,Z3505⟩⟩,⟨⟨(R Z697 u10 10),Z4897,Z7646,(R Z697 u10 10)⟩,⟨(R Z1788 u36 36),Z6022,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2797 86),Z6683,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3758,(R (R Z7139 u10 10) u99 99),Z3758,Z3758⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5058 u20 20),Z7766,(R (R Z887 u20 20) u22 22)⟩,⟨Z2125,(R Z6156 u10 10),Z2125,Z2125⟩,⟨Z3087,Z6808,Z3087,Z3087⟩,⟨(R (R Z4054 u20 20) u76 76),(R Z7222 u82 82),(R (R Z4054 u20 20) u76 76),(R (R Z4054 u20 20) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R Z7245 u82 82),(R u65 Z23 65)⟩,⟨Z1016,Z5144,(R Z7829 u104 104),Z1016⟩,⟨Z2191,(R Z6196 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6844,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z258,(R Z4502 u56 56),Z7424,Z258⟩,⟨(R u26 (R Z1312 u10 10) 26),(R Z5451 u56 56),(R u26 (R Z1312 u10 10) 26),(R u26 (R Z1312 u10 10) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6430,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4751 u20 20),(R Z7563 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1534 86),(R Z5855 u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2647,(R Z6603 u104 104),Z2647,Z2647⟩,⟨Z3595,(R (R Z7093 u10 10) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4931 u20 20) u76 76),Z7677,(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R Z6067 u99 99),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6719,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3817,(R Z7162 u10 10),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u124 124),(R (R Z7263 u82 82) u99 99),(R u1 Z42 1)⟩,⟨(R u86 Z1110 86),(R Z5191 u56 56),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2258 42),(R Z6219 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3214,Z6883,Z3214,Z3214⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4550,(R (R Z7494 u88 88) u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1392,(R Z5606 u124 124),Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6512,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,Z7027,Z3378,Z3378⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4782 u20 20) u124 124),Z7593,(R Z586 u10 10)⟩,⟨Z1606,(R (R Z5872 u56 56) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2712 49),(R Z6630 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3647,(R (R Z7109 u10 10) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z754 79),(R Z4991 u76 76),(R Z7714 u104 104),(R u79 Z754 79)⟩,⟨(R u102 Z1975 102),Z6099,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2956 113),(R Z6745 u10 10),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3878,(R (R Z7181 u82 82) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4241 u20 20) u56 56),(R Z7286 u82 82),(R u65 Z126 65)⟩,⟨Z1174,(R Z5246 u20 20),Z1174,Z1174⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z356,(R Z4682 u56 56),(R (R Z7515 u88 88) u104 104),Z356⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5707 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2537 113),Z6556,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R (R Z7050 u10 10) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),(R Z4857 u124 124),Z7629,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5999,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6660,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3707,(R Z7125 u10 10),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5044 u56 56) u76 76),(R Z7751 u104 104),(R u79 Z788 79)⟩,⟨Z2039,(R Z6132 u10 10),Z2039,Z2039⟩,⟨(R u63 Z3023 63),Z6781,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4020,(R (R Z7207 u82 82) u88 88),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4440,Z7352,(R Z188 u76 76)⟩,⟨(R Z1282 u90 90),(R Z5299 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2377,(R Z6370 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z6955 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4722 u56 56) u124 124),(R Z7544 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1497,Z5824,Z1497,Z1497⟩,⟨(R u113 Z2570 113),(R Z6580 u99 99),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3525,(R Z7072 u10 10),Z3525,Z3525⟩⟩,⟨⟨Z708,(R (R Z4901 u56 56) u124 124),Z7651,Z708⟩,⟨(R u100 Z1860 100),Z6027,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2823 63),Z6691,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3763,(R (R Z7144 u10 10) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R Z941 u20 20),(R Z5067 u20 20),(R (R Z7778 u99 99) u104 104),(R Z941 u20 20)⟩,⟨(R Z2133 u106 106),(R Z6163 u10 10),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3095,Z6817,Z3095,Z3095⟩,⟨(R Z4076 u76 76),(R Z7228 u82 82),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R Z7249 u82 82),(R u65 Z27 65)⟩,⟨(R Z1021 u88 88),Z5166,Z7836,(R Z1021 u88 88)⟩,⟨Z2238,(R Z6202 u82 82),Z2238,Z2238⟩,⟨Z3195,(R Z6855 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4510,Z7445,(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,(R Z5496 u56 56),Z1364,Z1364⟩,⟨Z2475,Z6442,Z2475,Z2475⟩,⟨Z3324,(R Z6985 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z512,Z4764,Z7567,Z512⟩,⟨(R u86 Z1541 86),Z5859,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6611,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3616,(R Z7097 u10 10),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4935 u20 20) u76 76) u124 124),Z7681,(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),(R Z6074 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2912,Z6730,Z2912,Z2912⟩,⟨Z3858,(R Z7166 u10 10),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4202 u20 20),(R Z7270 u82 82),(R u65 Z65 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5211 u20 20),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2300,(R Z6226 u82 82),Z2300,Z2300⟩,⟨Z3221,(R Z6888 u10 10),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z320 15),Z4632,(R Z7500 u88 88),(R u15 Z320 15)⟩,⟨(R u26 Z1397 26),Z5643,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2525 113),(R Z6535 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R (R Z7038 u10 10) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z590,(R Z4810 u56 56),(R Z7604 u99 99),Z590⟩,⟨Z1631,(R Z5958 u10 10),Z1631,Z1631⟩,⟨(R u113 Z2732 113),(R Z6636 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3663,(R Z7113 u10 10),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z759 15),(R Z5008 u76 76),Z7729,(R u15 Z759 15)⟩,⟨Z1980,(R (R Z6104 u10 10) u82 82),Z1980,Z1980⟩,⟨(R u42 Z2977 42),(R Z6751 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3882,(R (R Z7188 u82 82) u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4246 u20 20) u124 124),(R Z7290 u82 82),Z146⟩,⟨(R Z1180 u88 88),(R (R Z5256 u20 20) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2349 42),Z6334,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3248 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z366,Z4694,(R (R Z7524 u88 88) u104 104),Z366⟩,⟨Z1452,(R Z5730 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6563,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R Z7055 u10 10),Z3488,Z3488⟩⟩,⟨⟨Z669,Z4879,Z7633,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2787 102),Z6668,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3718,(R Z7129 u10 10),Z3718,Z3718⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5048 u56 56) u76 76),Z7755,(R Z810 u76 76)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z6142 u10 10) u104 104),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u127 Z3056 127),(R Z6794 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4036,(R (R Z7211 u82 82) u88 88),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4456,Z7359,(R u1 Z213 1)⟩,⟨Z1287,(R Z5303 u20 20),Z1287,Z1287⟩,⟨(R u102 Z2388 102),(R Z6382 u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R Z6964 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4730 u124 124),(R (R Z7548 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1503,Z5828,Z1503,Z1503⟩,⟨(R Z2593 u82 82),(R Z6587 u99 99),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3551,(R Z7081 u10 10),Z3551,Z3551⟩⟩,⟨⟨Z714,(R Z4906 u76 76),(R Z7658 u99 99),Z714⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),(R Z6034 u82 82),(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,⟨(R u127 Z2840 127),Z6698,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3769,(R Z7149 u10 10),Z3769,Z3769⟩⟩,⟨⟨Z951,(R Z5072 u20 20),(R Z7791 u99 99),Z951⟩,⟨(R u42 Z2138 42),(R Z6168 u10 10),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3126 63),Z6821,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4098 u76 76),(R Z7232 u82 82),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4112 u56 56) u76 76),(R Z7237 u82 82),(R u1 Z7 1)⟩,⟨Z965,Z5101,Z7812,Z965⟩,⟨(R u42 Z2147 42),(R (R Z6180 u82 82) u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3152 127),Z6827,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4470,(R Z7399 u88 88),(R u65 Z232 65)⟩,⟨(R u26 Z1295 26),(R (R (R Z5310 u20 20) u56 56) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2401,(R Z6396 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z6972,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4739 u76 76),(R Z7555 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1512 26),(R Z5833 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2610 49),(R Z6595 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3574,(R (R (R Z7086 u10 10) u88 88) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z719,(R (R Z4918 u56 56) u76 76),Z7666,Z719⟩,⟨(R Z1893 u38 38),(R Z6047 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6706,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3795,(R (R Z7154 u10 10) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4170,(R Z7254 u82 82),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R Z5180 u56 56),Z7848,(R Z1048 u22 22)⟩,⟨(R u42 Z2245 42),(R (R Z6208 u82 82) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3200,Z6869,Z3200,Z3200⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4536,Z7464,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1375,(R (R Z5506 u56 56) u124 124),Z1375,Z1375⟩,⟨Z2492,Z6470,Z2492,Z2492⟩,⟨Z3352,Z7000,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z531 15),(R Z4771 u20 20),Z7578,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5864 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2685 100),Z6618,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3633,(R Z7102 u10 10),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4964 u76 76) u124 124),Z7687,(R u79 Z746 79)⟩,⟨(R u102 Z1968 102),Z6084,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2940 113),(R Z6736 u10 10),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3864,(R Z7171 u10 10),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z88,(R Z4222 u20 20),(R (R Z7276 u82 82) u104 104),Z88⟩,⟨Z1129,(R (R Z5220 u20 20) u124 124),Z1129,Z1129⟩,⟨Z2319,(R Z6232 u82 82),Z2319,Z2319⟩,⟨Z3226,(R (R Z6894 u10 10) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z340 79),(R Z4642 u124 124),(R (R Z7505 u88 88) u104 104),(R u79 Z340 79)⟩,⟨(R u26 Z1406 26),(R Z5651 u56 56),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2530 113),(R Z6543 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R (R Z7043 u10 10) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),(R Z4836 u124 124),(R Z7614 u104 104),(R u15 Z622 15)⟩,⟨(R Z1654 u88 88),(R Z5974 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6643 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R Z7118 u10 10),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z764 15),(R Z5031 u76 76),(R Z7739 u99 99),(R u15 Z764 15)⟩,⟨Z2002,(R (R Z6116 u10 10) u88 88),Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6759 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3970,(R Z7197 u82 82),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4352,(R (R Z7313 u88 88) u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R Z5265 u20 20) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨Z2358,(R Z6354 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6934,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z378,Z4708,(R (R (R Z7532 u88 88) u99 99) u104 104),Z378⟩,⟨Z1478,Z5746,Z1478,Z1478⟩,⟨(R u49 Z2547 49),(R Z6570 u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7062 u10 10),Z3498,Z3498⟩⟩,⟨⟨(R Z694 u10 10),Z4894,Z7642,(R Z694 u10 10)⟩,⟨Z1782,Z6016,Z1782,Z1782⟩,⟨(R u102 Z2793 102),Z6679,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3739,(R Z7134 u10 10),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5054 u56 56) u76 76) u124 124),Z7763,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,(R Z6150 u10 10),Z2109,Z2109⟩,⟨Z3075,(R Z6804 u88 88),Z3075,Z3075⟩,⟨Z4048,(R Z7216 u82 82),Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u20 20),(R (R Z7241 u82 82) u104 104),(R u65 Z20 65)⟩,⟨Z1004,(R Z5135 u56 56),(R Z7824 u104 104),Z1004⟩,⟨(R u42 (R Z2159 u10 10) 42),(R Z6190 u82 82),(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,⟨(R u127 Z3163 127),(R Z6841 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z244,Z4496,(R Z7410 u88 88),Z244⟩,⟨(R u26 Z1303 26),(R Z5440 u56 56),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6418,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),Z6976,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z455,(R (R Z4748 u56 56) u76 76),(R Z7560 u88 88),Z455⟩,⟨(R u86 Z1528 86),(R Z5837 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2633 113),(R Z6599 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R (R Z7090 u10 10) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4925 u20 20) u76 76),(R Z7671 u104 104),(R u15 Z726 15)⟩,⟨(R u102 Z1900 102),Z6062,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2896,(R Z6713 u10 10),Z2896,Z2896⟩,⟨Z3811,(R Z7158 u10 10),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4178 u56 56),(R (R Z7260 u82 82) u99 99),(R u1 Z38 1)⟩,⟨(R u86 Z1057 86),(R Z5187 u56 56),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2252,(R Z6214 u82 82),Z2252,Z2252⟩,⟨Z3208,Z6877,Z3208,Z3208⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4544 u56 56),(R Z7489 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1388,Z5600,Z1388,Z1388⟩,⟨Z2503,Z6495,Z2503,Z2503⟩,⟨Z3372,(R Z7018 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R Z4778 u20 20),Z7587,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5869 u56 56) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6625,Z2700,Z2700⟩,⟨Z3642,(R Z7106 u10 10),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z750 79),(R Z4987 u76 76),Z7708,(R u79 Z750 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6091,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2952 113),(R Z6742 u10 10),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3874,(R Z7177 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4236 u20 20),(R Z7281 u82 82),(R u65 Z115 65)⟩,⟨Z1167,(R Z5243 u20 20),Z1167,Z1167⟩,⟨Z2339,Z6298,Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R Z6898 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4676,(R Z7511 u88 88),(R u79 Z346 79)⟩,⟨Z1425,(R Z5702 u56 56),Z1425,Z1425⟩,⟨(R u113 Z2534 113),Z6551,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z7047 u10 10) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),(R Z4847 u124 124),Z7624,(R u79 Z647 79)⟩,⟨Z1659,(R Z5994 u99 99),Z1659,Z1659⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6652 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3694,(R Z7122 u10 10),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z768 15),(R Z5035 u76 76),Z7747,(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),(R Z6126 u10 10),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6763 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z4000,(R (R Z7204 u82 82) u88 88),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4368,Z7331,(R u100 Z180 100)⟩,⟨Z1274,(R (R Z5289 u20 20) u56 56),Z1274,Z1274⟩,⟨(R u42 Z2367 42),(R Z6364 u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3257 127),(R Z6949 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4716 u124 124),(R (R Z7538 u88 88) u99 99),(R Z401 u104 104)⟩,⟨Z1494,(R Z5751 u56 56),Z1494,Z1494⟩,⟨(R u49 Z2551 49),(R (R Z6575 u99 99) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7069 u10 10),Z3517,Z3517⟩⟩,⟨⟨Z702,(R Z4898 u56 56),Z7647,Z702⟩,⟨(R Z1789 u36 36),Z6023,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6684,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3759,(R (R Z7140 u10 10) u99 99),Z3759,Z3759⟩⟩,⟨⟨Z917,(R Z5060 u20 20),Z7768,Z917⟩,⟨Z2128,(R Z6159 u10 10),Z2128,Z2128⟩,⟨Z3091,(R Z6811 u104 104),Z3091,Z3091⟩,⟨(R (R Z4056 u20 20) u76 76),(R Z7223 u82 82),(R (R Z4056 u20 20) u76 76),(R (R Z4056 u20 20) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R Z7246 u82 82),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5145 u56 56),(R Z7831 u104 104),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2212,(R (R Z6198 u82 82) u99 99),Z2212,Z2212⟩,⟨Z3175,Z6846,Z3175,Z3175⟩⟩,⟨⟨(R Z268 u22 22),(R Z4504 u56 56),Z7429,(R Z268 u22 22)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z5461 u56 56),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6432,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4753,(R Z7564 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1535 86),Z5856,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6604 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3613,(R (R Z7094 u10 10) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4932 u20 20) u76 76),Z7678,(R u15 Z734 15)⟩,⟨Z1923,(R Z6068 u99 99),Z1923,Z1923⟩,⟨(R (R Z2909 u88 88) u104 104),Z6721,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3823,(R Z7163 u10 10),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,(R (R Z7265 u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u86 Z1111 86),(R Z5192 u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2261,(R Z6220 u82 82),Z2261,Z2261⟩,⟨Z3215,(R (R Z6884 u10 10) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z300,Z4552,(R Z7496 u88 88),Z300⟩,⟨Z1393,Z5628,Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6514,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7030,Z3380,Z3380⟩⟩,⟨⟨(R Z587 u10 10),(R Z4783 u20 20),Z7595,(R Z587 u10 10)⟩,⟨Z1627,Z5943,Z1627,Z1627⟩,⟨(R u49 Z2719 49),(R Z6631 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7110 u10 10),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4999 u56 56) u76 76),(R Z7716 u104 104),(R u79 Z755 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6100,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6746 u10 10),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3879,(R Z7183 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4242 u20 20) u56 56),(R Z7287 u82 82),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R Z5247 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,(R Z6314 u99 99),Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R Z6905 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z359,(R Z4684 u56 56),(R Z7520 u88 88),Z359⟩,⟨(R (R Z1445 u76 76) u124 124),Z5726,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2538 113),Z6558,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3464,(R (R Z7051 u10 10) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z658 79),Z4858,Z7630,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6000,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2781,Z6663,Z2781,Z2781⟩,⟨Z3708,(R Z7126 u10 10),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5045 u76 76) u124 124),(R Z7752 u104 104),(R u79 Z792 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R Z6135 u10 10) u99 99),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3024 63),Z6783,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4028,(R (R (R Z7208 u82 82) u88 88) u104 104),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z194,Z4448,(R Z7353 u99 99),Z194⟩,⟨(R Z1283 u90 90),(R (R Z5300 u20 20) u56 56),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2378,(R Z6371 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z6957 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4724 u56 56) u124 124),(R Z7545 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1499,(R Z5825 u56 56),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z6582 u99 99),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R (R Z7075 u10 10) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z709,(R Z4902 u56 56),(R (R Z7653 u99 99) u104 104),Z709⟩,⟨(R u100 Z1864 100),Z6028,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2826 63),Z6694,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,(R (R Z7145 u10 10) u104 104),Z3764,Z3764⟩⟩,⟨⟨Z948,(R Z5069 u20 20),(R (R Z7781 u99 99) u104 104),Z948⟩,⟨(R Z2134 u106 106),(R Z6164 u10 10),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,Z6818,Z3096,Z3096⟩,⟨(R Z4078 u76 76),(R (R Z7229 u82 82) u99 99),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R (R Z7250 u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5167,Z7839,(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2240 u99 99),(R Z6203 u82 82),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3196,Z6859,Z3196,Z3196⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4512,(R Z7446 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R Z5500 u56 56),Z1366,Z1366⟩,⟨Z2476,Z6446,Z2476,Z2476⟩,⟨Z3325,Z6991,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z513 15),(R Z4765 u56 56),Z7568,(R u15 Z513 15)⟩,⟨Z1542,(R (R Z5860 u56 56) u124 124),Z1542,Z1542⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),Z6612,(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3618,(R (R Z7098 u10 10) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4936 u20 20) u76 76),Z7682,(R u79 Z742 79)⟩,⟨(R u102 Z1958 102),(R Z6075 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2914 49),(R (R Z6731 u10 10) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3859,(R Z7167 u10 10),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u20 20),(R (R Z7272 u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5214 u20 20),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2303,(R Z6227 u82 82),Z2303,Z2303⟩,⟨Z3222,(R Z6889 u10 10),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z328 79),Z4634,(R Z7501 u88 88),(R u79 Z328 79)⟩,⟨(R u26 Z1398 26),(R Z5644 u56 56),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2526 113),(R Z6536 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R (R (R Z7039 u10 10) u82 82) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z591 u10 10),(R Z4811 u124 124),Z7609,(R Z591 u10 10)⟩,⟨Z1644,(R Z5959 u10 10),Z1644,Z1644⟩,⟨(R u113 Z2733 113),(R Z6638 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3665,(R Z7114 u10 10),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5009 u56 56) u76 76),Z7730,(R u15 Z760 15)⟩,⟨Z1983,(R Z6106 u10 10),Z1983,Z1983⟩,⟨(R u26 Z2978 26),(R Z6752 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3883,(R Z7190 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4247 u20 20) u124 124),(R Z7291 u82 82),Z152⟩,⟨Z1181,(R Z5257 u20 20),Z1181,Z1181⟩,⟨Z2351,Z6336,Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z6912 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z369,Z4696,(R Z7526 u88 88),Z369⟩,⟨Z1468,Z5738,Z1468,Z1468⟩,⟨(R u49 Z2543 49),Z6564,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z7056 u10 10),Z3489,Z3489⟩⟩,⟨⟨Z671,(R Z4880 u56 56),(R Z7636 u104 104),Z671⟩,⟨Z1712,Z6007,Z1712,Z1712⟩,⟨(R u86 Z2788 86),Z6671,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3719,(R (R Z7130 u10 10) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5050 u76 76),Z7758,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R Z6143 u10 10) u104 104),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3057 127),(R Z6796 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4038 u56 56),(R (R Z7212 u82 82) u88 88),(R Z4038 u56 56),(R Z4038 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4458 u56 56),(R Z7368 u99 99),(R u65 Z221 65)⟩,⟨(R u26 Z1289 26),(R (R Z5305 u20 20) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u102 Z2389 102),(R Z6386 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),Z6966,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4732 u124 124),(R (R Z7549 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1504,(R Z5829 u56 56),Z1504,Z1504⟩,⟨Z2594,(R Z6588 u99 99),Z2594,Z2594⟩,⟨Z3563,(R (R Z7082 u10 10) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z715,(R Z4909 u76 76),(R Z7659 u99 99),Z715⟩,⟨(R (R u100 (R Z1869 u99 99) 100) u104 104),(R Z6035 u82 82),(R (R u100 (R Z1869 u99 99) 100) u104 104),(R (R u100 (R Z1869 u99 99) 100) u104 104)⟩,⟨(R u127 Z2841 127),Z6699,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3773,(R Z7150 u10 10),Z3773,Z3773⟩⟩,⟨⟨Z952,Z5089,(R Z7802 u104 104),Z952⟩,⟨(R u42 Z2139 42),(R Z6170 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3127 63),(R Z6822 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4100 u76 76),(R Z7233 u82 82),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33093 ok33093)
