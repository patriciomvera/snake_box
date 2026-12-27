import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450738220) (lf 57349) (lf 57349)) (node (lf 837765199679471754) (lf 1135002771931168814) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 1004396186532397094) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 990873288862040084) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187979) (lf 113260637093966) (lf 1187979) (lf 1187979)) (node (lf 4094074917) (lf 1008911882130030650) (lf 4094074917) (lf 4094074917)) (node (lf 9224371956933029609626) (lf 882810542673657912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 7748515307749944885286) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159239) (lf 981863889644453904) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 1080987069696573518) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369543845) (lf 972892981051457618) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 882808888037507132) (lf 3506487) (lf 3506487))) (node (node (lf 1319063) (lf 105557411659820) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 765693306889125908) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 107759119400968) (lf 16040714415) (lf 16040714415)) (lf 3260777))) (node (node (node (lf 1335431) (lf 837765199141748782) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 1135009369000722484) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241853525) (lf 972868785353195558) (lf 6241853525) (lf 6241853525)) (node (lf 8389501021) (lf 7231925407792333471780) (lf 8389501021) (lf 8389501021))) (node (node (lf 11745222791) (lf 1080983768276009050) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 927847081992372288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 972882535489667132) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 8117414162626811232298) (lf 3293443) (lf 3293443))) (node (node (lf 1946378251) (lf 123155771654172) (lf 1946378251) (lf 1946378251)) (node (lf 138551351550138) (lf 1008926177660452950) (lf 138551351550138) (lf 138551351550138)) (node (lf 1621357445551800420) (lf 120953259155548) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227973) (lf 945863680867319876) (lf 3227973) (lf 3227973))) (node (node (lf 1319069) (lf 109964048203820) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 972882532805312532) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 7748371182666264117268) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 11074183301) (lf 138549404860468) (lf 11074183301) (lf 11074183301)) (node (lf 131954281660560) (lf 1135020364117164084) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 1004411579963850794) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060608667254972) (lf 7748479277853414228004) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10134659219) (lf 1008892088101863440) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1117005970708299854) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 990899676537126980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490077) (lf 8707691962986127622194) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 837755298235498524) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 122605478772744) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 747687700647411720) (lf 15772246187) (lf 15772246187)) (lf 3244369)) (node (node (lf 1466531) (lf 138546787287084) (lf 1466531) (lf 1466531)) (node (lf 1663173) (lf 860285396368900132) (lf 1663173) (lf 1663173)) (node (lf 2023543) (lf 6936777493816350752788) (lf 2023543) (lf 2023543)) (lf 3539327))) (node (node (node (lf 1188959098322862084) (lf 1135009371618508858) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638579237) (lf 1135043453861691444) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272265) (lf 882810542271004722) (lf 15101272265) (lf 15101272265)) (node (lf 2056383) (lf 8707836070477622345764) (lf 2056383) (lf 2056383))) (node (node (lf 83418980840616371454885892) (lf 1008906381753237520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260044443) (lf 1117024662405972080) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 122608834904134) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 8117450199120411656248) (lf 3326247) (lf 3326247))) (node (node (lf 14832378013) (lf 963856087936303132) (lf 14832378013) (lf 14832378013)) (node (lf 1613893) (lf 115461539381256) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 846774590507466760) (lf 16175177957) (lf 16175177957)) (lf 3391835)) (node (node (lf 15503581351) (lf 7084387489496965791790) (lf 15503581351) (lf 15503581351)) (node (lf 1071978770998051014) (lf 945846088077295652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147497) (lf 7305757411287486660628) (lf 8121147497) (lf 8121147497)) (lf 1116982327450206224)))) (node (node (node (node (lf 548869) (lf 105564055535660) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 1135030263077634094) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 860290894061338662) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 6567788577942053109796) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286277) (lf 1117005968225271886) (lf 1286277) (lf 1286277)) (node (lf 1499191) (lf 1135017069743407162) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1004413779926663224) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018081) (lf 6936777505910978658346) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563860629) (lf 1134986279256752144) (lf 14563860629) (lf 14563860629)) (node (lf 35738221912093) (lf 123159664312404) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986815079) (lf 1004423677276291154) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 909830485801779260) (lf 3473723) (lf 3473723))) (node (node (lf 1269911) (lf 136347495333932) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 1004403881905946644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211049) (lf 1062968266563715080) (lf 7584211049) (lf 7584211049)) (lf 3195245))) (node (node (node (lf 1335443) (lf 123156980588590) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 1116998268757737524) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 105014501376038) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672121417788) (lf 801730900605157412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1187857) (lf 131956429054064) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1080969471202066496) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1062954528037240892) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 882798992432857130) (lf 3178761) (lf 3178761))) (node (node (lf 3959644171) (lf 783712102706954268) (lf 3959644171) (lf 3959644171)) (node (lf 532543) (lf 1117015867252473942) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 129755190755432) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 8117477228414757322822) (lf 3162439) (lf 3162439))) (node (node (lf 1581217) (lf 1135012667535654956) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 1004423673115541524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389599347) (lf 8707601874500905631764) (lf 8389599347) (lf 8389599347)) (lf 3424633))) (node (node (node (lf 1006706695) (lf 864791194952532022) (lf 1006706695) (lf 1006706695)) (node (lf 32439284424723) (lf 138546787287092) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 972882534281707562) (lf 1777753) (lf 1777753)) (node (lf 974959) (lf 8707709969688055742500) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 783705505637187600) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 131954818023508) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 122608700686404) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 882803390479368242) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280084) (lf 864776895999770652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559293) (lf 122606686879752) (lf 17248559293) (lf 17248559293)) (node (lf 62129722662957) (lf 846766893925957640) (lf 62129722662957) (lf 62129722662957)) (lf 3162451)) (node (node (lf 10773348927599370608674) (lf 1117012562409111596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15906611397) (lf 860290893927120932) (lf 15906611397) (lf 15906611397)) (node (lf 7986667575) (lf 7969795161945964691476) (lf 7986667575) (lf 7986667575)) (lf 89619861700624))) (node (node (node (lf 145136608681988) (lf 981890282822516800) (lf 145136608681988) (lf 145136608681988)) (node (lf 33538661834773) (lf 9298023804341949300790) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 909832140035276850) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 6936741474914936373286) (lf 1958111) (lf 1958111))) (node (node (lf 85771907383428) (lf 900825488254566416) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 981897974504915022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 945866978798223434) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 8707755016679445807160) (lf 3457325) (lf 3457325))) (node (node (lf 14832607389) (lf 1116978477548601372) (lf 14832607389) (lf 14832607389)) (node (lf 11953940565910645915652) (lf 122610311200776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 945857082320945160) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 1368229) (lf 9297996778346138517550) (lf 1368229) (lf 1368229)) (node (lf 8781650092016033906830) (lf 1004421475165995044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8120901689) (lf 8117414150532183326740) (lf 8120901689) (lf 8120901689)) (lf 783715955829489692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857706909740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 109963377033268) (lf 59927477723173) (lf 59927477723173)) (node (lf 5973385299) (lf 891817740720455718) (lf 5973385299) (lf 5973385299)) (node (lf 16980598971) (lf 6567806592340562624548) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 15033983060) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 1135030263882940474) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567303803656110108) (lf 1062950674377728056) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17248821441) (lf 7453313361573549899818) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139157) (lf 1080987065535823888) (lf 14564139157) (lf 14564139157)) (node (lf 68723570810925) (lf 1117012562409111636) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8707809062073997606972) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 123157516566572) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 882786897200971796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248952557) (lf 6125057704176870785044) (lf 17248952557) (lf 17248952557)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 102265520603188) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 119860189937716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 1062972118746890278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224653501) (lf 7305739405685070168100) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1187983) (lf 138553498820732) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 1008926176184057920) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 1004411581708681284) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 990885383489945642) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 109961632186396) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 9298276025712291807322) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 801722100888010760) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 1062960569982451786) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 131954818023468) (lf 1335331) (lf 1335331)) (node (lf 15772278987) (lf 1062954525352886292) (lf 15772278987) (lf 15772278987)) (node (lf 8389599285) (lf 7231871355800711905300) (lf 8389599285) (lf 8389599285)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 1135007172595253302) (lf 2617434119) (lf 2617434119)) (node (lf 92487031319405306755432466) (lf 123159932780596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 189124053770324) (lf 105014769811498) (lf 189124053770324) (lf 189124053770324)) (node (lf 2105595) (lf 8707745998485074772004) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 864770297587728400) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124557991190806554) (lf 123159665246294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 909835989198389318) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 7305757431078695960632) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 109961632448540) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 122608163454984) (lf 565315) (lf 565315)) (node (lf 13429734148749317144620) (lf 828753594659684360) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539287)) (node (node (lf 125355399856260) (lf 1117024657037197356) (lf 125355399856260) (lf 125355399856260)) (node (lf 129757137682628) (lf 1004410480049553444) (lf 129757137682628) (lf 129757137682628)) (node (lf 16712130743) (lf 7231952420594004721684) (lf 16712130743) (lf 16712130743)) (lf 864780748316999696))) (node (node (node (lf 1171595) (lf 1135012670153392192) (lf 1171595) (lf 1171595)) (node (lf 3557187605) (lf 123157516812342) (lf 3557187605) (lf 3557187605)) (node (lf 104575551798932480008470554) (lf 1004421476105519154) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 6936804525309719674918) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 927851484065415184) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026797) (lf 1135020364117213262) (lf 35738222026797) (lf 35738222026797)) (node (lf 893029) (lf 990902975072010314) (lf 893029) (lf 893029)) (node (lf 3440943) (lf 8117540271112959230008) (lf 3440943) (lf 3440943))) (node (node (lf 778273) (lf 1080987066341130268) (lf 778273) (lf 778273)) (node (lf 15369543813) (lf 129755190755336) (lf 15369543813) (lf 15369543813)) (node (lf 7584210991) (lf 1062950674377408520) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 12349391012) (lf 1117002670428586030) (lf 12349391012) (lf 12349391012)) (node (lf 1728595) (lf 105014367158308) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 8117450179329202356244) (lf 141303956054201) (lf 141303956054201)) (lf 864780749122306076)))) (node (node (node (node (lf 1335429) (lf 136352529055788) (lf 1335429) (lf 1335429)) (node (lf 1351139265865949220) (lf 109963645501492) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 5704933445) (lf 945860936248999974) (lf 5704933445) (lf 5704933445)) (node (lf 16846250171) (lf 8117333094534983532580) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 138549404860500) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 123158725656640) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 1004411581171810364) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 8707691958588081111082) (lf 3195139) (lf 3195139))) (node (node (lf 118759605059732) (lf 837755296490553372) (lf 118759605059732) (lf 118759605059732)) (node (lf 139101174472891) (lf 138553498501204) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 118760074444888) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 8707854098070271393852) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 102260219002924) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490503876) (lf 909808494965243924) (lf 13490503876) (lf 13490503876)) (node (lf 942131) (lf 6936714443421567451156) (lf 942131) (lf 942131)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 15033720884) (lf 4630814725) (lf 4630814725)) (node (lf 12953444497) (lf 138551887888436) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415303) (lf 882810541734133802) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606910140) (lf 8707691955289546227748) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5570207763) (lf 1135043456478969976) (lf 5570207763) (lf 5570207763)) (node (lf 1515703) (lf 9298276011418640646208) (lf 1515703) (lf 1515703)) (node (lf 1153045214564942040) (lf 945863686705791044) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326229) (lf 7231952437086679138354) (lf 3326229) (lf 3326229))) (node (node (lf 12550627467) (lf 900819991501651996) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 9298276037806919712880) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 945837291111350280) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 1062970465587101788) (lf 3260747) (lf 3260747))) (node (node (lf 417827) (lf 119852807913516) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1004393987374891044) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389304373) (lf 6936741465019331723284) (lf 8389304373) (lf 8389304373)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 981886984287633466) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 136354475212852) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136903762043081) (lf 860288695843356722) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105535) (lf 8707773020082839044132) (lf 2105535) (lf 2105535))) (node (node (lf 10182836931262867980292) (lf 1116971880478572560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399583387) (lf 1135026966287581274) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 1004421477447696454) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 846777891995222072) (lf 3162407) (lf 3162407))) (node (node (lf 14832345243) (lf 1135017067730141212) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 108858027065352) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 846770192460890120) (lf 139104396091627) (lf 139104396091627)) (lf 3277145)) (node (node (lf 10847144907794593103878) (lf 123156979679278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214671) (lf 909832139095752740) (lf 5302214671) (lf 5302214671)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943)) (lf 123154966274064))) (node (node (node (lf 11476787339) (lf 15034024131) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1135030263614505014) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 1062954527366152242) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 7231970444888118886438) (lf 8658034801) (lf 8658034801))) (node (node (lf 1499287) (lf 1117002668415320080) (lf 1499287) (lf 1499287)) (node (lf 33539064504349) (lf 9298122896727891165262) (lf 33539064504349) (lf 33539064504349)) (node (lf 827429) (lf 122609103339594) (lf 827429) (lf 827429)) (node (lf 3162419) (lf 1062950674377801784) (lf 3162419) (lf 3162419))) (node (node (lf 188431) (lf 109962840096812) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 1004392886789505044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 103361072824328) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 58827026554891) (lf 981880382318870574) (lf 58827026554891) (lf 58827026554891)) (node (lf 102158438020456222141603906) (lf 1062954526426628132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315055288) (lf 7969939277134040809492) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 123156242333724))))) (node (node (node (node (node (lf 90117) (lf 10939170860) (lf 90117) (lf 90117)) (node (lf 1053944579064422562) (lf 9150548926545760272430) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 860285396503117862) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332411) (lf 8707854076080038838292) (lf 8255332411) (lf 8255332411))) (node (node (lf 1286283) (lf 123159127375907) (lf 1286283) (lf 1286283)) (node (lf 4094074901) (lf 9298023806540972556346) (lf 4094074901) (lf 4094074901)) (node (lf 9224371956382669815962) (lf 1004410481391730744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050849) (lf 8707836071577133973542) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642887) (lf 123154966675472) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977645) (lf 1117015866715603022) (lf 35738221977645) (lf 35738221977645)) (node (lf 129757741613220) (lf 972892974609006674) (lf 129757741613220) (lf 129757741613220)) (node (lf 3359035) (lf 8707746011679214305340) (lf 3359035) (lf 3359035))) (node (node (lf 1319055) (lf 13422198828) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 1004396185324437524) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 1062957271447273480) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309929))) (node (node (node (lf 1204363) (lf 864786796906020910) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 109964048203828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973385285) (lf 1004421475300212774) (lf 5973385285) (lf 5973385285)) (node (lf 8389500989) (lf 7305712384087305895972) (lf 8389500989) (lf 8389500989))) (node (node (lf 13892706439) (lf 1117012565295038554) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 1008919579114192960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 990896933999181884) (lf 139103322218653) (lf 139103322218653)) (node (lf 3318163) (lf 846770195413827626) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 1116978477548273692) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 9150566962934502342742) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1621361843598311524) (lf 122610311299164) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260741) (lf 990899677141106756) (lf 3260741) (lf 3260741))) (node (node (lf 12953329821) (lf 105558753935404) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 1004421474092253204) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 7969732111551181389844) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 138546787147828) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 119852807913524) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 909832139498405930) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 7969840206738331500580) (lf 1056891) (lf 1056891))) (node (node (lf 10403094675) (lf 109960826814480) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1135020369217814606) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 1004423676336767044) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 8117414167024857743410) (lf 3522845) (lf 3522845))) (node (node (lf 51129237069845) (lf 1008908581581832220) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705568800) (lf 105014366601224) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224444023324234301610) (lf 765702099425329160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260753)) (node (node (lf 1351717) (lf 123159664312364) (lf 1351717) (lf 1351717)) (node (lf 15906611403) (lf 1004400584444756004) (lf 15906611403) (lf 15906611403)) (node (lf 8121147495) (lf 7231925398996240449556) (lf 8121147495) (lf 8121147495)) (lf 10939293740))) (node (node (node (lf 1188959098322862084) (lf 109964049014848) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638579221) (lf 900822192269770806) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711950553) (lf 1004410480989077554) (lf 16711950553) (lf 16711950553)) (node (lf 2023663) (lf 990882084955062308) (lf 2023663) (lf 2023663))) (node (node (lf 10182981059645553156100) (lf 9150404794865009737744) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 7010609527555859234970) (lf 1135039060915486832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 1062958376529264710) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 882806689014251576) (lf 3162411) (lf 3162411))) (node (node (lf 12684861589) (lf 981870486714220572) (lf 12684861589) (lf 12684861589)) (node (lf 1459221260487139394) (lf 118760074313736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980517101) (lf 846777889042399240) (lf 16980517101) (lf 16980517101)) (lf 3440987)) (node (node (lf 12282290311) (lf 900822191732899886) (lf 12282290311) (lf 12282290311)) (node (lf 999912930287337614) (lf 1004418176631062564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440295481) (lf 7453331363877431509012) (lf 66528440295481) (lf 66528440295481)) (lf 1116999919636250640)))) (node (node (node (node (lf 90119) (lf 13423108140) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 9298239972726016966702) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 1004406082137194534) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 6936723459416915230756) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771571773572) (lf 1135020366734786638) (lf 85771571773572) (lf 85771571773572)) (node (lf 31339772796967) (lf 981886979388637242) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1004418177973239864) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 6936804527508742930474) (lf 17249018049) (lf 17249018049))) (node (node (lf 14564139159) (lf 1008923973939544080) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311917) (lf 1135024762163740756) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 115461539561554) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 7969939299124273365052) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 138546787024940) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 860290892853379092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194665) (lf 120953259130888) (lf 7584194665) (lf 7584194665)) (lf 3244397))) (node (node (node (lf 7158066364012550996100) (lf 1080959579020197934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1135012667535654964) (lf 16040452267) (lf 16040452267)) (node (lf 6241820693) (lf 122606687420454) (lf 6241820693) (lf 6241820693)) (node (lf 139105067180221) (lf 8707664933691781955620) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1140973577) (lf 131956428636227) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 1116998268757901376) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 1062972120223285308) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 8707746001783609655338) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 1008901984511967260) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1135030265761988694) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 129749620686943) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 8707854103567829532742) (lf 3211591) (lf 3211591))) (node (node (lf 1843361) (lf 113263120072748) (lf 1843361) (lf 1843361)) (node (lf 12175328519691862294538) (lf 105013293416468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121114709) (lf 6567788569145960087572) (lf 8121114709) (lf 8121114709)) (lf 3449251))) (node (node (node (lf 1543577607) (lf 981884785264377910) (lf 1543577607) (lf 1543577607)) (node (lf 63225878437907) (lf 123159664312372) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526426882133) (lf 972870984376451114) (lf 66526426882133) (lf 66526426882133)) (node (lf 974943) (lf 7748515306650433257508) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 1008901983706660880) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 136352864600148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 1062957277017636932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 990889781536456754) (lf 3490079) (lf 3490079))) (node (node (lf 10478164998020239958042) (lf 1008911880116764700) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526433) (lf 105014769303560) (lf 12953526433) (lf 12953526433)) (node (lf 68727060930605) (lf 882795691481792520) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)) (node (node (lf 10773348923200854310916) (lf 131956428636204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1810629) (lf 1004406082002976804) (lf 1810629) (lf 1810629)) (node (lf 16712130803) (lf 801722104512135188) (lf 16712130803) (lf 16712130803)) (lf 89619861766160))) (node (node (node (lf 1138699) (lf 123158188548160) (lf 1138699) (lf 1138699)) (node (lf 4094074931) (lf 123158725574710) (lf 4094074931) (lf 4094074931)) (node (lf 51133398278219) (lf 1004413779524010034) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 8707628905994274553894) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 864770298930003984) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 123159127425102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 860261) (lf 1004418179181199434) (lf 860261) (lf 860261)) (node (lf 3506477) (lf 7969903268128231079992) (lf 3506477) (lf 3506477))) (node (node (lf 8117414157133615939732) (lf 1134992876326518812) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910645915652) (lf 12818645000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211051) (lf 972878680487821320) (lf 7584211051) (lf 7584211051)) (lf 3277149)) (node (node (lf 12416508069) (lf 864786791604420654) (lf 12416508069) (lf 12416508069)) (node (lf 7583948817) (lf 990896932388569124) (lf 7583948817) (lf 7583948817)) (node (lf 66527500640313) (lf 846758100785922068) (lf 66527500640313) (lf 66527500640313)) (lf 89620667072540)))) (node (node (node (node (lf 1106053) (lf 15033720876) (lf 1106053) (lf 1106053)) (node (lf 1351112876580225060) (lf 100061195714612) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 51132995625029) (lf 891803992060379174) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 6789167521225479897124) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 131948912214051) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 927851487286640704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567320846287716380) (lf 1062972119954849848) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9482761497348356702400) (lf 7969822195638356869162) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14564139169) (lf 1117015862554853392) (lf 14564139169) (lf 14564139169)) (node (lf 68723570810909) (lf 1135026961187029076) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 8117540273311982485564) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 1116992771199516716) (lf 1564823) (lf 1564823)) (node (lf 119310502125765) (lf 1004410478975811604) (lf 119310502125765) (lf 119310502125765)) (node (lf 140753663541484) (lf 6272631656766815633428) (lf 140753663541484) (lf 140753663541484)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 105564055535668) (lf 4630585349) (lf 4630585349)) (node (lf 1581231) (lf 15034023988) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215151126) (lf 860285396771553322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224522429) (lf 7969822192339821985828) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319057) (lf 1117024657037197347) (lf 1319057) (lf 1319057)) (node (lf 12953526455) (lf 1080987068757049408) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 909834889686761540) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 8707854088174666743850) (lf 3178773) (lf 3178773))) (node (node (lf 14698127515) (lf 123155771719708) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1117024664016584816) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 828743699054886920) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 8117540285406610391122) (lf 3162443) (lf 3162443))) (node (node (lf 303139) (lf 136352864600108) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 1062930883168428052) (lf 13893197963) (lf 13893197963)) (node (lf 8121000021) (lf 7748380189865518874644) (lf 8121000021) (lf 8121000021)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 864793393975787578) (lf 4765048839) (lf 4765048839)) (node (lf 133602945163411) (lf 1117012562409111604) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709622509769) (lf 93465468461098) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105591) (lf 8117459195324550135844) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 109960826880016) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1117010368754810966) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 909835982755938374) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 7453331383668640809016) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186389) (lf 123158725361692) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 107764957872136) (lf 581699) (lf 581699)) (node (lf 13429788193594314407980) (lf 846767993437601800) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178841)) (node (node (lf 1368103) (lf 1135039055815114796) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 891817740586237988) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 7305739396888977145876) (lf 16577880279) (lf 16577880279)) (lf 109964250185744))) (node (node (node (lf 1269899) (lf 113263121031246) (lf 1269899) (lf 1269899)) (node (lf 33538930286629) (lf 1135007169977679926) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 7305739406784581795878) (lf 8658067577) (lf 8658067577))) (node (node (lf 10256777044238822162438) (lf 109960827142160) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738222026781) (lf 8043744299713359953998) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1004423676739420234) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 972878681561825336) (lf 3457327) (lf 3457327))) (node (node (lf 221207) (lf 1117015863360159772) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 129749620613128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 882808885621522440) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 1400875) (lf 1135017068938100782) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 90166933577764) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200477912) (lf 882786897804951572) (lf 140754200477912) (lf 140754200477912)) (lf 927831143905607708)))) (node (node (node (node (lf 1597573) (lf 138549404860460) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 102260219002932) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 945847187588923430) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 765702103586127908) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 138551552344148) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 1080973874617516096) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 909832140706365500) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 7231970447087142141994) (lf 3219847) (lf 3219847))) (node (node (lf 118759605141654) (lf 864776894657429532) (lf 118759605141654) (lf 118759605141654)) (node (lf 139100906021021) (lf 1117024657037197396) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108016365720617126) (lf 118754235899992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 1062952873401057340) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 123157785034796) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 1004413777510744084) (lf 118760746303684) (lf 118760746303684)) (node (lf 7718199347) (lf 7231862348601457147924) (lf 7718199347) (lf 7718199347)) (lf 3506545))) (node (node (node (lf 1220741) (lf 131952334995508) (lf 1220741) (lf 1220741)) (node (lf 1581201) (lf 113255335444532) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 882798991828877354) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606779068) (lf 7231970443788607258660) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5570224147) (lf 1135043458626453624) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 113263120121934) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976714764448) (lf 945863680263340100) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227927) (lf 7305739413381651562546) (lf 3227927) (lf 3227927))) (node (node (lf 14698111115) (lf 819740899725983772) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 122606687084582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943787) (lf 990873288056143880) (lf 16040943787) (lf 16040943787)) (lf 3342667)) (node (node (lf 1351843) (lf 15033073708) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 860280998322323492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172049240148) (lf 7231889370199221420052) (lf 13724936103172049240148) (lf 13724936103172049240148)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 123157785894970) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376418857106) (lf 138553498501172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564384969) (lf 1004403883919212594) (lf 14564384969) (lf 14564384969)) (node (lf 2056439) (lf 7969939285930133831716) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046450943836164) (lf 1134986279256490000) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 131956429357168) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 990900776048754758) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8707709980683172020280) (lf 3211559) (lf 3211559))) (node (node (lf 10805813397) (lf 927827290783072284) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 122608834625544) (lf 1630403) (lf 1630403)) (node (lf 16175177963) (lf 882798990016725000) (lf 16175177963) (lf 16175177963)) (lf 3293529)) (node (node (lf 10847144912192639614982) (lf 1116988373152989230) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 909817291058266148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 828743702276407316) (lf 16577650871) (lf 16577650871)) (lf 123156242235408))) (node (node (node (lf 13624270987) (lf 131954818441328) (lf 13624270987) (lf 13624270987)) (node (lf 3825639461) (lf 9298276005921082507318) (lf 3825639461) (lf 3825639461)) (node (lf 9224371956933029675210) (lf 1062947375842844722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 8117414160427787976742) (lf 8658034753) (lf 8658034753))) (node (node (lf 1761431) (lf 1135017066924834832) (lf 1761431) (lf 1761431)) (node (lf 68723570860085) (lf 1008926177123582030) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 1062960575552520266) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 7748515319844572790844) (lf 3277107) (lf 3277107))) (node (node (lf 516111) (lf 123156979630124) (lf 516111) (lf 516111)) (node (lf 12027736550504384708614) (lf 860278798225293332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 1062952873400696840) (lf 16040943823) (lf 16040943823)) (lf 3178857)) (node (node (lf 90068884478223274941366282) (lf 123156979941422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 1062939679261450276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200232120) (lf 8117513229723985657876) (lf 140754200232120) (lf 140754200232120)) (lf 1080953531236483100))))) (node (node (node (node (node (lf 155653) (lf 100066497314860) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 1080987067549089838) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 1004400584578973734) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255266907) (lf 1062930883168501780) (lf 8255266907) (lf 8255266907))) (node (node (lf 1187973) (lf 123159128072270) (lf 1187973) (lf 1187973)) (node (lf 3557072917) (lf 123158725607482) (lf 3557072917) (lf 3557072917)) (node (lf 1810525) (lf 891813887665029176) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 1062940778773151782) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429905047) (lf 1080943082922999824) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 1135030265225117774) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 1004421478253002834) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7748524327043827548220) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 5637570604) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 860285395295158292) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 111057654333448) (lf 1974385) (lf 1974385)) (lf 3342697))) (node (node (node (lf 1335435) (lf 95668451049518) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 105558753935412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973385237) (lf 990896932522786854) (lf 5973385237) (lf 5973385237)) (node (lf 8389369917) (lf 7969795170742057713700) (lf 8389369917) (lf 8389369917))) (node (node (lf 13892968591) (lf 1135026963804553306) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 981890277923520576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1004423675799896124) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 8707709972986590625834) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 1134992876326191132) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 9298140915524447191126) (lf 138551150198940) (lf 138551150198940)) (node (lf 1621361844068098150) (lf 1062970465587028060) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293509) (lf 8707854102468317904964) (lf 3293509) (lf 3293509))) (node (node (lf 15100813469) (lf 123158187737132) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 990896931314827284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 8117306064141126238228) (lf 16309182643) (lf 16309182643)) (lf 3342709))) (node (node (node (lf 13221798021) (lf 138551552344116) (lf 13221798021) (lf 13221798021)) (node (lf 32439284441139) (lf 15033073716) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 945849386612178986) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056863) (lf 8117414159328276348964) (lf 1056863) (lf 1056863))) (node (node (lf 12013707411) (lf 123154966347792) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 119860189937748) (lf 2039993) (lf 2039993)) (node (lf 876645) (lf 107764958167108) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 846774593460338738) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 9297996768450533867548) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559225) (lf 122606552645640) (lf 12953559225) (lf 12953559225)) (node (lf 1941613) (lf 801730896981164040) (lf 1941613) (lf 1941613)) (lf 3293521)) (node (node (lf 29140078338053) (lf 1117010363385823276) (lf 29140078338053) (lf 29140078338053)) (node (lf 1810635) (lf 860288694903832612) (lf 1810635) (lf 1810635)) (node (lf 8121147479) (lf 7305712375291212873748) (lf 8121147479) (lf 8121147479)) (lf 15033720899))) (node (node (node (lf 145136138895364) (lf 927847087293972544) (lf 145136138895364) (lf 145136138895364)) (node (lf 3825639475) (lf 900825490804703286) (lf 3825639475) (lf 3825639475)) (node (lf 16711885001) (lf 891817741525762098) (lf 16711885001) (lf 16711885001)) (node (lf 2023647) (lf 8707854084876131860516) (lf 2023647) (lf 2023647))) (node (node (lf 10537312403) (lf 900822189719633936) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 1135043458961997944) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 1062958370959122502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375405) (lf 8707746009480191049784) (lf 3375405) (lf 3375405))) (node (node (lf 14832345237) (lf 123155771981852) (lf 14832345237) (lf 14832345237)) (node (lf 1459212463387459588) (lf 122610042732552) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980484325) (lf 882806686598234120) (lf 16980484325) (lf 16980484325)) (lf 3473755)) (node (node (lf 15503646887) (lf 8043618181331607306286) (lf 15503646887) (lf 15503646887)) (node (lf 1071978770998050958) (lf 972882533879054372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121032793) (lf 7748479269057321205780) (lf 8121032793) (lf 8121032793)) (lf 1134996725959720976)))) (node (node (node (node (lf 155655) (lf 13423370284) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 837769590141796404) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 882810541465698342) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 747687705076613156) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 119857706909780) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 123157785247802) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 1004421476508172344) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 7231952432688632627242) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416458901) (lf 9150548910053085855760) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311901) (lf 123159932780628) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 115455701016658) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 8117513251714218213436) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 864791188308672556) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 1004406080929234964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242088) (lf 1062970465587003400) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260781))) (node (node (node (lf 1089541) (lf 1116988376039227438) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 113263120072756) (lf 11745419407) (lf 11745419407)) (node (lf 5704818709) (lf 1062954526560845862) (lf 5704818709) (lf 5704818709)) (node (lf 139105067049149) (lf 6936804524210208047140) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214731785) (lf 136354475565176) (lf 2214731785) (lf 2214731785)) (node (lf 66524279136309) (lf 1135012667535818816) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 891820491177246788) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 8117459198623085019178) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 837755296490618908) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 1117015867520909402) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 129757338239080) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 1062958370959196230) (lf 3227975) (lf 3227975))) (node (node (lf 15100813457) (lf 13422460972) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 81370840555540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389599333) (lf 6789149498030877360148) (lf 8389599333) (lf 8389599333)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 123157517459510) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 1117010363385823284) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1549304248486510676) (lf 990885382885965866) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 909407) (lf 8117450188125295378468) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 819734300642934800) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 138551887888468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 8707854092572713254962) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020038606868) (lf 9298023790048298139676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559289) (lf 122607492284424) (lf 17248559289) (lf 17248559289)) (node (lf 68726792429613) (lf 90166933094408) (lf 68726792429613) (lf 68726792429613)) (lf 3277139)) (node (node (lf 10773348927598900822020) (lf 136354475212844) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1941701) (lf 882810541331480612) (lf 1941701) (lf 1941701)) (node (lf 16712130791) (lf 8707664924895688933396) (lf 16712130791) (lf 16712130791)) (lf 819744752043212816))) (node (node (node (lf 2885902347) (lf 1080969474624847936) (lf 2885902347) (lf 2885902347)) (node (lf 29140480991253) (lf 1117002670965456950) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978123) (lf 1004418177570586674) (lf 67626206978123) (lf 67626206978123)) (node (lf 1827007) (lf 6789203551122010554406) (lf 1827007) (lf 1827007))) (node (node (lf 5838659603) (lf 1008911879311458320) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 1080977167783460942) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 972888583004946506) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 7969939296925250109496) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 1008923974744850460) (lf 270363) (lf 270363)) (node (lf 15369576645) (lf 6980100104) (lf 15369576645) (lf 15369576645)) (node (lf 7584211047) (lf 990893079265738760) (lf 7584211047) (lf 7584211047)) (lf 3318163)) (node (node (lf 1515687) (lf 109962840408110) (lf 1515687) (lf 1515687)) (node (lf 22549495886) (lf 990882084351082532) (lf 22549495886) (lf 22549495886)) (node (lf 113643749955258445145505848) (lf 8707709960891962720276) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 819744752848519196)))) (node (node (node (node (lf 1138821) (lf 15033983020) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059428) (lf 1135007169977434164) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6241820755) (lf 1004411579695415334) (lf 6241820755) (lf 6241820755)) (node (lf 16846315707) (lf 6936741473815424745508) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 131952334995540) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 109964048367680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287667228) (lf 882810542942093372) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3162371) (lf 8117396148228301717546) (lf 3162371) (lf 3162371))) (node (node (lf 101165808402580) (lf 1135030261064368144) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570745373) (lf 131956428636244) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 990910678095855704) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 972880880585080892) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 864793387331960876) (lf 1826967) (lf 1826967)) (node (lf 118760746303684) (lf 1004411578487455764) (lf 118760746303684) (lf 118760746303684)) (node (lf 1990771) (lf 6567779561946705330196) (lf 1990771) (lf 1990771)) (lf 3408241))) (node (node (node (lf 2483200005) (lf 13086916660) (lf 2483200005) (lf 2483200005)) (node (lf 1433745) (lf 131954818023476) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215052822) (lf 1004403883382341674) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104127525053) (lf 8117396144929766834212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1204243) (lf 1117024659922944112) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1117015865776078912) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 909834883244310596) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 1062942977796407338) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 1116978477548339228) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1135039062526099568) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 846758097832804360) (lf 15906726091) (lf 15906726091)) (node (lf 3195211) (lf 1062964968028962898) (lf 3195211) (lf 3195211))) (node (node (lf 319523) (lf 138551887888428) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 1062972117538930708) (lf 15772377291) (lf 15772377291)) (node (lf 8120999989) (lf 8707610881700160389140) (lf 8120999989) (lf 8120999989)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 927843788759089210) (lf 11208351879) (lf 11208351879)) (node (lf 837769598262853778) (lf 1135026961187029044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930391) (lf 122606955855914) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 891802893152731172) (lf 2105583) (lf 2105583))) (node (node (lf 46731190509573) (lf 79170474770448) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 123159933681754) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 1004413780866187334) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 7969840217733447778360) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230805) (lf 1080973872201596956) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 122608700391432) (lf 614467) (lf 614467)) (node (lf 13429788191944845590572) (lf 1062940778772611080) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211609)) (node (node (lf 30239724199943) (lf 1135043453861691436) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302214727) (lf 891802892548751396) (lf 5302214727) (lf 5302214727)) (node (lf 16577880247) (lf 7453313349478921994260) (lf 16577880247) (lf 16577880247)) (lf 89619862028304))) (node (node (node (lf 1400971) (lf 13423108180) (lf 1400971) (lf 1400971)) (node (lf 33538930286613) (lf 1008923976489680950) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 105015306682418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 7969822193439333613606) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237139) (lf 963880281084444688) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 1008923978100293710) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 111063493050442) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 8707836081472738623544) (lf 3506479) (lf 3506479))) (node (node (lf 221199) (lf 1135030261869674524) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 860277698713649172) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 909830483788398600) (lf 16175194347) (lf 16175194347)) (lf 3228003)) (node (node (lf 32438747504683) (lf 927837186387722286) (lf 32438747504683) (lf 32438747504683)) (node (lf 47834460741651) (lf 122606553202724) (lf 47834460741651) (lf 47834460741651)) (node (lf 140754200477880) (lf 8707745989688981749780) (lf 140754200477880) (lf 140754200477880)) (lf 89620667334684)))) (node (node (node (node (lf 1138823) (lf 95668450787374) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 123157785034804) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933397) (lf 1004418176765280294) (lf 5704933397) (lf 5704933397)) (node (lf 2072701) (lf 6789203550022498926628) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 123159664943190) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1117002671636545600) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1004413780195098684) (lf 139103053766813) (lf 139103053766813)) (node (lf 3252619) (lf 7453331375972059414570) (lf 3252619) (lf 3252619))) (node (node (lf 118759605141652) (lf 109961632120860) (lf 118759605141652) (lf 118759605141652)) (node (lf 139101174472861) (lf 1135039055815114836) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642343) (lf 1062968272133914712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178821) (lf 909834883848290372) (lf 3178821) (lf 3178821))) (node (node (lf 4362346525) (lf 1116994970222805036) (lf 4362346525) (lf 4362346525)) (node (lf 14497161414) (lf 945860935041040404) (lf 14497161414) (lf 14497161414)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275)) (lf 3539313))) (node (node (node (lf 1351813) (lf 136352529055796) (lf 1351813) (lf 1351813)) (node (lf 1974465) (lf 123159127375924) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 891817740988891178) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 7305757420083579682852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3422773267) (lf 900805697044971536) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 981897981886939214) (lf 16711622839) (lf 16711622839)) (node (lf 9445746397716005191840) (lf 1004418178778546244) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375389) (lf 7969822200036403380274) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 7084387479601361141788) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 122608834625599) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 81370839941128) (lf 16846250187) (lf 16846250187)) (lf 3178833)) (node (node (lf 1368227) (lf 131948912214060) (lf 1368227) (lf 1368227)) (node (lf 14832722117) (lf 765702102982148132) (lf 14832722117) (lf 14832722117)) (node (lf 13724918085474065219636) (lf 765693307493105684) (lf 13724918085474065219636) (lf 13724918085474065219636)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1080966176089964602) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 1117024657037197364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 860290894866645042) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 8117513238520078680100) (lf 2056431) (lf 2056431))) (node (node (lf 10182981059645553156114) (lf 7084369458605781860368) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 102816351084699) (lf 136354475868280) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1004423676470984774) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 7748515317645549535288) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682645) (lf 8043708243428550230044) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 111063492804616) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 1062942977795899400) (lf 16980484331) (lf 16980484331)) (lf 3342681)) (node (node (lf 12282355879) (lf 1135002771930906670) (lf 12282355879) (lf 12282355879)) (node (lf 113813078204559) (lf 1004413778584485924) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 8707691946493453205524) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 123154966536208))) (node (node (node (lf 11476885643) (lf 136352865214584) (lf 11476885643) (lf 11476885643)) (node (lf 3825639445) (lf 900825491073138746) (lf 3825639445) (lf 3825639445)) (node (lf 8191345281055680184474) (lf 860290895269298232) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 846767996390572070) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 927820693713305616) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 9150566958536455831630) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 1062960569982378058) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 7969876248729490063420) (lf 3424565) (lf 3424565))) (node (node (lf 86441664369572614215221262) (lf 100059182432300) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 1004393986301149204) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 909834881834975240) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 90068884532266470469812234) (lf 1080959575597416494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 1062972118612672548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 945837292588253204) (lf 2056315) (lf 2056315)) (lf 1116982328255512604))))) (node (node (node (node (node (lf 286725) (lf 102265520603180) (lf 286725) (lf 286725)) (node (lf 1053944578863022218) (lf 1117015864568119342) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1004403883113906214) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255266875) (lf 6272640672762163413028) (lf 8255266875) (lf 8255266875))) (node (node (lf 1286289) (lf 123159127375939) (lf 1286289) (lf 1286289)) (node (lf 93089501971846011145191444) (lf 1117002671233892410) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725718605909) (lf 1004411580903374904) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018097) (lf 6789203553321033809962) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416376981) (lf 1116971880478834704) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311925) (lf 981902372551442516) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 990907373118521426) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 8117459208518689669180) (lf 3440955) (lf 3440955))) (node (node (lf 1826977) (lf 15032811564) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 1004400583371014164) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211053) (lf 990907372917112840) (lf 7584211053) (lf 7584211053)) (lf 3178861))) (node (node (node (lf 1597579) (lf 981880387217866798) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 123158187737140) (lf 11745452199) (lf 11745452199)) (node (lf 6241820741) (lf 1004423674323501094) (lf 6241820741) (lf 6241820741)) (node (lf 68726792364093) (lf 8117369123332002562084) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7600842263877932630150) (lf 131956428636195) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 123158187900992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 105015977771068) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3350935) (lf 8117450191423830261802) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 6862972507520915324956) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550108) (lf 1080987070233444438) (lf 138551351550108) (lf 138551351550108)) (node (lf 1621361844068098148) (lf 1062972122370768988) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3342661) (lf 1062957271447568452) (lf 3342661) (lf 3342661))) (node (node (lf 1319057) (lf 1116998268757737516) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 990873288258060308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126035163082014898) (lf 738671709728833556) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3252619))) (node (node (node (lf 1105927) (lf 837769597188259894) (lf 1105927) (lf 1105927)) (node (lf 32439150206995) (lf 136347495596084) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798001593970114710) (lf 1004418177033715754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 846766896878944292) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 900815592649768976) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 15034024020) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 107759119622212) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 8707709977384637136946) (lf 3408159) (lf 3408159))) (node (node (lf 10478020867438799962132) (lf 900825489059872796) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953559201) (lf 105014500835336) (lf 12953559201) (lf 12953559201)) (node (lf 68726792478765) (lf 828752495148040200) (lf 68726792478765) (lf 68726792478765)) (lf 3342673)) (node (node (lf 55528894341157) (lf 123159932780588) (lf 55528894341157) (lf 55528894341157)) (node (lf 1941707) (lf 1004403882979688484) (lf 1941707) (lf 1941707)) (node (lf 8121147447) (lf 7453286327881157722132) (lf 8121147447) (lf 8121147447)) (lf 734172510832263184))) (node (node (node (lf 145136608681990) (lf 105564055699520) (lf 145136608681990) (lf 145136608681990)) (node (lf 33538661834789) (lf 864791189650931766) (lf 33538661834789) (lf 33538661834789)) (node (lf 1117015867454570696) (lf 1004411580500721714) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023615) (lf 1062939679261524004) (lf 2023615) (lf 2023615))) (node (node (lf 10537312389) (lf 9150422809263519252496) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 963883575726997582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1062972120894373958) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 7969885253729721565240) (lf 3391789) (lf 3391789))) (node (node (lf 121508719730837) (lf 1080949679992766492) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 120952655151112) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 909828284765110280) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 8486322024707295297670) (lf 1008908582789791790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 972867685841567780) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121032761) (lf 7969840197942238478356) (lf 8121032761) (lf 8121032761)) (lf 89620667007004)))) (node (node (node (node (lf 548871) (lf 10939433004) (lf 548871) (lf 548871)) (node (lf 59927477723179) (lf 864791188308672564) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369477) (lf 1004410480183771174) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599003) (lf 8707610890496253411364) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 15033720916) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 1117015865373425722) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846287716436) (lf 1004423675531460664) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17248952513) (lf 7305739408983605051434) (lf 17248952513) (lf 17248952513))) (node (node (lf 14563942549) (lf 9150566924451595370512) (lf 14563942549) (lf 14563942549)) (node (lf 33538661785629) (lf 1080983764853276756) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 122609640210514) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 945859282820808764) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 109963377033260) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 882810540257738772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194349) (lf 129749620686856) (lf 16175194349) (lf 16175194349)) (lf 3342701))) (node (node (node (lf 1409359877) (lf 1135002774548742190) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 13422460980) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 1062940778773078054) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224653533) (lf 7231952429390097743908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1224996691971784712) (lf 136354475827320) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 1008923977160769600) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 891820484734795844) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 909820590197129258) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 864776894657495068) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 1135030266030424154) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 738671705165299720) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 990902975675990090) (lf 3293511) (lf 3293511))) (node (node (lf 15101075617) (lf 15034023980) (lf 15101075617) (lf 15101075617)) (node (lf 14698537163) (lf 122605479460884) (lf 14698537163) (lf 14698537163)) (node (lf 8389599317) (lf 6936723450620822208532) (lf 8389599317) (lf 8389599317)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1116992774085738550) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1135024762163740724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 189124053770326) (lf 1004423674591936554) (lf 189124053770326) (lf 189124053770326)) (node (lf 115457138689183988937637950) (lf 882795693897973796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 837748699420852240) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 981902379933450326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 7231970454783723536440) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020239958036) (lf 927851484870721564) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9445602264933595545760) (lf 105015977410568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 1062939679260966920) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 138553498501164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1941725) (lf 882795693293994020) (lf 1941725) (lf 1941725)) (node (lf 16712130775) (lf 6936804515414115024916) (lf 16712130775) (lf 16712130775)) (lf 837759150552727568))) (node (node (node (lf 5033517067) (lf 1116998271643877440) (lf 5033517067) (lf 5033517067)) (node (lf 3557187621) (lf 9298086854736732602422) (lf 3557187621) (lf 3557187621)) (node (lf 51133398212635) (lf 972882534818578482) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 6936777503711955402790) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659591) (lf 9150449830861283524624) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026805) (lf 1117005965339295822) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 972888576562495562) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 8117513249515194957880) (lf 3408175) (lf 3408175))) (node (node (lf 270351) (lf 1008926173768138780) (lf 270351) (lf 270351)) (node (lf 13490495621) (lf 14966128648) (lf 13490495621) (lf 13490495621)) (node (lf 7584211023) (lf 101162049536008) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 1515685) (lf 123158725509166) (lf 1515685) (lf 1515685)) (node (lf 22549217296) (lf 1004423674189283364) (lf 22549217296) (lf 22549217296)) (node (lf 136905775325369) (lf 7748515297854340235284) (lf 136905775325369) (lf 136905775325369)) (lf 837759151358033948)))) (node (node (node (node (lf 1204357) (lf 136350381572140) (lf 1204357) (lf 1204357)) (node (lf 1351139265865949226) (lf 864793387331960884) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 51132995624981) (lf 1004413778718703654) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 7231889378995314442276) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 136352529055828) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 981894682815184960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 891816086688284732) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 828755796904312874) (lf 3187075) (lf 3187075))) (node (node (lf 118757994446996) (lf 85765396987932) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115557187741) (lf 136354475212884) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781927) (lf 990910671653404760) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 990895279094595644) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 109963645501484) (lf 1564815) (lf 1564815)) (node (lf 118760746303684) (lf 909832138022010900) (lf 118760746303684) (lf 118760746303684)) (node (lf 942163) (lf 6789140490831622602772) (lf 942163) (lf 942163)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 119857706909748) (lf 4630683653) (lf 4630683653)) (node (lf 1974447) (lf 136352864600116) (lf 1974447) (lf 1974447)) (node (lf 119311441748167) (lf 860290894329774122) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910172) (lf 828752498369429540) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3422724115) (lf 1135039058432458864) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 1135030264285593664) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1004413780731969604) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 6936804531906789441586) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 1134992876326256668) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1135043460572610680) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 882786895388639240) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 1062968266563846232) (lf 3244363) (lf 3244363))) (node (node (lf 352291) (lf 123159127375916) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 860278799299035172) (lf 14698504331) (lf 14698504331)) (node (lf 8120868917) (lf 6789167512429386874900) (lf 8120868917) (lf 8120868917)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 102265520816186) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322978) (lf 131956428636212) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272279) (lf 1062942977796333610) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 909817291662245924) (lf 2105567) (lf 2105567))) (node (node (lf 46732801187861) (lf 123154966413328) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 1117012567778066522) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1004418178912763974) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 8117414170323392626744) (lf 3326245) (lf 3326245))) (node (node (lf 12684861595) (lf 1117002669220626460) (lf 12684861595) (lf 12684861595)) (node (lf 680003) (lf 108864469516296) (lf 680003) (lf 680003)) (node (lf 13429788193594314358828) (lf 828755793682972680) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227993)) (node (node (lf 56628540203047) (lf 109962840145966) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 1004411579561197604) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 7748461254658811691028) (lf 16577781975) (lf 16577781975)) (lf 981874338628845584))) (node (node (node (lf 1663115) (lf 15034024099) (lf 1663115) (lf 1663115)) (node (lf 4094107701) (lf 1117015865104990262) (lf 4094107701) (lf 4094107701)) (node (lf 121510733439179) (lf 122607492726834) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 8707691956389057855526) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237127) (lf 123158725263376) (lf 1237127) (lf 1237127)) (node (lf 33539064504365) (lf 9150548944137946316878) (lf 33539064504365) (lf 33539064504365)) (node (lf 827461) (lf 111057654505546) (lf 827461) (lf 827461)) (node (lf 3522863) (lf 8707854095871248138296) (lf 3522863) (lf 3522863))) (node (node (lf 778267) (lf 837765192095219756) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 738671709124853780) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 990895278289027080) (lf 16175194343) (lf 16175194343)) (lf 3309923)) (node (node (lf 58827831894059) (lf 963865983540953134) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618214931) (lf 1062939679261188132) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905708208312) (lf 909808495569223700) (lf 136905708208312) (lf 136905708208312)) (lf 981874339434151964)))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 1116994970222805044) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076869) (lf 972882534013272102) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926889492573) (lf 6936777502612443775012) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13892706443) (lf 123159933378650) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1135017070146060352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 1004418178241675324) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 7748479281151949111338) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 85767544471580) (lf 1269787) (lf 1269787)) (node (lf 105565801365660) (lf 1135043453861691476) (lf 105565801365660) (lf 105565801365660)) (node (lf 13282196226605860044900) (lf 1062968266563772504) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 8117513256112264724548) (lf 3195205) (lf 3195205))) (node (node (lf 4362346513) (lf 1135009369000722476) (lf 4362346513) (lf 4362346513)) (node (lf 14497161412) (lf 1004418175557320724) (lf 14497161412) (lf 14497161412)) (node (lf 16577880243) (lf 7453223277486374420500) (lf 16577880243) (lf 16577880243)) (lf 3178869))) (node (node (node (lf 1613957) (lf 138546787024931) (lf 1613957) (lf 1613957)) (node (lf 1974417) (lf 1117005965339246644) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 891806191083634730) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548160517701820) (lf 7453331372673524531236) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5570453523) (lf 702640712344371216) (lf 5570453523) (lf 5570453523)) (node (lf 1581241) (lf 123159128375374) (lf 1581241) (lf 1581241)) (node (lf 1153045214564941984) (lf 972885278027612228) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 828760194950823986) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 900822190524940316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 105013292728328) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 1062930883167813640) (lf 16846250155) (lf 16846250155)) (lf 3211601)) (node (node (lf 1400995) (lf 136347495596076) (lf 1400995) (lf 1400995)) (node (lf 15906463941) (lf 1004396186398179364) (lf 15906463941) (lf 15906463941)) (node (lf 13724936099872574701620) (lf 6789203541226405904404) (lf 13724936099872574701620) (lf 13724936099872574701620)) (lf 3473791))) (node (node (node (lf 891803995751956615) (lf 1116994973108994106) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 33538930286643) (lf 1135039055815114804) (lf 33538930286643) (lf 33538930286643)) (node (lf 136904298930377) (lf 1004406082942500914) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056415) (lf 945846088681275428) (lf 2056415) (lf 2056415))) (node (node (lf 10182981059645083369476) (lf 900819990696345616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109979) (lf 138553499123836) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 108864469794886) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 7969876246530466807864) (lf 3309863) (lf 3309863))) (node (node (lf 12684894365) (lf 1008919576698273820) (lf 12684894365) (lf 12684894365)) (node (lf 1728707) (lf 111057050353672) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 828760191729549320) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 11745419399) (lf 9297978763947629002798) (lf 11745419399) (lf 11745419399)) (node (lf 131405532684431) (lf 945860936114782244) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 7231970434992514236436) (lf 2039929) (lf 2039929)) (lf 1080953530431176720))) (node (node (node (lf 13624500363) (lf 138551888207996) (lf 13624500363) (lf 13624500363)) (node (lf 33538661720085) (lf 864793388674187322) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 1004406083345154104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 8707709970787567370278) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429642899) (lf 963849490866536464) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 9298140911126400680014) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 1062972121162809418) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 8117450201319434911804) (lf 3424567) (lf 3424567))) (node (node (lf 1319067) (lf 102258474123308) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 860280997248581652) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 945863679390810120) (lf 16040911023) (lf 16040911023)) (lf 3228009)) (node (node (lf 102816082649227) (lf 1116988373153251374) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 860280998456541222) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 8117540251321749930004) (lf 8389615707) (lf 8389615707)) (lf 1134996726765027356))))))
set_option maxRecDepth 524288 in
private def p25346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f2079c6bb01e5004635280108d431a8400846998d32004234ac69500210b4619582d0859b0cac16642cf86560b3a239c4ab08e510c62568430886712b42194435895a10d21d3c355074d0eae1aa83aa874b0d541d243fd86ae0ff2805c3332015130625884c09fd70cc47f54fd9896a3f627f7c3331fdd3fd61af8ff49fab14bc7ea4fbb8b4a3eea7bac3511ee93e9e1958fa69e9712747a54231866e08c21f4c4b707d108060df8200840b06fc1024203837e080a23dc4b308f50eee1ae83ba9e8f07047a343e3896e0f8a1f0c4b707c10f9e25b83e685430cd415042a5866a0a92153c335054d10161af840485d70ccc17542e586660b92171c33305c5079e0de81e6840f06fc10342558382095212cc1c104b110361af840c880f0d7c203438f86b60e3a223c4b5088d111625a8444888712d4221429f866a0a7a151c335054509760e0825c84af070412b425b8382096a104c1bf04110e461ad8390871b0d6c1c6438986b60e221c5c35b0715102e1af840a887f12d421f4441896a11021a7c331069d12f625884bca04715e47a444838966120a23fc4b308fd11f6259847c890312cc24044bb896212ea25cc4b1097112fe25884bea0230d6c8084e81857a3a021c1c45b07053fce1af8ff29fbf06fc7ef4fa383823e8a7bdc3351ef540860cd80af02ea051a363c6c702f9407e2308a5882a7054c0cc501d806e0da27e7cfcf06d1406e05c90048dff1eac37f501980aa066280bc61b14a5405605b9004a0271adc3d1501180ba14641c8409d81420274015436986a20da2740c3350ba203e4151440986be10226d9d0111b6610b47405011883a10646d8438381f60e0a78fc41d1e3d3c86216841d1e411b0e38d86c2a01f04ac30483f308e540360d38114a01718441724fed9fda392c6cd84171c9915de25a84b108cd15d62bb857509c9402619a80f9053d1ea63d587a8a00f194c32d8636a00b0d4401b80df1f9e0da2204c5a508110e0e25a85d707061112204c0d10811400e2448b2c88e304941f98470a00300ec2ab4fff896211840d5868309790b9e19982e69ffb05fc0c481149ff7061c0ca81149ff327247fbc1a1031205aa7fac0c708153fce25984b50809145e28b85130cdd093e0dc824e9393068408a49c5938a0fcc4e44ff186be031c2044fef8c220b9a7f6cfed1b42104c6d24fed8852106c72e4fa58d023e927f5c685069d3fa61af84089fcf01947f2c7830d5b1db43564fe3811e0892174c33305d13f86199861105d13f7e2a0807f040d3f76276852286cb0d441b244c18d1a13027edc4ed06d13f6607d84429faf05fc0c481169fab06dc03781fc83a306ec0e8436b89e60daa392c76d0e493f4e0bf818902353f4635a80de8d6f1db435b41d1807a07427e7c7270d731c3435c4fcd834a197c32884a1097d361e215841d1b0d3f2e06b81489f930cc434881af069d3f1e34884be9f8b1a1431e4fc38ae20cbc04782229f830d4427983669f7f0d6c25b84b507213ef63488fbc9c33166421280b70b7e386412846f98f5a1be27dec4b1035e130208ec4f11ca1046608c818102393eee068840c852b0cb414a4fb980660d9c0308fb78d561c7a7dac03306cd3d3e1ad8057014a0e42129c02b1e9e094c1514fb38e1e1bb63dd86ec8d7f1ed435f4fb181f6046a305c60d0c16139229cc5390b053ebe307849d0c793eb6092847487cb12dc05283e49f5700ec060802a9f5303e40d482b502353e9e304812b0599186619986191f4b15d43374fa38b4a034412c4fa184e210b405b80e09f3f13bc0e64f9d83963e6e0318f998d9e1aae3d786aa9f2f03147cac03b02c603a22fdc04f00c917de2fd86530bed3e4e34086369f231e2c3684f679ece153a7c7c4cb0f0e1eb43b84f8d8a5615427c5c0c500553e260d982810416073a7c3c08b02a2056c0cc4f8586ce15547c1c7210f171e9c3c54f818c4616fa7bfc58b0a413df60d3811a8d471c9435186d503951a7e34f87a10b7d3dee2ed810505451cce26a84d105a6096a34bc7330d2e1b340e54f798e661eb438e469d8e421a743c58f778b1615427bac4f7006e10b41b54f73883a02e40704f7189f20a140e746b58da61e4435a455780ea022a2a9c4b1098113162ab84c50aa53dbe086810703313db629585549ed716f426485229ecf131c2904f5f80ea089c10240c1818603040cc4e198df21eb43cf40078a1a001c29186d99ece1b621f2c58107c919061078e188c7f18fc3288640801300240018f5e8dc312dc1f246a78d4e1b8236fc6df0e5f1db43974f698f5a1cca394c6970e51001e00380010a1a07627b3c7ad0ef51b8e3d686e29ecb1cac39a4f6381f606623a6c69f0e993d8600480010efb142c1bc469b8d361df237dc69f0df51cae34d872a9ebf14ac1d44f5d8e6e1e9c3a5437386b20dca7adc7330f5a1e1a36dc7af0db53d6606280e89eaf1eb436c4f55837607427a9c0c701d13d4607f810300553d3e08080fd00553d3607b80f500553d2e307813308fd3d2625983af07c905ee0bd81750c020b3c31487030f761ec21a0c32906813d1e06282589e8b068407c811a9e87196432b815502ba06620e5c1b303953d067a18f451e813d0e13b8f429e8b099413d8e1e9e833d047a1c26b050238727a0ce2d04de3ada79fced90b163b6a79ec05500b2066279dc03b01d1) (q (ReplayFast.packedGroup 6 0x281c54782f703ea3a8c74d8e151cd213bc01c850d145328a438d50738a6e081282dc23f20b53ece7d98222a0e30c6c84b506d893241c282dc4a3047a08dc3408913156a2734503819f011e23645818563094a164c331865d0c7a0bb418d8a8f0f4e07d484886ef0dda1c1438783410676190c15482ab059629dc121905291c70aac47142d19f8629341684fcb824a12247e55059951e27345038fa58c123e92380c0f10b9205f438082949fff3ffc09b8254a09f01340ed4fff9f463ffc12b503d89a2074280fc5ff0c513ffe2d1847e9f4f09147d34fcd818a09520bdc1f502f53e960fa8fc3149a0b3a77ec1f51f8529862e48294876f0edc09d848094b30ebc52c4a5d826e066252cc6510caa1204529c18b0dc11b0e361814a949b1c143774a4782461804827814a947f00ec0454a3783161202514c52313b71a6c38f47a7a03e1e9a4c4c6610c7920f641e89db0f4e29640d284a3097e29843488988907b29743d3883d20d9287e23084ba907b276c3d3905b107a0fac52c8a37147e06942518fcd097e12ec53086710d22114c5148a4d148e067c1a087170e1a41bc52985ff07e6121c78684730f6a3eec08f82e7143d2626514830b1311276e3d384a114b124d66f3842d1df91e9e49a9059145229647ff87a7035a12fc3418a61061a1a3452e8671033a3e9411a898913b6152c83b893520b228a40ce8a591ffe1e9c0d684bf0d062984820870f0dda194482d86010bfe287c529902b027a28fc174809703e642427ffc7a71ffe418452c50178a821b827ffc93520b228a40ce8a61061a42c452c47a78f4e405c52c8fff146d40ce3079032a02f1e9c24f8a5891b31a0483147a794c2236481e8a590f4e297434690668f4f40f449a90591452067482087170d821c341f58a3f1f4a0c340ce87a7029642240929073202e287a81eca59126a4164514819d20821c5c360870d061a40f285dc68d1f7142e61c083e2a16f158c2c950b588c23ef2859c4ff1ea942c682087170e1a1b0481e50af834205aa856c63d215719742c950a99fbe0f42853c49f097d429615f834ea1470d04850c14b213f1b0438b509da0be0da284dc0fb088d42060919080a13304b4097802aa1030c048405073823e0494839509782623f8284ac5d30cdd424e2cf866ea12315cc111508f80823d52846c52321171a6c367508982460bcc0a55041861a4102843c663046142160f98fc2a107048c840c601059d41fe34684bea0fb14dc1014f63896a3d8a83dc68d207d41e633b9077868218a43c88710a097039c825507583ea0b3a839c48114a5416e82d901f94b2069425084bb203e28da251c683094541c6307906f826640ca836c08711b141ae24f8ffea0b7416c52c90698d06127c833c1ab097d419634d8788a0c7158c7c350618d06127c817505f8dae1c9a82ec1910229416e193905994b23ef42308a36a0af186c24150558b9203c421a505381f20a8a828c4d104b1413e31486c38d861eda826c12b0c120b3a825c0e500551e9e1d083af0f4e294a824c1830322045a823c0f9054941160418200a087403c1a050418cee0d02251c1a5094612fa81fc1a5094212fa81ec485092e294c52381250bfe11cc20e8148a07704cc24050398a320e3a81bc125091640d62ff8474a0670ebc24050319f221552817c1ad097d40b61d783e49f6b1e4c37687031f6a088a0bdc6010c5205ec3d886ed044540ae1d79029827a186c2405027833a409633e8340a01f1ac438b4fe3868208647edc6e90e293f1e04d90228f3b1c643ce4fb9835611842a94fb582ea0b3a7d6c3f308e53e962468a469f4315cc1124f9f8e9a1c8a7cec19102353e262bc83e69f0f15e42c94f8586fa11123d3c5ff0f4d3dc606885a504b53d7e0098e19803e03a21b3c4e906cd1f0601d8f8684a70cd412947bf86a23e123dec1b91c311eee1a88fb88f7300c47ce4471895611c23dac4ab201d1ece0198fda8c1b18347d247af865e3f8a3d6c4b11f8d0dae1a8836a8f570d447da47a789563eb23bec3530ef91e8601a8f708f3313e47c4476f83663e7a3b6c0371f411d9e0df8f5e86870ca41a14223865e088a0fec1b703f907ee0db81fa875b0d541d6437786a60dda1bdc35306f50a5e196829683b706d40ed41d9836a0762112c32f04490886197822087530d541d44293865a0a4a148c32d05210b2e19582ca839b06cc0e641c9836607220e7c1b3039d09460dc8250849b06e4126433f86520cfa19ec32906790cee194833a8e370d441b3436386a20d8a1fdc35707f50de61a9837887f30d5c1fc4475895611d238cc71b0e311bde38d86f682fb1dbc0be46c18ede1b02386c76f0ecd1ac63b786b080231c3400846d78e1a1b5a357c70d0d5d1a863b686a08eb71db43ad47458eda1d123cbc7990f2d1bce3cc86f28dd31e6437446fd8f561bf23a7c7ab0e9d1e463da87b28ec31ed43b047058f6a1c12373c7b50dcd1dce3dd87728d4b1eec352475f8f761d7a381c7bb0e051de63c887a08ed71e443b547598f221d623b4c7a70ed11d063d387408e6f1e9c39b47558f5e1d5239fc7af0e7d1b2e3d686ca8d2b1eb434a47498f5a1d22327c7bf0c9d1dde3e0864e8eeb1ef432747738f72193a265c77509951dc63b984ca8d971dc426546c98ef2132a362c777099505f6365817c8d771b240be46a58d8a) (ReplayFast.packedGroup 6 0x33d41cc83d5157d1a5e3be8b470d2e08347b0469796d63d9434b8cc517e21c9c36b8bd30ef91a5e5a18f65168e442466f8b6b0efa00c41e08cf507aa4544628806f041a0ea434b877c9ecb1df40e1913d09ea0f346944f61a20631425f8c77d00621c6a5e9c03103952d0e296852b18a2447467a477da29a1df2004c3d500123d947b0477d968600045a3910917e22f4c89d8bcd0efa453a871c66b0cb2438a5a1d145168e4424881914d17e22f4c5e68bbb1686013c3be51538a1614828a8d103168d4196274850b0b1614848328550a29f440c5dd514d83d22d1a8a5cf6907511df61e083cd17b22fe429583d500de1df48a4cf650751451e0098372a28b2d1c8a281e917e145162768b4722121c6c38f869b0e4e1abc38e872903d22f4c5a19125809e142c89247bf8c421efa87fc62721fd450e60f81cca27700e489d514184f60732397c72f0d8944fe0199118a2070ccc19a83370406440c100513da27a13bc2768bcca27b331427d8bf0a27700cc5a15139885a4052876c0352111316689991392266442462c8bd317822d0c019804f04d62f24876863517d6109c88c836898b344cc137827b03da316289ccbcd04de318289bd09d039944d620d9004a2670ccc19a83372263095c12a84d9003e079a897c6d7039544b6884850b16ad44ae33083330cd60cd419b912b09ae150c0f3801d040144ae1998337041a080c5a55129a2321c6a893c6cd0daa1b3c39486ad0d3644963be806322470fac29051218062142c027833706621c9c38f86af0d36018c29080a90b0a09025d8c33306621dbc136826717623034654511f8062013c3548064a23b0ccc19b911b8a8201fc10451198e4e1abc0325117806209bc3b7508ba116148288ac52d0d95444e35b80e0a22314bc1d4510f8d9a0732886c1ed02294236277908d0edd442e13781cc9f333e640325109866a0cdc883c51900ba079a882c03504f24372881c4d7003a079a880c1630c7543fe27a81cf1f223db287ec6d7039943ee2a8878f0dae072287cd09f02910dde2858376a1ef01bc29783aaa1eb18d40b48322a0fb0ccc19a80d10b4a0972616c193030a045260cc333066e43a2604c333066e41f25dbc0df202616f25bdc50103a12d1e5bd8b47176e064c0c281ef0229300e27f81d096f72d1c5db804116f642cc6164b7b96f60cd41998fcd1806198432c83310a8a3064604863904d6188c515893705e6288260ccb7b17ff0ccc198831e96f70cd41998fcd18062d1c5db80410cc2196419b83311eaa133c27f8203185a2ffc5bd81670c6e0c825bdc5450cc20ccc32c8c090c7209ac31182c914412d1e60c8c03168e099c604826d16f643ce1998c29866230360b1831e968f30a42778b47181a00e43b78c1f8daa1c9438d4c1182ca3cea5a3cb47079a30b460f8c290cd619640c280310ede1b543568065009e30441c985530b26162c52b50f18b16149a877c92f125a0bd449b50ed86660cc419050eb8bca1e9a874c0750401437606f86b50edd307e61490e7168e00c43b786d50d6e307a612c03f06e5307e61482c50f4e179460f811116f6437406f842b184a0f24874437b8a16013c1bd50e9985a30a433586590b26162c51a50e7838607c286fc03521bd439635a81cca1c7164c870c337066209027f8c4371fe13066199833504aa3e8c7e680b518322dec20e8285006a13e486fcfd1039943761998335016a02dc12a8c02a1b70cac3008772a1b31c643bb50d795b62afc1f588f6860324c451c83011431435601c86a306c510062008446a127168c84950d38c0218a2868c68d205d433e0c48482a19303ec08b50a7806213e413d908980ca3e640e65083809a00cc032905b9f6e0d9282cc13d0c3611fa807c683214d3eae80783428f5b06bc3d641ad835a154a14bc5c901e20a5a7c5c31503ea420a383c6ff0e0d3cfe3828774948f0c045234f1180ea06fc7d54f0f8916122458c4b2d8bca17a477c490f820a111a067c0cf01960662473c33302620662457c13105d120f647c8ae107d62b023f1c133076a1202168c2d1219e128c82d8087219a41b425289cd15ba42244578b2d0fc6184418d81311fde18f47e28655156a0f9c1be8b291f761e9c58b830307e63c442c58f0e8fc7128c82d8087219e244c866906d165a0b44547812b0fc60bb418e9059156a1e9c2c083e5033e40947ef870f04621c0c0ee8fa714ed1f8e2518a8f20b6021c4e690cf05a2433484487e30b020f947ef823304622ad40f681dd05e229dc79f82ab10791f8e251905b010e43348368b2d151e04ac4e690cf1226434482c42d1a19e128c82d8087219a41b44e68183013e028c0528a070ae21f8c45688af165a239c8648a8f063a3fac0fa860902560acc1688a77048a1e9a473c18b094a3e2a3f1c18b011a12943f087e3121e434c4738f8b86363e2c7f750d383ea182409582230dde1c1416790d185ee20f2867c4a320b62cca80bc2050af6405a844d0890946416c04390cd9666244c1f58b02a197160405283e6a1932ad45478b2d05e204ac82c4f8b830605ac0448f8a94c303c453050c785e207d482650c59f9a3d02861c2412183068c18e82bf1fd542fe1678341217b1c143885089a12e422483890b180ea41ca84bc3c707c9422682d84a3010e09042ae83cd0106068c18e8feb040a07b40f787a7139a))) (q (q (ReplayFast.packedGroup 6 0xcc418f814101b244f487246b7841202fc1f486b693334104398c6a50e1d1ade39889f90e62266435b842d17551ade004850d0d6e109c5d284fb00720d4400481b50b3209bc0e686cd0d9614bc1e28b968d6f13ec01c826d016e073436a86b717fe050406c4a13833a428a398ca1318ea2e1414287309427284c1378bab0e6313ec3984a1389f600e413681cd016e3f42506d0e501c1103e27d803903950d9e27d90d484bf42740e74209817e0fa412f8c9517160824654803909f6317413681cd0daa1c941a88367194d08265c5803909f6317405b826d039a1b3436a8725169e302461b8351001206d4026869500de326c1b48429078a328a0ebc009036a0ccc19b81d703aa1b2434a852900d6082212fc0bf07d2103c12f876d84161db212fc3e918c2099c1998c1904be30e23b6cc191871103e199840f141a2e141338a1b05921db2506c333066209fc50d8a2505e22612207c40f13f310b45c249b98a5a1552207c40f133310b43b647a385ea26023b6cc1916fd103e13383330416097e164897e817f0fa45e08bcd017e097c5ba842d179209a405b8bcd227a401212fc3e9179a097c05f8bc9178a2f0419a83310eda04445f2840f0f4609141778a668f472f340888be5081e2f24199833114fe0c0c4cc440f8076103c20f89f88edb0ccc05f8bc907d22f045e6825f178a30645dd82c9143204441cf466d8cf60d0a05fc3e917822f3412f8bc50eda2f7c05f859b0cda0ccc1988c1906420c7c5dd81690f4626e45fc47a38cc219642a286368edb284c33680b70eda1e8c2cc82711419283e39386b901b51db635b833306621db40a0831e941b13dc01b8333066216fc30e832302823f3c070466d9516106c2078b7502222f9212fc66d17822d1c5e4825f00120a2c19983350662283450782f112f92d1e20c8a8b97be0ccc1988a8b17d605a418f4a8b8852284e5ba803b02c63d4a4fccbdf17d605947a9466d89ee2f043368b7513f20ccc198825f181a2f224fcc00905160cd4509466d978202dc01b82631f9e037a1f4c3e9168e2ec433646b38d2a1aca4dcc3cf078e2fac5ec806f0a5e11ac1fe8f5d075519b683e8333066a0cdc19882551f9a095c05a802309ba08245dd8b4b06422f7c5e68b7508361984199866d0cb20cdc198831f02d23d2c5f58637078e2f642358a8b13f207d44dc4b4b97be2f345ba8185031a2f241418bf116962fe41e78beb02d618940a2893697e3198432c8bd38c720f3c31d4bb186660cd45cec25504ae005c2688f54969710b401b833306620a0c3118b3f144228ac3d182f322252d1e27584f719890fa60e1913d16961df41f4907d1756342c01c8b4696e314b42a84b6186d23e0c2a84b47850a2d1a5a5c3e919892d1e0e6841d01723f4259fc41d0b2e3e023bec33506663f321f4c333066a3f341f445bd809a01922cac5e70b790fa61f4907d0b2a2e7420c803906a2002459f804d22321eca398c039213a1dba2cac3e9050a00e4004876f20fa16545b0804d21d9165636a872508360da21f4c333066a0fa47e68285171d0fa683e8cb906ae002428681b506660cd419b82551f9a095c0118b8f0b2a137401a82090ede30e436686cb0a5a14bc66583c7196500263be8731001200e40188c5116a500260048b4b168e0fa48998c7887d30f343be83e909de070c5a38c590ede1b3436a86cf0e521ab4392869b17621df41f484ef168e44248928bf119591cc63be83e909de2f4c3988b6b8062072c36686d50d9e1ca4356869b22491cc6004877d07d213bc0e18b47183e2dc45b587310dae07241e68c58983f0fa4004877d09de072c36a87250e362d4c1e68b7097a72d2c5a39109187900265e9911d16961df45a383c1001208348998c32801315140048c1e97a72d2c5a3910917a630f68998c6497a72d2c3be83e909de2d1c694877b0e522f4c832852b226631a25e9c3e90a1615143be8b47041a44ac8818c430d2f013c34b4b4b8efa0fa42778bd3187a33440e586cf0d3634a45a583c1079a337c5b84cd196960f041e68c3d17a61df41f484ef168e44246718cd11ecb162c2958f618aa244bc3c74d298a163dfa61ec3e90efa2d2c6288b4722062f4c27791090cd6196419b8331079a0f042c982410152337c1068c3d0a16013c2c58cfb80c633d67f2852099bf0fa43be8b472212338c88f8cfb0a16013c1ea872906f131463be8b47079a0f048958b70983f1df41f484ef168e442460f81cb0daa1ab43928bf10bf632b260fcbd30efa0fa427781cb17a61df41f484ef0daa1c945d8c71b16a52d762f5852296972f4c5a58b5d16a60fa45a39109195a142c3be84ef009e449c0e54b5d96962f4c3be83e909de072c3be83e909de307a5abd05f0edd2d2e5e98c51168e440c3be83e909de442438d871d1ed22ec45ab8b4b041a2dc41e38b5d00de14bc1ea83a897631c9c36b8b4722062f4c3be83e909de070c88491210ede30f462c820d176131465a391030efa0fa427781c3221232b461c820d19960f1c62c8cb30ede01bc29783d522961b325e9c77d007200c45a983cd00112dae5a383e90efa00c48968039000244241e68cad078e1a5c65940098efa00c401c83e9168e44245a98b5716e20f040048b5c96870e741b9469787aa0de21f4cb472212337c33581970cb2061434b8d29079a0f3c1e384bf07d2) (ReplayFast.packedGroup 6 0x2e4e6058c2317070a048754b7d807244da353c4cb11660fdc36486a70a6e42c410d876717721b24275811117d22d142f28b47809a148c36c81d88d9312d425b8cc88d4f0f1c5ee8bbf0a5e06dc2758ca717c6165c1ab80c50d921a9c7ca80c50cbe063c1748fcd04b60a2414c84d91772076c02380531f7e2f5a5a0c07504092cc629b876693b7058c5fa47bf80620134844451f8072450a265c4cb176a0fdc4598b790a3e0f345c9451f93b60f1c5cd835509de06cc5be80390e361c7439386cb0dae14a42978b8300ea081c0e6826f05022d045c344cb87ee22cc5bc84ef168e132c5cd8cb907822e0c1e28b93041a2ea401c87be899722cc5bc81b307ee13bc5a38b7d13b60d54265878b0ee21a6c2c5851f0a9e2cc43108b9307962ea263cc4b3096e01dc1dd4b478a5614b45cd8cb917052d061698b8c9663132c362878b0e4a153c2d7836293b712d425985970b322e7c6218b8691670fdc2bb84eb16fa2cc41e583cf17262ed44ed8b408aef2cc41e783f71662339c0f7816518a200f432b8665079622cc2fa8577168e324c68985e7083235141b14577966207bc33486570b260f2c0b2803d0cca17d463c8577099a074263cc6570cca17d459883cb07ee31e41cf858b15c12d1e33486570b260fdc25a84b70a0a142c2bb8b47072a33622bbc577073238647df49db8f56276c7bf48b38cd2195c2c983cb078a0fdc6738c510cca333c63b8c83197a32dc2c583570a5617d42f3859711661b2c3bd851e99cf13a427683cb199d33666738cd90b1617945704f6b836e13a488a4b318cbe195c60186371ee6300c59881ef032a19940f482a50cae061c84784d11fa201047b54fd1869e3f4431086251f6632aa7e8cd270c4632947d9c163064d2cc67b98c0307ee195c33281ef0bea2cc464785e703d2323c0ca8665054a309c53d828b18e60314828908e9663199402081ef032a2cc484784d103d20a947b54f81809a3dde89f87aa9ed7197c0c78163064e0c9411d8a3f0aae008c66fc25905d52cc632b866503de17d41fb8b3118a2337c1fb84b11ed5337e63f8c8b19be11ac6444cdf99260fdc3348657197230d42c9820f0b16274a598c1ef09662cc46288cdf082a2c4a67fccff08d6344a7b9cba918062ed4310865f0cae18dc0f783f70cae12c43328b890bea3dae2f38b369ebb13b421383630e461c7c3bc869b1ed53d2e2458b0c9a8b276c7ee469d89d21a7438d4d0b896a12dc286850b1a151ee602687b89a5b09040f682309a470f5435d4d0f89d23dfa685cce7202230c267cc04d227d338e0888bc699c314342904cdf8bce322a668c537040d1a8e351871a999314342858c8d977240445eb4b95809a44a25bec4b5096e14342858b7d20222e525d7c6570cca2ebc2bb4c798bce17946464c77896a12dc286850b18ab303c8088cb0985712d425b8c23202233625d7c1110be92dbe062825a951713ec54546bb80a6143c1bc45558b2e31e47b94549896a12cc2038ff3003e13647df44138e9e1aea1fbc41319a2332427984b50966337c62a8ce307ee343c1af8fbb18a2101c63b8baf016a09c480243f78a920fdc5b7841319a23324279855519f214ac1aa84b5096e00cc3d5871d1ed20ea41ea8ce1202230ac0da804d0d29338e66f855519f212c425b83a315d5337e2098cd1199213cc2aa8cf90a5615242168baf18a2343c1f98b6f00661eac38e87271ed21abc1d5800b00c933461e58cd11a1e104c2a2855519f2197c32b84b31a4618dc20a846b0c422c4a668cc51175e155467c84b50966101c7f9801f09b23efc67083d50826151432f8657096e0f2c69186370856188457844139a5a12d425984131a1e0d7c7dd8c51080e31dc5d780b504e20f3c691842b079a332427b9004882734b41e78d231a5a155467c846b18aa104c1e68cc898ab12c42598b0c97eb0d141934555896a12cc2aa8d0f096e2fd41dd8023080d2fd62aa8d0f09ba3fca2aac4b709660f0403b83bb078a348c6648413078e34b427984cf197231542968b6f00663f04390878b19a218742aa820d03a22fd2668cd2d0c42332e2588b18997312cc25b807f0a820eea659c01d011532b63bc85ba99530b4c1904ca7896a12cc6214c9b85a60c7a63cd0130b7d31d604b90908a93152433486570b26158c1e78c751a451d563aa871e98eb12c425a84b316422cac2438b088ae7025c2b98fb298cb182479f8fa68a9312c425a89c318ca12c425a84b715ea2c9c1f58ad11216021c5b78b0912da122469183cf079634b466483990a9240446158c69809a1eea632c4b1096a12cc5904c598cfa0cf2628c4b50966031c2034c4386be3eea61ec167094d30ce14281cc983f13fc8474c098c3604f41744bff8cee17fc83b4b6189e62d825fcc05d20712fc615c82a497d7276c2904bdf80a607625eccbd904de09c46974bd99a620a146a24bc589ba081a5e0c6870be62eee331859297630d141904bab8bca11325d2c60f08f52e5e113907293f313bc0e5425193f209425c7c113021606625c5c52b1eed2e16286804d03b12dfe285804f06f11a5e285869696eb184431c4b4b8a1a413a487c5db121d2d1e1cf8388951700e40e74a678db61b3a50dc4771fe91ade27d803903990826199833121e902fe10486b7017e2e3a4fcc6f90d9902fe1f48c61016e02fc13680350666)) (q (ReplayFast.packedGroup 6 0x5340b6814e91bb00d40e5425f850a10b412f48d191ba0ab44684e2382d20c9a6cecd9d04e2388a802c073200941060b483d0a073126431b5033827a0baa7dbcfb700d11b6636c8520a037016c21d838ea02b0b5412d4cb3986637ca4c9c013196526364c689930556269a809c2711c1140160ab808a9fbb00bc6a5498d855a0ac44c64fd1930a27042d889be9f7f008c0454fbb83ba2fc24cfcfbb060e0bbc4cf4fbb932a0bec4d449d58b7216dc4ea4f9997d61c6a2aac41d0aa91c0627a90fa89c312b4380425389c2094a131c41704c52cfe1418b3e9eff09e487647bd84e21ef2694c42306c9097e27d825e8a9300d42a44d0b89d234a25c5c4e9171511c62448470988313ec6854101820231027b9c309204d27e601889f897e303e45f844018ba610023f1c49b0fc53d760ce90409c3312648194d45893641ba3d9c3510f651e860d987a08aef034c2bb4d0b80721c6a66ec1c1037e3366190832702620baa66ac4ed0f552d2620e8b4899930104658c16701d1326606080e887670ecc04f83e2991b069425d4c778936102a62ac057033131060f182a49867109c2168e00986314340ec4c2b84de0a146e24c1784de0a146e54c15a126096a607c7690e95301e503808f122515ee2bd84e4980b125c1d78a5994b212fc0bf818309021974370425f8072097a600c075040d2ed632a865d0c6d29762598a5c975f068c1a74b519e9a04525a4c035050a155259ec5e704f63d7259dc599049d2836142827117851b2601a8a0c8bc3058c800454984f20732264c2d306490fee01785fa85470f346934263850633620fdc263182a07ec0f4859484c7152415181fb0b2a22cc20e854905460d6c13181fb0b2a22cc2648b49005e2cec25884b509520d5c36485df0bca1784615846707262d441fd87b28d93195c33286c9058a17d2364c4b1162d165625a84b7191907ee36484cb03f6314415141fb8d922d2401884ef036601241ab85970b2a30540fd86cb0d9a073488b8281176a104a0fdc52918f207ec66a45958b2e0d5c3648b3d09de06cc5a48049096a12dc8088baf078e305c60386cb0a5214bc6008075040e165436a87251809302e18d863a8b2b2d2401884ef039a445c140841305a61652603cb3d16921c74602c7b3079a2d425d7c59706ae13bc0d9804918623014365877b175d3016294852b18f2305a5d7c4ef00923dfc6184b51896a12dc62a4b3d899612d425b8c5105462d44808841508322cf25a8c4cb18a20a8c60a8411083230ac6078393175d1b263648b51083a0a8a5c1d14707152d4625a84b3080e3fcc00f84d9085610b47df8b3d99ba0f2c65846c989920a1436444c9817202dc26482a30b4a104a364cb49006243722cac4b5096e302a285c4ef04f2441400690ec8a13422c0e644c9896a12cc05a80b9081a0a8a131c4b50966165c2cc82a31f76104a0fdc52f0ece31020f5c03518650126286850b169207ec285850d0092104c13885050a1a142c0f58c151f7e007c024841303f622cc26586c904ce2e0a0f5c50d0a160124209826316a207ec0f5826f0d91098e0fd826104c63262024c049089206540c3811b03f6132414281ef0d91132645986c90a1a142c0fd828117690126285850d18563014664850b0a1a30ac59e8c77006607ec59d850909861324254842d04e20da438e87270e921ae43578413194e0a8c05c8048882712d425b859487f71c7439387490d721abc024c3fb07fa036c092806900ca066c0258049082610d2602c50b0a1a301259ec50b0a1a2cf4602cb5103f609ec13e8c98967b33242828ce703f6142c2868285180a1b220fdc50b0a1a14146038c2b167a31dc6738c1503da07ea673c4b5096e0e4c1c44cd9828a18942aa4c0583d6305259eccd9085a3364285850d098612d425b8b3d202240546028ca720360a8a59eccd9006e130c0fd850b0a1a0da439386d7182a07340f586c8967712d425b8b3d20222cea66cc50b0a1a301c61581fb199304442654c9991661b22603c449180d2d0e0218b42981732648088c0a984719a432b8592983b1c845adc78b0a9d1656633901118090a8e25a84b7183a404466b41fb8a1a142c5a88b4903f6329c26185050bce165445986c90062073461186d50da6342c3568779079a2d6c1518c770832335a2cac0d31ff50a8e26184c90b2907ee7fd81950cca0a8c286850b0986141406985770d922d2401881cd0d9a1b5437186ad16b630540fd84b1096e019403480470152079c11b90d683f71434285850501a615dc3648b4900622d6c60a84c700ca002c02381e70436089c62081fb041a342c643c3cd07312d6e7df804700c92d2625a84b716b640445a44c2389860734367869b21e1301e285850d0cae19942f990eb18552ed626580c504f62d445c181ed18292e0e25a84b720223e546054b51896a12dc6439011180d1a9e1fb8b510a1a142c28286a7099603145c18f9509de197c0c782e91f9a0a6460a8c0118163efc1058281008e2d240e48b9380623e625c1c3f70a1a142c28284ef0a6e2e0c03a8c15040e3efc169804718162d24140803121112d460f68b5097070a647a384dd0ecd2d4635384cb07ee195c33281110be62ed429b90b100ea086c10382d317262d44018804d00ca07645b2cf570d512d465b28b8316a12ed615c80c50cbe063c7e68f9505d1) (ReplayFast.packedGroup 6 0x8c21c5c05707150d7615c8f44852b067c1a0413389421eb46468461010e04cc4748c8d08c2202c43e813307d62a4a099c1a520f602240418c8d08c6118425880870482134c1ae89a710fa202c09987c108ae20344ce87d305720fac46682948fa7069483d80890106323425880870482134c1ae87d2919b0bc418188ce852b19e4466833d0e261bfc47a88df11a623942e280f1048a0a524d3c10b0fa52676258907b0112020c0438c8d08c6118412084d3034a1284098816b05da21f4406813310160cdc22b819904520fac81f86790ca619447dd82eb119a090c19e87130dfe29a447a487d86ba41ec0438241191a118422b80830112069425880a50b020f948658bf9046206fc7ef8f4d11cd20360998c8d08c22aec2db8a2c8fa7203408a435d901641ec6468461010e09041ae83e50fa521ce07c81148fa721cc1f587d282673234231846110fa323404180890266042c406413390161f04258907b0112020c0438c8d08c6118412084d308ae23e454e819f133a409438b870d134e2b4c5658337034a12c40cc88e702ae04cc0968a8715ae101c4d887b507e63bec2148de4934f029441e499d86061e9a405d07b191a118c230880b15c120368ac8f4c901741ec6468461094628d42d88ae28d6b37d41068dba81b300d40e686b501b11f06258907b0112020c0438c8d08c6118412084d3066e115c25081a50f82202c0b58131026604b4203880d136226744c185b7135926764df87a7134e27144ce82ef1bca3c342148efa9363020c04484a1034a0dcc26784d5097e081c015865503be08c2405c157033203d407b880a8f83029482889b089a70cdc072810902221f041169157013a134c84781f0a087067c82180aea31346241f04c8d894232324dad18f1306268418389b4a31f463c511830b1471463e1818311153d202e405880d0055463626684d70acd462e1078e469fdb101c7f65189871e015c37047a392fe1e8c4c5518783360c5412850bf8a66159a0b7c2f103ea19f42b89187044605bc0ba90bea30f1bbc37687050e1e0b3c0b69024a2ff06ac23180e38d12154a06ec0e3000a03728a1cadf15320c344a94b4989f22d2259fc4f1167d34a627d917e8edf19e48a145db806634a224ec0310edd1006307849c820b176c08240ff81fe10023f1c6170fc545de56e9177158d400e80189728a3f13ec28f5185883210b46d04e979c6e083474b4e918a5614b4748513f9d5208347274f9b89de013c7cd4a81a27e2a02888c06f222137ee2128421082237ea8c1cf4d201946066e884191bad44d61e58636a0bf02e489a4a8b9516417c620441b88361b228bfc4f309da399a8bec4ef09ea13ec793517b885a107476e4d7f9afe34dc20c8d389aff10b420e8d7ea2f33da41d545bf8b2e16fa725ce4b083a366a8bbc44b15a145d627787b8a137426c233516585e645928b9c19d22a145c60268f9aa2df013427a8f9b80623e6c0e6453987b614e2755ce511d56082c781516d9e9a046a7dbc7ab00663eda068c5a501a145ae01a8d36a2d31dec6854b579af63c6c7248f0300662d5c66a4a819502252a746cd57041a351a717ce8d041a38ba49fc93f128e268417e8a7c95032a0417e89a4a2cf116c7d8493f927e0c241798996927f2474178893ea2cb048c5095163822a046407d8466a2c3033c203515f9bf610646f8515d8cfa0d0a53ac5c514e91a8e27d86a2a2b7171c1495159837a455e0dd81f0a27f44fc4a182f11241455633e858ca2a319f42c6879d204944fe18482f3133510c62e28430a03317fc092848b08e529a653088de921f3dc4487405380a6076a477c2f905f62532471ca2b055a29a2468c66b0cd244fc80c81e681a3034420548cd919a234447748cd91c60ac415788cc91c7238c3d3514f870e017a8a6c38100bd452e17d893e888f19743318446a28f36a41388e2aa28b026c1f151438cf62aca6e6c26f1b99026604c805ea27f016489543898a220e2275bcdcf04e23ada080c10104a525161778305060e2512536c2b114d944f633e8ae0a13f031479d4a758b8e29d219fc19d060a0cfc84f8146a25719ac32e86690caa44aa89dc07300e2066289bc03f011544ce06682d504a914ee29d8204a25f0e641cf845b072144b603e8198a257145c0f351298a76080a893c03d0aad2f4e32e865517a544861828fca9efb03e415c8f7ca23f0314608433f833a0c1419f511d87fe169a88cc4d909ba160a88ac1810885246648c891705e625fa48cc30505de2462889c5310acd1dd629d8b408ec31d843ba457b8afa15ea884c313123544160ef805ea2070b1432a866308ca17e240cc1c106be16942724817902e206427248159026205427250fb84e2389287ac1d3052d43c60538198a1db126424050eb80f20812872cfe9090543765728acd0b6e28e2223c4830312111a86ac5b90f4d1b1e38286c6893b127481d50a385a6080a632c4ab18c906be0d7900ea12303c4219508b8c6a1eb2632c32d18c90ade15b85f4982f305c13882851c510a9e0c482a68d57018c34cc6ab0d313676240847b026e3fa260bcc171b4d30ae6158d9ca11340441cc507780720da25a8c4d509a62d42837c13d026a102a082c105054941464d583eb11851a8e01c86a297bf143c5ef501584de36aa361c0cd2029094609286c3203d053e2cc8250829b)))) (q (q (ReplayFast.packedGroup 6 0x2a401f83c1079633f4692875d0922315c5ccc1410aad2b4e26e853519d2334c6778ff117311d7625784ab15a51d6625784ab095a2c841be8afa835b1a0c0d643f989d6109401a82850f4243f43ae41778a563cf47ad854e801705dc28084e707f2002c5f387588e8f162c25783ed0e8e1cfc3a286d70f121e0c24e85270a4216c4263854e97e712bc79e83ed0e7e1cd25f3c58b095e0f2c1e083ed0e7a1d1c3a187451ed21b5c3b587831e7a2f6c678849d22ae40fa3acc3f90eb205da5d5c5790f031a1c2c947598016162c25783c107da1cf47b48f3d16bd113e394916885331d143c185268017140427e8bfb09a2139c14c800b1a3d0a662f2844f0eba1d6436b878103d62ecc5b98031222e45042918c7b192214347a38299185d002e28084fd17f6139c25784ab06da002c5d983cb1a4a10ac5638ac5180a2aea005c4ab078233f45b98031022232442f3827b2282429c84686cd0016131c8bc475589561d52227c5e5095a113a3d0c4ad17551d562108490892712ac24d84a115a90fe60bb850117e613f469584e7095e12ac01f83cb0782348467b86211e7a1ce439a8f690ed61cfc3c3849307de3db40a080a9041a155c629417787f20f3c1fc8177095e33343aa873d07da162c66347559ed23cf43a5c3c519690fe60bb8cc702ee0fe2226c415085632ec7f88b9087f3330426884e7095a1d5466683f9197e1794210844d0ea61d647b48781095e12ac1e38cb5074a131c29143f989a233043aa8ccd099e12bc25584ad0f4232ec2cb841507f21d2c39b83c717ce414465a47a199821e842688755078e33325dec72b06ee32ba3d0ccb50f4213446608755199a13fc5e784cf09ce2ef45c88be717c230ea5f3cc0120520e525f0c285006a12bc255806f074e43f439d4bbd996a134426784af0956031c7f8840b195e40a41bb8c010e5a30ec39b8ad380de0e9a3d0c4d119821d5466684cf095e12ac2158b911fea3fc465783770e5a1cdc1e38cb520520e9c0378c0118751d56257858b181e0fb465d873d0e861ca43b58377207e32bc215842117223fc465f417789a2139c0bb87a115a61d5401b8be1084e286c1b1871d177a1d2486a4be189a2139c6928ba7167a286c39e873f1a2e1ca438f837706c6336c20c8ff11a0d1d5656984d109ce3e7c3aa871b177b1c7438f87290e7e0ddc59e8d251a2233942138d1f086e10145c0c4af095a0f441d78ae6967b12bc7764755895a108c2f2875506d12b4e27f84cf09ce12bc2558be10e3a1ca47ab8f6906ee2cf41d083a70006002c035806f15a62e0461f82050ece086c6188c129703139c7cf8a1b099e2ef45c08c45040a1d9c10d8c3118352ef662582050ece086c6188c20970313442678ff1086e101481482070f2a2e02569c4af09ce13fc5f0871d0e520ddc50d84cf095612b45f38bd515a62ef421b8207040a40a41f28af297c331041b1842717d92cf627f84ab17c22f5466d8c41084e2cf43918c850ed6123c248861d0c4a05045fa8c9697c313fc1e3919695a72b4c8ca8be0a3330a1424e519789ce286c2688bdb19de00e47cf8ce91fe21e545cc47a189ce1e8420c9195a1aa1d3439183628f430f3c3d051918e5a1ca439b871d074e000c38d47a182ee121426884e7095e12b48c8837714361e842168f750e3e1cfc1f6858b1a22347c6728437080a464e24b8b08943712b421185e506c61d563aa844c8f43134427384af0f420d8c38f873f1435464627384af09561cb439487410e6e1c741f6871b0b16000c1d390dc8f43134425787a114370fb42c58d111766347c7f88ce48f43134427384af09561cf439f8f690e3e1c6c00183a70f42286c1e28ce91fe2334a8abc5b70a4d1e861e28b988f37059451f4795850a147a0bbc4e70c9a12bc255817702e219145b691911a42109c3d5871d0e4e1c8c38f8f690dae1dac39f903f091e12441f691571a561634312879b0f2a1b0437383c7028e33dc3d083a700de085a8c8c4e700663e7c68684d11a063fd45d6842d0729340e23b8cf70f561c747b48f3d079e34aa1cac4af095612b45628ae9160e2c341be84530729286e21184271a2e340c50d8ceea07f12ac81f4f9f88323e7a8abcd2b09fe2fca7cfc3691f3e435286ecd25078a33f286ac4ab095a165c1fc4721895e0fbc3908362a0a30e942978c3a981f12ac2568597082a414460783f8a0a312ac3108415091d40fe310848e9f4301c47a2c0770dc13cf625784ab0a560e921bbc4af095a0dda776c58b07d9397634684b8824f1a347c3406d8dc601b40fe81270d2938862f585269beb14ac1d54a3d87d628f245dc05d117512ee0d584ba9597173c2fa4a2f9e7a079a44bc897050a09bc6e148bb8a320e3244dc5d70889225e6cd82711c41211686e8dbb145e16c45654835906a226c45d85b7108920d66dd88970b6220d26ddc5af21a916762d0859d0cdd2b4e21384191cb91c863a0872094d3066c18a814a945b184417549c5833e0c2c1a049bf812e3e824d8c421084a053235fc6bf0e220cea4d3c5cd0b9613924ceceed08323b7a47ac2bd208d233e0c883e6919b114c1be839c90fb0904269c0a50b02134a201c37d219501a6201848280cf01a40008066901b1454337480b8a020dca097c0e701ca0cdc04e8199025e412a3e9c1bd04611f0651a88d307d628b2269c3e51fbe) (q (ReplayFast.packedGroup 6 0x38e07185cf222906061bd8299072e110c0c080e3087e1164255844706fa0dda1bdc299095e12ac32986630aa6060c1bd86e115d10dee14c83970ca6154c0c0844106b6175c2e785d308b2002c2558447111a0dea22cc29908f90e5e25584ad072e116424884b920d62c9225cc397095a12ac24884591f721a2459185af160d124614c839708b211141be849122fe111a248c299072e11f6341847c888b06ac07185530ca619543418445119e111a23bc37f0afa0f9a22cc397053212ac23b84b90d12116223bc397053211dc23ec1ab0aa511de1cb849f09561a241bb44598d060dda223c4af09560d8c574439789560e5c56a43ef8846331a1cbc299001612ac2578afb0eb212b4590889f06be0ecc1f78f5106de0e5a1f7c89b1f0a198c2e983e106f70ec42724299895612b41f7829906f62c821d2cd0d0832107423b4299853205dc395847d088e0e941f083e30cba062c24144478e560a6422383e105321cac223873d09321162223c47d088e05dc1c98cc716da13dc2138d031a41116623e872b088e0fbc00584ad08b22cac2dc8a4a88b30d7c1ff84590af622b42d788b088fb1cac1f78299001612b43a1847d06be1d1c2488b2b11621d02248c44702ee002c24c84908e8f12b437083e1031610dc70c8b2a88fb1cac14c83ef0e8611f424c8ade8e87111c1f784ad0b721d0c52547458cb619442fa4743888e16bc1f7845d15b91cf61f083e30cba28da23ec47b08fa1974529472b895e0fbc2568af5088e1cac58285af08ba2c0a39ac13d20ad1cae1f781770016126425784ad0e562bd2223c00b05320fbc39e8ac7095e12ac575888f161a22441be8735088e1d061ff857a8e7b0fbc2568b0887df45fc230845707de125c25584ad1646127c39ccb070b5e2c921f7c45707de0a6452c845702ee002c25784ad0e790d8e25784ab06c51cd61f086e1086e0e140c584830c2f184c30b84e48e4315e437045bf89f2105431282810b7d0a6614c8177001612bc2568721075e1cd457a873915ee117c39ec49115cd1ce639083af095a1cd42578ae7095a12bc57a85af20d22be239ac721075e0a640bb800b08ae1cae22d84af09222baa390c3ef08ae0a641f78177001612ac22d8b0d09233484213842b08ef331c5d6844d80860dca1f7c4ad09560fbc5918b07095612b459085af20d22c921f7c4ab095a2c8422f8ace853312ac256829907de2c8424f8b07164a16bc1fcd17f16450fbe25784ad092e0ebc57a43a587262db46638d0d006613dc7cf4299853212ac22b837b88b62b521bbcac515b216bc56b429982ee0ddc23b84af092e0ebc14c8aea86ef05dc1de8cc686c72bf42d78afe853310646864177853205dc1bd83630e96162c5f94299879605de1f7817706ee0a641c9837b09d6002c1b98b67008a0e920bbc37705320e4c1bd858b09d6002c25781770e8e0fb43a1876b207e10ac1b98043008a2dda0bbc4eb06f6162c310817707822d7a1f7c37b06c633041bd86210b1613ac25783ed0e7e1d143c487831ecd0dde1bd83630b1612bc1bb83ef195d0dde1bd858b09d612bc1f6873d0e520ddc5ac874716f62f521f7c377074f1cb41cac74107d90a661bd858b09d612bc1ca85e505320fb21d2c74717d90e561bd8363197e0e541e58d16872b0dec1b18cbf0b1613ac3108177078233ba1b1c58b09d62cf45f9873f0e3e1eac5af8363084e1eac1e28b6686f713ac1bd8395199a286c68f83a5084e10b420c8d25176634441f7843719ca0ddc1d390dc87df031c2568407092e12645688b2b08ca16bc59443a589d6333450d8d1f095a0d8c38e87290e920ddc86a8ce51a2210dc1d2919317010e9625584ad160d0e561e7837b072a0fe466083c7196a12bc255849107de14a426e83a5089a2ef439a43ef86f60e541fc83cf1982124420a8cbb08562e4406383c7196a002c2578abd18761d7439a872b0e7e0ddc1f783ed195e02a42c2844d086e159c2d0840708020edc51f449186f60e541fc83c7079e002c2488cc1196a12bc2558abd18761d7439c87350ed61cfc5794491879e33041e38cb509d612bc255852909ba14cc29b83a518761ce439a874d0ed61cac39f90d509220ddc1f78cbb028232bc05484371fe210145c88be1076e2f3c247c03d01150fe61e383cf089213ac00584af09560fe41b187210e3a1c9c391871f01521ca43a486d70ed61cfc1bb90d507da16143a98cf119a633a4248848f086e050430e8567217e1374569840516be0edc8cc808b007a2f6a3a9c4af09d60fe41b1871f0e7e0fb42c287230ed61c747b4800b09560e943ae8529157a159c626861d091d0fe62758427085a10646788ba71a0e0e9c1bb8cdb1fe2137455e8b67189a1eac7bc875c874f12bc2559190872b0dec27583cf078e0e5450d8cc108421d4c01e803b179e0fe45c8439589d612bc2558cbf19de345c213839506c640a438e8f69074e1d740358cd118951d4e27584af14361e8465a8cc10ea61d5c7b487410ed21d741f78755187602a45cc4af387da123c2c2861d0acd0dee1e68be71a3e002c256803f15e61cd4395837316e60e4c1bd8ce495e70f2c1e08be71a3e33f43ae8c57095e12ac1d28529157b12bc25584ad18022d0481483e515e62af42298afa97cf0f345f38421079634925f3c3cd095e12ac3d087530eae3da43a0876907de) (ReplayFast.packedGroup 6 0x18ea3abc329024a26623aac6bd028d1d4e18b8bae8e9b06a43428319069d006e0138879003620d2341c683097d1d2e2a285928e8f08ec04546ab809e1aaa34cc69900c90d6e2e287610f690d661f99090804f0d641ad83988037009c00d84a320c2022a3a1c30d06c51166211845887df0b141f74741a1f20a520a4c19d024a052239cc18f0cdd1cae2e882a08e0f04c417143ad80221cec1d646fb84de3af237cc03109ea3d8236eccf919a91b4e0b1808a8a1f11ac87b40538a1e014a364c5f50d6f196c31c417b85fe05ea34fc31d02ed19362a590d28c8b068c18e8fea87eb03b41fa84328c83190478c8ea1041a3912320c6450c823992322c20b04223aca2e7c57907c115066f18de908d6379229bce0304e23b32291c1a111cd13066f682851c9112f6140828304d6365225cc62b231912be29885330cdd12b689d90f08937368c1378dc8823b45f4694811c8927179c79b4491926a10942118dde88fb1a145ba445988223b72134cda704d238a2223c4ed0a1a3e62222c4fb16f9026e04d8720849f1664132824e81bb3f3c06e4441835221ca17dc2fb048a3e9c3838a60887f14345ae443d8a3207b47bd81e680ff01fc2a0820487ff09bc14082851b810fe62168efe87df119408c43e9882e10ca1dbc1ab01f20ae408d43518ba223d2128c48b04a105de34581768593243c7bd41d787d20edc68e8be503ae328460c8c49041a13d4164833306620c7c19081630c3a2e8401a903103950b2619983370a5a14ac624911b19d90826877894511de24f20ebc35117420ccc19a833705060fa45f2803509f208240e686cd0da61b5c3bc83b71a3a188c59f8a21108628544ee8d0120fa31bc05b85990592075a104c66105da196431c863b04120f240ed43e984122dec0ed43518412076c1a88b7b17c90d4610481db06a208240ed8333066a3f3463782670cb2061424284bd07d2296c31383cd1a390fa610481db05da198432c83cd0c790ee65108a2b05e2262a0ebc1d718910ede10483cd03b50d461e58d1484130d4468e8c0317ca0edc637826f007213ec1a88d1d077232841048d150d6e109c84e43b986a2347419b90b118920edc637803904161e6416486cd0dc63f541e38cec86a30d4420c8d01085a2e840638427182234521a8c351183231221a8c3b718de1664279835106d200cc5b143518a5a13cc1a88009036a1c74365850d1a310ede1b083e8874b12d484a4397a12609721bdc59701722eda0a9c0c101d204240a94193830a064c08b43638cee04942458a1286bf12143d642c3941a2de2145c20100f244b2125d17b2301091e0df87d283b7091c0ed833306620fa405f8c1918c230e4164824a849b064c0c2811a848f076c05f8333048e076c5e683e918c243cc64a826712fd091e19982468497303464a4247848e30a464a424783b61db45e641db80120fa463081ef198a2d4c640850d009a0a2c0ed86dd0df6091c12585990499092e0f78c8107d2099463042478012331428683e918c207bc640828b16a601340ed86dd0df6091c1328b3a848f002466283e918c207bc64082470496179c275824f8a1a0a2c291877b1eae1be40ed800d049d001e0038bef054715dc0f78ffa808b0114405400787ee001c1618cc316d227e4368878b078233cc5c582a28587001c35142998f0a343a003c007189e08341058d27194a0a64142826f17523e5c6394299989e0f1c679852f06aa0b0c27c81b316d200c414c86cb221d0a6602483f6800f001c1fb8cb919e60d5416184f90366012414c8d270a561b2c3bd8d0e853301d466883cd05a6330c639826f0a3d001e27c865f031e329414082111a4e01d48588537172e081c10d8c2705ce329c68483f700920a643538c8f0bce001c846429985020b0c27c8299006a10740e686c90da60c5434f4299817202dc14c42c38b32165c14ccc73194e34220cbc45b1fb106461b7839e827704ec1bd418181f6068408b4177858605c60d4834e81c715f41c283e68017002c14c84bb01c6125c005c29902ee0e5c0cb836302e212b41d2800b06c60a64256818080170d8c0718299001612b41af819106c605c425683a483232c241ff888f03210e5e14c836302e20e5c1db418183022c221dbc4ad073a0e961be8b08872f0e5c005829901c60d8c1d2817102ee0edc68d842517590ede1d78359095a010c06383b90e7a0df41c0889d0056185c1db43b9818e010c24d80e8872f05dc1cb829902ee346a1d2c36302e20a641bf839c86c712bc0bb829906c62bac68d8421079634821cbc4111a190dee09b802a86c70a641cf8170832f0fbc68d4171895e2afc071829902ee002c32684a902e219141b1835f06f60ffc43b8ac70af6064421e83850c2e13941dc83e50dc227bc0c581970136120433788f7072e2b6c2498e1915be16bc56e868b1532450c8a882950a8a1c3c2a186ed21090e5e254860d0d0e2b7c2d78adc832315ec1f083e70772064444d84e486f712b45684363895a0d8c0bb800b074a2c221b1c0e3053206041b186630cba0f6c867844286c703ec14c818101c6110c32d8f4903160f7424140e3853212bc25584ad072e038c5908afb03021d6456a4181888210fc0c8866307cd038e25584ad01c60fe425684ab08b21ce4071c459072e0a640bb800b03021114071836306fa0e921bbc1ab0981))) (q (q (ReplayFast.packedGroup 6 0x1ffc03684d509be06fc2b38ea50a9622a205ec4d509be02f42b3823f09aa137c05e856720f62264435870705e601b40ea81f509be02f426a856720f615143ff86770f861c443738216817b2264179821b010e090483d886b05e601b40ea81f5037e1c1c44c821b010e3a94120907b0ffe026c30f854703823a24300889d0f861c5c38786b10dda1c0c63a90c7059e05d40b680bd025206fc0dd8e150362227c3e287db110a02bc1d78031009a0eb474e41d585e6226410f821b010e0a34120409b843e1ffc036809b03aa0a9c2a5828d10b90a9e10f81d501361c1c26a84df06c60a9c78c43638942216a153c567051b41ec42d41d581361c1c3ff806d05e606ec26a84df037e07d444e8e151d42075475285670792161474d84fb1d4614345f58c4083ab06fc0dd870705e601b40fa8e1503823a240a087ff09c600a42a681651b7202dc13683cb18ee3a6c20d8e9e8137087c3ff806d11320bcc012801901361fc43f7860102de20043fd409b83aa087c38387ff00da2264179809b10a607d40918f8b0e161c2438186c10de61ec4534864d0fa221b47e382a68137075410f87070ffe01b417981bb1eba1c3c38886ed0e061b9c7c5809b051a0834722849710b50a3603682f30ffe3d7438787031f16009400c8363051a022a1b1c707043e20ac418428d8e0e07040dd84d509be08fc2b38e491d8e09bc1e58b568137087c383806d05e606fc7508c7510aa085c10f87ff00da009400c854b10ba022c1e2809a83ab226403687ff0e0e087c14682f30fe21fdc3f785ff03ea431c095816f0e161c2438187fb0e1a1bcc387847518ea07541d0809b0fe50a3610f87ff11320a3443488590cee4592146c21f0e0e1ffc036889905e617fc092828d10a607d47c5870b0e121c0c360870d0de61ec453484750c9a1f441d0886d01360a9e63a8864851b049438387ff0cee284a10fc7070ffe07040df876905c60a9c098821f051a212c1b187ec851b201c0e081bf05ca194417181310ed21ffc3db8485205e0a343fc47b7838206fc1718131100e087c3ff8677023e0b942fe87690e0e284c3db823f104d1ede33b86290f6e1fe438c917f067a0abc3fe428d8916227a10fc1c1037e0b8c09880250032022c44c81c1037e0b8c09887f10ffe1da4434848b09560a9c42482e50bfa1c1c03681bb037a206c45087070ffe01b444c81bf043e3a942a5823f10d9087e44c82f30e0e1ffc036832f0382087c11f886d0cea152c3148ec7051a1ec240dc1c1037e0b8c44c817f05ca19441e784bf10d51c1e3ff806d113207040df830b062a207438387f08fff01b444c81c1037e21c440d82f10612218438387fe903701b417981c1037606fc420881b10c207d4744826f1c29206e8ac82a9113221c417981c1037e0b8c09887ff033a0cec3878769114a12ac153885105ca17f440d87e5065e0b1445c867b0b8e1dcc2b8823f116d206e179806d113206fc438881b10c20bc40fa81bb1c2a0704744826f1081206e0548807838200940df801905c604c40454805908e23bc42f47c3852a1f6a147c70f0dda1c5c197808f033e1ebc0fbc28f02f9075633b82951eba1f1a036c8031132202440d882d03aa1f9c44d8f5d0e1e1c0c38b86c1033a200c03688070ed220447e5880e83ab226440d882d101219dc47a8807121e0aa419e870f0e06200c036c6010f8601b415c880480db0bcc0e081bb036206f40df82451d12387c7378ec5059a35840fb81d513f200c403686cc921f226c40148f5838206fc383482d901207040df882d061a0b8c09887e6851b0a343b948ef838206f415d872a919f1cdc888482d905a2022456c5c50ee5215e24688568feb121c3fa42a7838206f40df82e505c6196c15348a19cd2382c1068e7e913b0bcc0de81bf03ea0bfc7344899857e226415f889b838206ec7a048999f9220e2421c1a91fd520860dd81bd103d0bce41082f3046e22a411a8842912328b418f488d8cee271243cc681216d210e41087db10420bcc123882f87d622123ced1550f3a3162414c89f10521fe2416c2f5100d20a6244888e90430bcc11a8820904f209c3fd88b706c62282413c67d104e1ffc45281251425209e2a587e706c62042411c19f22b9208609987e8903b202443882ff10a51fa6012801901151d1e44687f510ce0d8c44c4247814a160412342f38e8e0bcc3f4881d04811fa604382f3804a00643f4808b05e6210a400c23f01150bce4008747104619dc1b188270ed220841798828903b41ec414480190021d1c4118303103920ae0e081bb104b39141378ec2903f0b140f84747903a1d1c41785b1105a0b0440e8747105e16c44168825104207040dd84d509be06f4395881f048a200411e882b0ace152c760827b1c551d1e3a390c10fd121de0e081bb1b7e09bc6cb47478282009400c87468c9b19d43264825838206fc41282e305ca05fc32890a4904b0c64417881d0b7220923b4c13d0ed1210e417906110510bce179812314264184417848d104920d60fa85711f6a1632405c31d1f891f4e17382e30f6b14fc5a047a1898e30723cccadf12a6122c56a4785806e283c1b4477989121234597476d833a066c4764769838206fc30d82ea8ec338cc77a820d1d2517260fa82451d0d0d667468d70804f17241ac401b804e006c8bf88788ebb1a1c2fa47598cba) (ReplayFast.packedGroup 6 0x192e25884b3138d191e25889ba885f31b42178c668bfb0d4458b418f8bfa12140c3818f02d6314404384b10c8e327c34486831376192c58c4689896212cc4e38b2f06222942341c4b1096e121c582891507d62cd461183cd084e32f2323c5fd0c8e12c42598415161a11ac34183c70c4218946554683896226ec64e864b86222912323c4b1096a12cc5958b2f07e62c622fec18f090a061c2fe816a8c870fac575462997d2338c5bc40978656025c36390748587314465382c28bfb197c32b91008b6b09bc5e34573850a2f8a26fca0d16f209bc5c344db809a013c0fd445fa28e0a146e6437b8ab615841d642cb8aba15942ba424987d62c52122c15f0aad025613e837a804b3e8c39a4019848a1f2c04a8245059601b4012801910820924419831d01150926124867d11b220ea124c33900da0bb40e081bf052a1c3c38182490fd60c7c516811f02fe284c41c84850d05092640182f300da0c6c41890c720da20da111c2230c8e41d204ac095048a1f2a04ac245059601b417682f3012a08f412483171076200c4188093106e301441c4249847a091430e806d1076200c19287eb0cea152c3b486a1106d0256122809510720b2c83d8c05049220243f3874310210926602907b0af2008426d82490fe221a4092848b14d21af43af903707420b4443785af10cd0926036861d06461a3417681c1037e067c33b83410e221e4422f87f709be284c124811f0bfa0baa124c2490c51137e30e806d05da12343a3445f833e19dc03682ed0d1a09245ff86a10fe909262a28f86848b0914124868f09bd0926122823d048a0b2c7c3857308be091403682ed0a8a158c124832120f617f43b4886b1162227c0cf9079090e223a2b9c45f0e16091226fc6510d02092222fc06d048a08f4193868120c60b2a122c06d012a0d1412281c1037616d443b8271050a387214fc2851b7d07de0fb8776851f183c81c42898c960a3a122c57308be0b2c03682ed05e6138c0e084d5004a137c0de84db037e0064154824505121cac150829f116a196c0c482eb100a205c04988a31a8a022a122c5730c86208417984e3038206ec26a84df09b606fc4278817048a07d413d8e108c870aa42b982f3043601b412083490fd21d4c410885e8ae715cc15491588b832e4c4fc45b580da009400c86d28ae716dc40782f300da086c12083450ae607d41a48025003216c4045806d0ea60c744304573838206ec0df8e8704de384a22fc06d05da0bcc19781c1037a06fc3ef857108be20843f086790ae61f5c25585b50f9a0a8414f85c10cb6062417587cf0c1204ac3e48f3f20e916d62b987d70fbe20843f0867905e615c403682ed0436009400c85c718ca1f3c1208317011515ce41087e108be0bcc0e081bb037a06fc3b487cf20121f3415682451d0e39b470e85b503ea1ee46af445f80da0bcc10d8455868a0902168c6890dc20f840c1855308be11541c742cb8e5e0b2c38382d10ae608f44354573a176218c0d788750b7221fa168c87b10da42d445442cb8e5e1c1c165887b115222541b1849f0b7222da165c7e920f622143f4806d0e121cbc39c831b20f60bcc0cf82ed09c6135426f84db102a216c0fa857318ea190c33d86ef05a21c1447782cb048a213239cd07b067201b419082490ed2194432e819f00da0bb4458889f111e121c3a58bfe8e5f1c1c03681c1037e1cbc41d883920f60c9c18f900f02fe28b2397c7070e5e08f4454472f847a1a447dc887a8e131c24383823d0fbd1c2638487070fbe1c2e83d87da8e131f4438487e500da1f1c19187690e861f5a384d0690fb515ce03682ed05e607d42b983408e0f1c1c384870b20d21f92385c7d50b5e45fc3f0470987d641a4445917f111216bc4404707905e1f6a36dc41b022d1b1602d8c548d43122c8c3464d8ca242aa30fc2711c3d037e051802a8003000400680de8c2f1cbc1bc452781720ff2292c6630caa17d2261c52709861492305c02f00c9181e288880c8c071b7c5ef401b8036185a09dc01b027515ee00d90988aeb006c4d3412f803604ba2a6c01b22d9151e00d918289cb006c2bd44e18036412a23ac01b1e21110600d8574887b006c305441b80363d321dbc01b1ea100ae00d802a875b006c27243638356287a196c1c1037606f41429012859f07040dd81bd202a3642153c18d0e710a3602e843c84a713bc8a040a181424412080c4e30201092666e806c82df138c0b7421f88c20eda0eac60f21d904de15a844080d304dc034409d8036086c179809c8203175408041b1865a13820b7c5d504a505b628988d08253028c8a640bd833a448204dc4f30a9d024e0958fa480db0bcc10d80bd00da2264120406d80da1a0404d8093094a42b205ec0870127009400c808b0126418403640939026024c0e081bf00da402c17981f510b5026e2b1806c8127024c409409585e6086c1204093838206fc036900b10b61fa411d87f905fa1fa4179823f10d61f144548f730ae205bc38786070c061bb41118095012606fc0dd8e1503823a240de8e6903623a8c6ac850d09de00c436287710d421b6c124904e80db009400c80bd011602f404d8485043e1ffc03682f3025243440b681f510ae1fba0b6c4d509be01b42b380bd043e1c1c3ff8899037e3a942a5885d0ff621b484090bd1eb904a610f806d05e6216c0fa823f0e0e)) (q (ReplayFast.packedGroup 6 0xaa265c285093513261068e30896f04e425ac135005512ce0c1905c87ff0ffc30f8d988963027411844af844e01fa02cc05900aa0382256c4f7203912a6124849582a2038223ac26f18b911be8af8415084e37ba236c611063218ea217c07d01c10ade2e882b6839313d40e44007800e1b12209c0070c0d0fde00384ac87e3001c25743bd800e148a0a9c00702a50ea60038b8e8517001c1454397800e0e5a1d1c00722c10dc60038c14825f001c0974357800e44ea161c0070b390a8e0038a2e8493001c64c41fb800e424a0fcc00711cd07de0038474819f001c06741b9800e18320ccc0070a2d06560038618831f001c7b740c1800e0302076c0070cdd03860038198817b067418286bf0179036626383a88093003406c4007831e038400383cb054603b40248cb70a3e2f720c7c0e1078a001a024c0e1000e0f2c1fb8049054606545a28bd10066063c276871b0e3a1c7c3948f571ed21a6c89182a3168a01245bf91110b2a2efc5c280751a1e086c8398bfc832b03b428f804901da03840038b55093a1b3c34d8d0f079e333a0c7c4ed09b61eea0c3c44b149504ae27b846c81db07ec0f781fb01da04440c78b4516f207dc20e812b030e07ec0f68bb9032a06d4017804f01720d5c07080070d521abc39487490d2a1c9c35d852707462f741e18bfd077a0dac5e84195830e063c5bc83fb1689061e0c3818f850a132a0c3c1f706ae03b425a84b702562f5c2ca8b79083a02e41fb8b4509d6136c01781870e3a1ecc5e88ce7072613345c14187836a1a540358049036a3d5c36586951862063c0fc821b17fa41cc5df40ed81c2001c0ca8187022e03b41b8911f08de0fc40dc8bc318da0b0c63184130822420a076c24901c2001c0ca8187022e059c23783f1037212d425b8375092a0ef402180e9018a31b421780ed08222b9a24ac3750cae12c425a86650be60e6c8bb446f837203840038c7108de447c5d1446f850a2fa2124c46f0372317c1248bcb050a12a45c6446f88de165c12481fb03720a041418bc306e22f4427b841907ee12542f28b450d4e176c5fe87230c4632b2237c24907e22f8c1408c9e87e30fc462881f6849307bc0fdc46f049231fc140828303f5092623781b918b603840038249178e0a1488f8b88849309240e8437181c20f2c003424988de06e462d80e1000e092431a84b3178e140c14283711712031465844b381c2001c31a8c93099e0fdc02484b3096a310c645859706ae22cc2808c831eea1c747b58c3505a61ccc011820684930fdc23780e1000e092445984ff0a02324c6418169009211bc25984b50372316c6218c8b0b2e0d5c7ba871d1ed6132461a424988de038400384b109662f1c1428c3d171106e613581b883f722cc5e341b984e2090c0fd84cb08de15dc2da826f01c2001c1fb857709d6012462881b917c60d5c2cd84950bca1044124861d0c6a16ec5fe879f031e1b2a24ac46f0c5107ee2378c7f03f607bc5e5446f88de09f4459446f88de1252254c0c501c23044003449584f609f45bc446f84ca09ec0708007223e2f0a236c27122710bee10689b8859b13ec13c8b7c858709bc5a6424993b6132a06ec03701b907ee137828118bd07de25984b509be310c2b98b9e8257165c2cc812b17c5063e295852d17ba32e45df412b994e2f0a080c24915d503b663583d518cd038632b865f090a038431b83c701d90386070812b0202332a095c4b109661de4095848712e904ae25984b10ef225ba076c0ed096212cc25b812b09122bec56a81f707aa10540c741f7884e0f3465b412b81da038425884b5096604ac4b6896f12a60fcc0c783d519d63144334418f8842109c3348c511a0a335c1c98cbc825712c425b895e81db038425880ed12ca12c425b8aeb07aa15140808ccb0cbe195c242863b0962158c58a84b715d615bc176812b22e62a9c11d8249120504ae0808ccb0962158c58a89bb09662c34236846f03f6063c553819d0255063e25b84b115d60fac11d89028257074c25b84b115d615bc25a8b0909520ca47b9867d0e2e1c3c38c83d90ee607dc2e285fd14e1040607084b112ca12c42598f4a81db03840768c0317ba0a141378b9b213e31aa076c4b1148903862588689148a03b40708683050a09f45ee81ef1911038634486830112191c0a08cb9078e31e41e084cf09ba3d547f9812b0202038405c8c47041a344a080c08918f2133c7aa83c70d122ff4310810081c300dc27d90770e4e1ae414280e0825732f46678bd10c422d22080c0ed0d06021c0c78141096212cc25b890315d62c3458c849506361dac546878d0c1204ac1f5810117ba2ff463c83c10a52026c5e840ed81da1a241d08683090a197c32b84b109662914586846b058615cc6018cff0c6e188458c42c3896a12cc202903d058503b634484b109662c340768683010e063c258846d08de04061768903148a2c6413c826d06360c745468aa7059a067c85e833a81db1a0c01a81b306aa021c04480830c8e063c0a084b1096a12a425984b7120629145758b0d161209e423583a308de0404553864b01de03b435980da820312d42588b0909662c3418b8a8d05f629c415981011fe6322a341c68309951a2634186698856132a325c329012222340cf87308c8f191c32584870cd212c425b8087118a26dc4e783eb10f2272a341c163031d) (ReplayFast.packedGroup 6 0x20c20d8114911f13fc0f840958bce13ac04a409b884e188404d488b8812092a416c2090f451ede7f4824a8c4b188c3128ef686d71f0c3db4103820620b204dc09b06d520b6051914e8c07180c35d43b7905a0eda29fcc190a7e3002444c2711d7122162968b6091033a5c77c487f8a5a083437c48799f061c6a43bc611063d21d611b807e84d709ac1418dbe90e3001c015486f9df23b9473b886d909a111a435ced91ac63b3c73888698066111a3d0c71b0f42166204dcf830135025e0918096909f00cc01c8d468f9b38bc77247718ee2213c3e6486789e630747e0486586ae123a431cfe70a41116622c899c880b0a1469942c385861012430c9031216112c489485f8a5a1be20c3c7a7030e291242ecedf0d4638ca42dcecf0d4638b202cc01f00b121062eb82589077210441d485983521a3c1a748578af208fc7d08a3e85b70d2416d80ec8987162c261485594ce2e12429c581014a08c2428c0770775177607684130bb9016600e813f00b101860198060909f083c1088e12909b00cc01b8d32909740a4068412b9bb63b8c0958ebe8ee31dc471c484980ee0f42350c54b0cea1a8229dc22b0a75211e6b686211ae1033606682e8908309ec13b8e428b6b16d4716483b9c660a0476a48378bae096a419c68b175d20c627283e0905f1dbc599482d905a2a7c1898946900f1374403482d860e0c144ac482ba30a392a284c50d0a11104620884251b41209e59a891507d62c12410ce5b083a368a1ffc4bd07fd16ee2dd89c113460c3448f481d84ce391a128c67304a10ec61bf83b10759206e1f290108fef057c0ab80e08baf03243fb446f8bae10ac23748178cce19642fa48159bb638dc1368ebe8fab033406487d504ad204e33f85f4900732cc61988029023295c51e88d6901f0c541848a2a901b19fc2ba46c7866a1b1a404c6630cba169c272480789a2159a402c4e507cd200e2158f228fd7379c2158f1284cf1fac13f82671b951fae762826d1bd51f6e018910a812b107404a475783063e723a3c19d0ead04be0d0812e88db11b448c46138e8e1faa236c3030fb50bee27a82fa86f71a14236432d90020dea167c32d059d028607b80a084bb168c12e40698c2601a2400c23f003106660e981988e83066c3a0475789561d5a3ffc30914251ff629091530a1a39ca220c23f003211023fdc28104d6389a3fcc5a520de3dc2325c64b055629b23fbc0cd01c104e6011813919bd1cae5048a070b622762359c6b315bd11ee161847a8883110439545d78bae3c7c23743b79262288c1868a3880bf0edc21b805e8feb26cc4d082af131d0e961d280ec8fe3262c3f889808f47267c3d147eb8fd644244d447f38d0218f23f8c30d122d1fbe308874a8fdb197431e47eb860e0c1449247e9885a107477d47e78cf60cf23f2c9bb139a112c4e147e191220c9a383c4090e0d06660048198832b135c26e85dd0329148e0c685228fbf1d1c497830b126d0b7e17e892e84bb0b7c066825c8fb70bc4184892c8c37186c87247d78732104c89747d5866603823ddc7bb04221f5239cc4e90e711f563dd820d1d451ce628687388f6f1edc6a747d18076092235fc6590cd6164a0fbc7cf03ee1afc1c847cf80b603ec1c8476b8ed6383a36cc50d0db22d2a3d8c7b1041a084473447b78f6e35723e6ce8b1c5a083476d47cb8ca62eea3e4c4d707211f1e01c84468f8b0c2c7f147c38f86350c1078d488f8708341088d588f77462c70d44b5851601f425a47238e46153204ac02f01291ede1058d7a8f670214015478d8a5e1e323d8ce07041e382a3c6c06f07aa452469147719d32082c76d476b9cd6082c73f453f8a7e03b23b4c0fb0bb908261048309062a0bf4541474b8d0218e23a3c303061e0c444a6473999ea019a399c5350dc11cc62ec90528e5f0b4c12b84dd18011cae2a183ac8e4700ec08c470b8cf217b2384c0850102151a265c195099519a6334828a85b714fc16d47078c3640ca175c13501c2032417542db85b6080a359c6b314650ade34582b68c670664151462d8c5a18ca369cd9d08091b1e2ec80ec8d8b38741388d968303116c0c046bf88b6045a30ac42d085639322ebc42d08dd132e30a83ac874b0e942eb83ac8937126c26590fa80cb2d9403246b38b622b72249cb2d09251a9e00d911c819f0b0c0678fe88c6718cc076432385b2055c191469588260e322ecc5d90baa0eb2346c13b090106c609281b08d1303b417581fb0bb91a0e16c831e8cdf0b6403e8cd08cd30b6407042f384360bcc19b86310aba159416183ac8ccb18ac31880ec8cbf17bc2f880ec8c9729941568a9c8bd3192c2f385e91e2915d62ba85f48caf042408780e08c973b642f28ed4849f179c275824e8c8f0e6421d839e8c5301d43e982008c3f01cc045461988ca17da306c1d3001207ec14e83f10759181e33f86388bfb062c0c1816a8bb705840ac80e08b7716ec185830912d516ee5568315129116d61428dce8b3b106c1de459b9c7e0f5471e459989da3e622cac04d0a1a33ea2bbc19903cd15ce2bd80e0816702cc05880e08adf237c47c82af11d114f64c6897d13020abc3d34527855e29aa23dc01b08f5148e330848083d713e40f5451795260fac54d42d585020a141378de305aa371a280c1fb04b10eee29e83ba89bf14ac1aa84f10b2e3e3c7c644db8272))))) (q (q (q (ReplayFast.packedGroup 6 0x106a39cc303061e251a2a3c58b0e7104e60dd803d1eaa151c268813880c300cc82d80608fbf28cc3e4c8971f6e2f62280c7df0fe109a642091190a01099e133826910390be64ca82f91235177626e85dc87130804101801d0f9108c65fc823110a60e22141cf1b0506381249ec93d05bd13c627584f11ccd28de54c833f12a504e603a8138945f198431c40cd908243ac0664a21934a284c4904a1f841a3a6a50dca5d005528462828390901f0b141cf880f142207b487082bf0d9609041cc86310c56104c22d811302163d3c070866f10a61f5c0099004901f0e7c508918d057e203c1908327066604c4120839908b63d3c1d4480f94221b2a3efc80f0fbd22de47688b7156528462b182c5073e11841cf845b07320dd41cf8449047a0aa415c89171422296c58c85b7166d284633b8a0f060e0cf4389874f0b6229dc82a8b28941f1e9c2d78a44922f2a9c55a85af156d0fc627b83f08a03245c2804509825a05aa053c071014d0fc6415874b0a1236ca06fc3f101bd1cc639885d8941b06640f349dd87260f8a23cc65308f1276e0cf8fab015d1cc6306873093933c2c20e8de6938f291452d848714a1267e86285b48fb713e43ed425784ae267a43dc0a3217111f618c847c9037006411f887a83ef07dc1c6468986661a2202fc01300bd185e1a986168c1b070430644a9807612a230dc13d0c35124e15484928d970f1c23086cb057e09041f289c68d97300c1e383cf08c2206c11981a9108642c41a788070ca21954365889b1e7612cc37089c68d97118400c80891ff222bc072825b0d95206e1e383cd08b6206c12049c7820243342db881090d721ac4b246cb87023d04408456b8ad615b4365486f90de29124e2c27b1d9d0406080890287cf16041c0c90f07020f9a4dbc9cb118a0fac4db451b8a36444a4e1c1e1046124f6187846d05ee24f24dcc1ed10a6090212bc30305ee0c4454140cd84b2033412b49a993520c3c18289a493532484181894a8b4703147a385a304a9269e1f282409037206c0f8499d9636241c1f58aee93330afc421486f905621bc6bf498183ba090216fc46d142e0b7c4c0498f857221ca4bfc3ff0b6a0ae412c497d96de3d1c07c83bc92bf077408245b58b6a09ec13b827d1b3116d62da82810506365a3eac6530fa9256649d8969055e2522458c8b11d6d25563ab824d008209224a7c399220e07c24a6c5d704a91e76324879c928b3d3c8088230927337a41428e4488f71364291847a8afb1b841f1857d071d212e4258f70926b139437048bd917a25541f5894e925f06ac2308116925b37fc20e8f32888710ac22144f789f213dc2758e4e87cf027c1f34919850a377a48bc33304a9243e015809f1e890096012825691f701e447ac057014d206e40d839891df00cc01b8d2e91cf289453f82f9129120b621b901085cb16ec41682e508dd110e2138dde86273f64333844286030c04189914b12b10c4e18982f91511238e19883331059234672385e51c8522e64f789bf157d22de1f58aa290f3209c2d890cc81bf21e4076409f813e037a3acc05507cd146e32a8758872f175c1cb44798caa146a23ac479074501a6034825482bb11d45e4415582ba055407048b59b661d2c6bf9175105521e60cc858290e323ac484830d117d21be3df8db290cb10f431d45a38b4622ba412c8fb15c60fac56145a1954e219417790711519110e07d84430ca62092172cc0901a20b9417185a120dd0fe61fc8de890d725d4243896e90cb2a9c1828964904b196c33183a48ff71fec41246df98123ffa029c6df00a521264b888c107d6257a3eac65b0cc6199c1d245cd8faa09622e5c8790aa1025e04b86870b9617323a5cf211bfa10646f945cd812e1a1c3e585f48b9717d4196c5cb0b9a0cb2241c01b090504ae0b39006812f04ac04b884910ca1a043a58167176a164a3a5c74b109321ac424886490d7025c43280e701ca0684422823f00321afc1cc8151010621c2432c23f0032025c431c8991391212660f81f08ffb238c55c47f5813a195a34aca3315ba0ac454c456f809a14344314097812e04ae60181f0812f08fc04b81f11092123a04bc097079e1afc11e823f2002193401d889b0c3e28fc0388657073e0ddc0f88cc905d224fc2f48adc812f08fc1e78119185a12cc7fe83c50c9a1f2c39090471136264c45a8097047a192a04bc097047a04ac293d069064d04ae11e81191ffa30b411f8097079e264c1e284b30e42193444d88b50f9616140f8886f224e0c9c748861d0d02126434a909b01a204ac274854f0f121a6c3fe4097879e1f2c82383c509661c84326886b10b230b47fe8119090a08fc44d8993116a07c411b912705d21d2c29381ab10ca1fd42b7893f01d6002c45b819f117227c45438ac115ca255c3008096917319ec157893922ca298a45bca9d152a16bc54f474b8c9a1d2a293cadd0a4e2a62435c859185a12cc7fe8119047e161444d8993079e0f143268721116a21ac49f82e9224e07c245ad0bb08b61f5c897868109b2439425348b391ae23b41588912916309f41328dc0915300dc0198d34914b10f431c45d98bb2411a451c2371681227e20d89c88c97192c44f442f80f210ba44fc7a714220abc51144c591363cea0e4c4c51f22072244ecb5b0da1226e00b8fbe91330224041841a912b0d5c51f48918112) (q (ReplayFast.packedGroup 6 0x7e043801f010a09341628029010a069c00f81930cb2154c0eb86671e76031c7ec91768053021400f824d058a007c1cf8085034e0f3400f8193049a07bc3be86590aa6075c33083330cd60cdc1988f3b063e43a41e08029018e0db41e5863d0a860c4c471815d030d021600f8085034e1d5c3e88118810b021404c81a701621f4204cc06d003e069c3f88116810b0b1415f801f1efa026404286830152041c05940a98e5e01d40df801f064e06b40d390c90db645dc01e849b1465021615f80851e76031406187e0810b007c15f8327063e069c08b8fd7010a28b204cc01f073a0e7c0d382bf007e02c4124811701320c7c03687f081330afc00f81a7022e41247eb80f7046a047c171808583821fc2030c413071d011e6dd89d51315007e0d380b1003e30643e8801f037e1c24058801f1832011c042810b037e069c11a910d013212d2023c01f00c2011c22d8457087203ec80680b11832069c7b1813900ea14ec05480b11832069c7b1807d146607bc1ff40a9983203341914047803e06fc384801f00ea14ec60c80b1075202a402382b504720d345a087b50bb9011e00f80b118320ea4030804708c21a0c0f68c190162069c11a81ef21d242c45a0813d026a047426e83a312fe21ba023c01f00ea14ec0588c19075202a40d3804708cd01861c98060827301d429d8239069a1ed4153411f983201d45a0901709ae07da066c66f05b218b485440a9983217bc2f8865f05c214fa030c01f184a133c11a8b40803f069c00f846308c2011e8078844804339341068ea6803f007c6018021003e0f3405881a703e2074c00480470fa20712023c0210162011c0f881d30012069c3e88298808f00840f881d3001208d411d80b1034e04e43e891628043007c1e68111017e042c05981a706ae0aa415c82bf03da033422d80b1031a0f340238501004210241e7846f0b422912010c50107fe0082023c3cd01620634036811f017e069c11f80a903b6090c20485cd129a175c12e8807181202141e783c703a200ac237863b0376011c3388061154e06c414282d5067e15041ec895c83b70ffc0dd41d1878e2f4c37041bb879a29141e7844307f106361e680bf034e0c7c899813d074613dc0c640cd858a0afc15c801f079a044405f810b016603345198845023e0aa41ff825d079e18ec33884da819b0ae400f83cd022202fc08580b3015244cc27b87de803f08ec06680a9034e02c400f81bb16f600f479d8f590492074406187e10cb219840ed84e70c723edc4718b4e837706ec38441c5834e21cc11a894e819b007c05881a703e2074c00485770389017e74a8e35041a3bda010d00b05bd007e0f6823503de0afc15c80cd0216044400f845b08ca02c40d3821d017e04741d4802100be11d4437405f890a047c28180bf00da069c05483ff0b9a253426c8c09094e229433889a9023a1304510805f0f75008605f823f015218fc17286930042261c1b588a100ce45c43578d991c761c9c30a84ac8043069c1ab823f07fe24e413486df0bae04a4010421d83da08d40f782bf0572033408581110552007c22d846501620f041c9803f059e0f2c04c806d034e08fc054863f0a020cd410e89c70102148c50d421d8d260ffc12182690dbe24fc0d88009186e08743954335927239ec19a8d7722de3912066c111034e263c06645379cc6083475843359b1a39947958f9b1e710b3e1e089dc819b069c1a2831f0666007c22d80b1075204f41d19133026a07b40f78111019a04740c6c0a90f9221ba066c10b034e0d5c08880a9072600fc1e580990056008441c8c1717b214dc2a382ce803f007c066818c838b06f438440cd8162069c066833503890336058823b046a04e40d38595007a07443a28817099e134430380cd049214044588a328b2b02c40d381f103a6002414c8577821212a214cc06d0e1104e60d38327063e19fc19986110272071607c84a9131d04e619981a7038a07c401e8249027107162bb86331ebe3ff20c6c23b003e02c40d39163007607140f4896504923d640c686590cc21f8431c85010c9631f20e2c01f034e458c08480b103e2074c00484a8803f0b1400f41038c7e140200fc081003d017e1b588a100ce3edc28686af05323c0a010c8290f65007e0f684670042040c0f78111003e02fc05881a700be01b451983ff0bae1eca02fc10b03de044405f80b3023a0ae402f4021821607bc088801f017e02cc15c80b1034e00842ca81c509a916563fc85cd09b2167c1c6909a89ab0ffc51941c5823a017e05491330fbd008608581ef0222007c05f80b303da0afc15c84670162008402f811d01522b1c43788b50e9620ac6bf8db3123a1ce40e28fb70b2a44cc2c58f02803f07bc15c80b1034e08fc1e0803f184a0f2c26884d50b9a0afc48d801f0ede00aa48dc11107521f84291891b11c60ffc4e38ca28edf04d418f863f1089007e15f81110552007c54c8a330ede25fc26d811f0fc1136e4a98a3701ae2b1a171c7e105c5030608481bf0182195c26d828a9313074c00488731ffa0a8a4b2c10506a2119a03ec07d05ba2f1441b493f8b6e400a0d8caa712ca2c345848a71033a06c225ac10b096a0ea248ec4f70f9109a62eb82688edf1dbc89e491b8cb22622280c6130a01018671d80611a91210639c891d060a268240ec93f1fde0eda3f8c081010a) (ReplayFast.packedGroup 6 0x121485d819d0cee06320cec051217602ec54a418d824a1ffc4d640eb80a242ec0998950817708f4028c13300a242d44a887ad092e02ec8348acd0a722b22028c0bb00a245fc834813301d625a44b3894912d619cc1f5819f12a2256c1b18fb908063014242865312c2258c2e2818d06863eec4ac418d92d617fc4a4832900161c3c3b985870b7641e2075c0bb20d203ac5568b1d0cfa0fac5668af106c630142428b1301e704943ff89c081d703ac0798f5d155103ce05d80eb1eba03cc35089a281e703ac05d819d07d606346028f5d154903ae05d805122fe03cc0ce83eb031a3014075418d803e2ba40c6849706c50676587849706c62b22079c7110f221c5c38686c10e1e45fc00f800b024a17fc2459035203229a41d083e5133a19cc079889315522bb4194830d07ae407c3b985c309bd03ce1f58743154102ee8348133003e22fc484819d12020cdc85a88eb10e202ec0794337803e23ca079c01f121203cc45f419d803e241424b8c0506c60632079c01f089902ee2458125033a4282028d0690266007c02888bf1212241429b83d3031a42d41b188eb092e1d0c4804051a2fe41a4099800b0a7642d41b18485092e01444b48967129224a44b589630ae217fc19b821f1275014605d800b00a22ab458e8a0116260fac07985bb204d03ce57888cd16160494047819b0e2e05f4078821f14e501468bf805101d72c442d88a4280a302ec7dc8671024a01444fe8aa9011e0c343a0874701a603ac49740bb86520cbc4f5405187d617fc0cd8fb90ce245fc005805113fe27d44f588cd061a3d745ff89f70e1e161c456405180a21d0c5554051824a066c028870f1eba16c451240518ae2023c2ff86ed0ebe1a943b98fc30f5e40d423985c50b8e444402880bb0e6e03ca29dd0690266007c5668951159206346028539958a1a844d64537a0d2007c47e8909180a24042ff853711fe23344794537803e24144648571065e41a4484917f120e19cc09988bf001617143b9870f11e642d4226cf5d11d5061622684d11fe100260c283cd001114c627a87be830b007c87140bf89da28a2004c00903620612004c009017d148e620871b09da38da107c20f1d55146e04f83e289c71e2c34d8f6688eb10ac23a44a9884a1faa107c20f0422287a107ce17041e38ea16dd12905b512562b88224800b00140e7435b801212a219ac06d06b5070600481c08667002419a42078912081a175c33305d50de6271837882b700ec045815b00121252198c4e90f410b6e19882da851319241444517801222521bcc4d906f113de162861880a7014c35d444185ee41321dac3ad076a1102102c42f0409139e16285f689b7010c7a944c9882a34e2262d0b303e112fe8458fc886a719d41a944b78a62160a25ac58b0df112b656e867b153100b6016808a895708346de4475884a24b2236c04d09e63dda21fc43f1fca16f2213c787038b1b8c0e2438b806213bc5ca4069803e203a012cfa3004a1cd403443798ba61a9a082cf7b0c1a041206ccf690e52013c1ea80d906f108c65fc8853071608c2150d011054110662138eef08323b82213c427082a3b720b2c019001200ec262815102c611b423a823d05c20afc32b8fc9013e0404262816308ea05dc6dd84c502c611d400c82bf001211b4170803b02a2195c04f8fc9047a300c0b2863f104d11d60f7846d098a05445bd8009007607a404b824105c21fd2236c4c502b6006401d808303de1532004c009030b007c8704009830a00240e986bf079a025a0c2c23f21c6198432c8667079e04442f990f30c760f340c28659097e08fc40786b288af0f34407444382c61f821dcc6251dae188476d42af8f4e28541578a2a85ff07942ec425784ae0ee430e87a305fe0c2c50b4079858a01e42fb4439844e07c203cc01f0032068403c889903f10fe60f88045012d0eee00f90d680f301e41dd43d9808a07c203cc0e702620ccc32b80e5013a007c00c809f02c604240d083f70fa601541a885a31e8e137403c43bb858a12ca1c7c58b1c6d0d6e25b8fe0869b002c2a586790ae20bfc300834d0bc620d21a9c5710a9605ea1a6c67921b61e4c2f3858c867f0cac30484ab06b50cde33e8329055e171c86c8822866b05940e04251953e2a5c1288946865b2fe486581a683ff008c00a81ff09610c8e1468bf88627007c17cc241068a07c2172c4ef16d50b8e2e8881285c3007c072889a80cb01340328b8485bf007c12041b183de06c216ac4f30b9501861d28060859f18fc0aa8f43145d0ad63408592854f06841d1429987c21b841c9904884d3194c35b425d9d1e1324774424d83be0902116c241045a07c211cc2f1143108d634f8240843b3e8c82c8ffe840f04947d641fd9fb608520fbc51711d1076e48f892122fe248c83485af1249075e0f981d3044107462fa832d0b25071629681fc837f19543f641bb88521112060c1bf083606ea03cc10901ce03940d081bf0376007403c812f018107060878109003e22520ddc207040a02741de41b183d2025a0d6c3c90a35069e883875903cd064e564818d95760fac479415d894a18fa09ec4cf211d04e6314813121d104d61e6811f879618fa066c9191c75031e1e6913481872a6418489528163188456640a98a2214e204cc5371e71021e236893d05f20b7a042c3530d5500a614783bb0c6d))) (q (q (ReplayFast.packedGroup 6 0x89c76a820105a60c8c773844f0d2d133e25783c10ec2217225dc4bb1dd60f041cf44bb89623bd4295801f00c639d41cf858b03d238cc25a86f9007e3a4c10885571daa0f2c0b18ef10bc603f2258c0631cea07a471984ef08d20f3476f803116623a4c66a871d0e4e1c7c3948f690d5e1a6c8928ee711760f4c88883c71dd511a61e6839e80c712c42348ef50976018c1e68edf088e33541f5871d1eae3da45c29111043642c474944bb806612ea031c04d00c611a477a86af0e4e335425dc3cd1dbd12c677583c71dd6143477a8d0f0f061c941e08cd51dbd11a60e981f10a1a343c3c1872519aa2dec76f440f807223ba01bc037006a3f721eac67b0cee2ce21cac035042209fc87f4081873e0f2425d4071810201d4038853e84b7226c2ab84b0831b1bdc2e840fd81fa37441e6818d1b2e376c6ee84e90b1603f46e8825b099e0f041e58dd51bb214ac310854f0f121a6c1ca87671b6e12d469943959bb63774274858b19c236b212dc0fd1ba2376c1e083cb072a30920c6c0fd16f6374207ecddb09da0f546ee8d330f561c747b48f5704b603f420783c708d236dc0c68dd488d307a46348dac84b70f546ee8ddb1b2e310438e8f57081e36dc28f83cf04b5103e69990b11662086c5c28dac87ab03f42c58dda81fb0d841ea80fd1bb50f561ea8db7166236b44368dda87ab0f546cb8039081e08346ee83cf0a461c7428f825b84b60a7a207c3d50d46365a1eacd331bb600cc22381e91b5903f66ee80fd1ba2162c0f4886d1b5903f66e88d9718821c9c36b80fc872b37746ea83d1072a374c1c98118872b162c1ea83950e5a1a5c69942ff803e006426684d705fd096e6ec8f69078e375487b850f08d203446eb40fd9b2e3744207851f041a03f46db42458346168a07ec5b5053e02ce1698c0100ea1cbc26e85d704b61b0c27d801701fa02cc122452f8d2e0f54467872c896b14bc10684b48a2b1454202c27b080914566a3827d1a5d0a867bd83910a2a0a821fecb7b0361088e09181f504450b462ac855f1019028e37080a305a1001614084f90b2e16fc235879f0f4a1d2436b800507f9168611b85a08bc738cc77a85dd89ea07ac310889c89c300c48b541dfa046129a0bec501115e095a0adc1df025d0156084810f06ae00640e0815b00aa1382011c17d06e2008c2eb84de8bb71ec43b545d99022433415888b68baf08a410042cb803e430a115c2cb01d905f611591288017002c0be45d38016193a2e8c00b0eed03060d0842f018109a63088c0a825704ac13445cb81ce0e2a2e1c01f118916f656f8953091a2b1a1adc107021a0d6a20bc30b153107461e6858f082e1a1c0f681d0882f06c440f40b984f202e420b90de81bb13b413a8429028a037216dc01f02c906161c981848407080c16d828b09ae137407c8768884b081421289c8895312a410245bb8c9a3e4a2d1c131062e05aa2d0c989012d165615f82de8b070274120457f858220ca2bbc46306ed15ce2b989fb217627b22b9c2df13da42d44fd45538386084a183c30706060c2c524430793820c1c4c24547845e09022a0c63f10ee18da23acdfb08e914fe29d8240853f1b14137829e8a7715fc4e144c99b0e132469d447588ea24b420a8df8831f369c01b8e4e801300240c7442f801210ba153c009054d0186004806081bf002406f407d801201f229cc009129905560048154872f00241cb42c380120b0a29bc0090bb513ee004883680b3002402c44df8012175a265c0090fed131e0048664874b00241d2449d801219a2245c0090fad11ce004862c88db002432b4451801218ca059c0090165001e00480068827002420943f780120fda0a9c00902a50ea600483a88517002414543a380120e8a1b8c00906e10d5e0048356854700241514249801209220fdc00903f506e600481b881db002407640e180120382067c009019d11361c983d0887f21ac787877916190d4613082791b9503ce18780d701e50b8e171817706a10b8e15e82e3056e0f5e193807906410ec600f898086a317441a882bd003e1d744c043ab8cb6132a1c5c009034215ca1a1c3b1126908166f580f3871637a41a18d9901e637b427a83091bbe162c1e08de30a5608143bf878b071908161a18d991a6a0eac0798ded093a162c27a8ce104090eae1a180f31bda36641c58de90b1613d436886cf0f161a6c68784c7071b18842a7438b86120f2c6ef43439bd603cc6f683091bbe34d41a1838b07263784685877b0e521a5c1e08de2871703cc6f6858b0612377c0f78dcf1a6a13a46f385eb1c421dec3c1877f1ed21d6c3c581e907820f2c6d78de31bd210fc29580030a9e114424383aa86870c240228dde86130c2469a43298b161f1a184c03301e637b47e083091b3207a467c8dae8613070c28f80f31bda11b4102cdaf03da16d20cec20d16e103ce69a83cd1bbe37ac276819d01e63eda0cec1e90dba36ba082c105220d03ce6cc819d01e636ba0cecd9918821c7c34d871d1ed213ec4548361166236e40ce859922a614146f0805d079e0f1c6f48de30a1e44446f283d3105a0e7c1c6419d9b720f1c6f1818d87d64442079c38b1a6903ae420898314460c2449840bb80120812028d069035645fc028907f090a125c05d80eb031a2ab458f8b130cf603ca0c6c1ab00a241fc24b90bb158a03ac0d5805120fe) (ReplayFast.packedGroup 6 0xfe2082c561020906c61e681b1046e16442c7855b0ac208fc00c8069012e0e644a785190e61041628c80690b1e164411b810481bf197432a866300d207c411780de851b0a3480840598482016417c410f80d20462086c2ed04ae0eac17340f793be26fc53740a780d207c2021c043021e04342fb4043858a03dc1f78373008603dc053824886e703dc232875681ef00fc07b8e8106e6011426685f708ba149400f844f065a07c207bc343058a12cc08a80f709ce1174232801f089e0f042be44559caa386c3c68e0c883b048c00544118822208202ac82b05021074415827b1b66092c034811d003e35fc270874b00aa0be220ec7e904090f86280813104ad0e6e0f9821686fb01d41aec01f147d0d6e00481c0869f0b847ca4343808603a217fc01f08a903b635685fa815303b40548480859f099471242b19aee39ec78c85311c890abe6a582111b050aae03b848e806f00dc6cd404f809e1a62152c4cb0a6e18fa0e7cf91039d05ae0288b14825b02240528581048e1b8409683c502d502861d7873c80d3028422b8068853f002426d415386fa054a034c2bf003e01a4120909721ad01a61e6906900d102fe28680be80d301a424f408188c20202134c67f0d9106f634f84a30cfe0a2c86b84a504d2090443e90cb03da06f2145c4a504d7158c2dd418180120602060c10d003e002406041958516065405d42358d1e3e1a118c3c107c106be0049000835b45fc422406d80da2192020c0412165066622d840881d3031400480e8831306244e989cb22fe27442d789bc831341a44e54167868620120b2c3191331056e1a3824082a3054414f4153827a0e620a8c27b083904f627e83bf07ca0f8409e911306de115400c83e3059612cc26d8198827b0e6427e81ac825709ac45841079f7a118423181af1089039e00490ae81cb007c0bf81890a2e3ff2060c1070a2d029e00483ee813b07e429c400981ca304400440558b0a15ba004c055013a0024050c563096100260a88163013a19343f98055046e0394162811101ce068400f80190012027c0538007073a211204ec0550b2a015407280e7013a0d6a02ac0a1046604ac02a81a101820d740f88129220e13345a140c1814204ac02a90c101820d740f8910707362112095c055014243040608b7b073e211202ac01f00aa05940f8411b869e0a92084c01f136d0306050823d01ca039c09981a1003e00640bb84e708ca054c04f90d68143046c050801f023603040b3807905c60c844cf83fd0481030640982350255028627380e501ce0424232845d02b6028411881f1027a03020b3c1330236059c151c4651465059e273811a82533f4c151411b8252046c0d08fb1073a0b3a094c0550251055615787fd05560ac453d41298236059c0d081f102520b3c1fe80e501ce007c1208b7b013a02841cd818908d9046e0b381a1023604a68b3884482370b3c08d854101ce03940d080f90a32007c00c805d0af60a8c123901082370bfc167816701ca039c00f81f1098a0ff408d8129048e0902094c0e70f9e13347aa411b81ca039c09981a1003e046c094858302a605541dc882685ff0b3c2a681090ab20bfc2a081292012411c1c885d500ae25f22a0c0e501ce007c00c805d0a8240422acc54d021215640ad91068ab304cc00f82cf0a9a0e4c0848129012e17622a6c2cf06ba15342ac8b7b03e1156607280e72022091c883454d873e0b3e099846722ee0d741674541813e172a167c64b00c5059e00f838b02120b3c0f8815b0482158c120815d02ce16ea0adc01f0032056a167c38b0212068407280e7003e0ff40f484c5048202740a982ce8a7f2dec1cf438b8342046c097c01f00322262094c0e501ce007c00c809f02520e2a050c01f0032028409745238342007c00c889089272cb424980628a370fec7f291528a27358c7698e8b1db214bc768450f84f61bea02ac01f00a9067627a819c875719441d5426b84ee09aa27dc31b0fdd138601c84e080fb062c03e437989a20de217fc2b905fd137602685c0876b20041da44d785da20721f3c03305a901f60bf807c848f091c1f3441d84ca09f46ca438f871e38e20a4d019083a052225fc42b082a051c0b98432896f06a48b141e78466079a250c075226d11ee07e827f1db50c2613c827306110f5613e827b1b510d3e80485d516dd0b461a0902507a90a861a09025105d0a768a280190a3508ae33f822a846b006416882348477150419342238dda1c0c11141e3803e17820dec67f15962fe20d2c1a5094205aa023c0471fa106661f0851b018a202200ac1a9069e01b400a865510b23f2400f81990a99005600a87228083010408c41999f42435a02cc23b0466016428984b680b308cc0f681e903c6016427e894f097d016602c81ed097d016611981e3220e07b432281bd0d0a0a7418c86350c560d1c0cc8a0d00b215741d684d708f50a760f6884283c707b40f181e50aba12dc14e862b10850a760de868501da1b1c14e84fd05420e6425fc4bf21ad12c622b849f858a211222bc01f08ad0f261e4849f073e18d4317855d00da15942ba8563099e127e00f86350786127c2b188430961135e1df8398899f007c36544bb8eda252a258c9a721ad018e0318d6a889f45fc86b40639de612c477a858b0976018c73a81e91c66133c775852b096a1be4749821100ea)) (q (ReplayFast.packedGroup 6 0x162086c01f0f81006600c810c845f007c11742ab803e0aaa2e7c01f11e9054e00f8152837b007c0de45cb803e22ca0adc01f02b504f600f813c8457006411544a1803e128225dc01f0975096e00f825a8b3b00642ce4547803e151a2e0c01f11f516fe00c889e82cf00640b3402d803e00b22ddc01f226d08b600f822c80c3006403045a380322032126c01f0499064e00f81928b37007c6964597803220222c8c01f1371163e00f88b6870300641c045838032243a2bdc01f117915de00f8824813f006404f4575803e21e22b1c0190fa9158600f889a89070064241455f803220c22adc01f1325156600f88268aaf007c408454d80321b1a2a0c01f1091040600f8100874b00641d2448f803e123a29bc01f224d14c600c85748a43007c30f4517803e1db21fbc01f07ed006e00c801a8a0f007c3cd413b803204ea27dc01f10f9139600c84e489e7007c80244e7803e301a271c01f1079136e00f90cc887b006421e441b8032106a045c01f0115133600f87dc898b007c3ec44b1803e2352256c01f11b5120600f88d6805700640154457803e23921d6c0190759113e00f88ca8843007c489441d803e237a1fcc01f11850e9e00f88f686e7007c4854343803e2432195c01f10c10ca600f891085f7007c47042b5803e23e2145c01f120509ae00f88c084a7007c4764241803e245200cc01f0031073e10681cf05f508e6195841c844310a45b041cb8a9606be0578240817f06bc6a482db00ce02fc6bd81cb1ae622a40d78d49026a08820e5c1af16f6352205fc3cd1ae622a403381cb079a35cc0d78d49017e08820e5c06700d2179c6b141af803e019c11c81cb079a35ec2c583c1035e0f2c6ba82051aee14ac2ee41cb9ae6094c0e58d7a84a735cc01c806706523f046a987270dae07b41298d628473019c0e18d59047235cc01c81cb1af60dac2c5852d05a9072e03481cb1ac508e611c83cd1af508e60338d590a5a162c0e187c304721c0211fc0390d3908e6142826f040a0d0c6b042258b161b4427186ce844307a46a941d79c0e386c6a188691c2d03ae057828b047e09ac082864d0796264c3408373091502f642883d0815f0ff411b80af20f602f41458ade817b41ec05e85b1146502f605e813315b902be05783a706720c9c05e906915ba28cc2db8ac6815f0e9c19c8105015e26d4075842109f60c0c11c40af817a0e9c19c81d1020a161403381d7015e1dc406081ed06d608142ed802f0ade049e27784e91c9102be11f80bd074e0ce40e882250e221b9c0eb806703e6085c10984e9015e0e9c11f8105017a0ce40e882250e1e1bb44638c7511e2049c47b40af83e608fc05e83a706720744112870f0dda1c5c35880670b0a067c15a808f015e0fe411042b58eea02f44f889d7020a0ad42d889f2844b1f9c19d819f11f1075e03380bd074e0ce40e8823f118626cc4bc819f0cf619b4047870f13b61bb411281f103ae113a112c10500ce161406081ed040a00bc1128e490162382c09a8e3a844b13bc4fc84dd0d9e089434d85070a41113e08285851c5a3b6c745852d096a0f9c76983c11d9d10864c18339020a26d407582ef09f6265a1fcc0310add0be617c813315310e9e1d380bd10890e9e11e80f3a0d22a6205ec585103602f4162800910c502f62bb80bd047a26d4343832700ce0b140db85f914662b1c4d78953038203ca0dbc1050f9502f611e8a99047e06f44a981b7020a2b5456387810a4a28cc15480bc836f0414343828e836706cc0db8214848309048bf8ada871b0d3c07e424582662fd2120cae102d616dc51a4185863618fa09ac58b088d02c612083cb0162390c72280670b16151431f84210c4205ac72e8b18816335241e683c11c9202c41c9824500cd02c61e58e450162081421583cd1c92188409a8acc81630f2c72283cd1c920f046a48067048a06141c98e41026a105405842458b1638fc71e859b074e1a5a120c3cd1c91019e0338f1b079a3c0422b80691db2391c0e5c27b0a3d019e22783c108ae391c27a80671af200c412081cb0da21e2c7848f8d0daa1ab43668f691cfa013400f87b90c160fac1029111035e3a8a120c06708ae35e473e804d1c8e13d4018801f0f760fe40d781cd040a1b54356860a80cf113c1c68457003e019c3dd84a100ea089c1204067889e00fc1c6801f00ce01d411385570483105c1e58241048a0802033c4571c8e13d46bc803103961b443c586d50d5a1b342278ea31ed235e41e08f0922223e341f58066889f115c227438d88ae0e34227c44f1e0111b63dd885e871b041478d8d79046e0e34295852d1e1201fc751438d820a3c6c22b8e4709ea161401883f9039a1b441e5878b071a3c5a22bcb7b08ae300c78d44579e0207a46bc84f31f0239f2227ce4707f2147a20bc01f035d0fe672383f9018209ec76c43f99c8e0fc6142820487b327344dd85af139d080e0d48202879f04143c043ab820a19321b9c1051f0d08be00c868d2076264a0e9c42d0889074634a81ab201e06b20d8c01f11a504160d8823d079a04141e385cf079e07442b1823f00d2025c11b81d30b22419c11784ad153223dc14a870f0dda22e217cc19b033e251a02ac05507e1079626c81e51e8d0b9e02e912e845f0b9c56f4105836201a40828bf9012e01a40828bf907b10416082822e85cf105c4d7422f80d2) (ReplayFast.packedGroup 6 0x8441b081de835b06c416d884f0a8a078c6ab8359035906c61b081b103d203f42a28d651a8e07ec1088359017e06c411390e905a6357c13681d283f703f46a3825f1ac9077e6b281fb03be35b20fdc429083e018e07e835b00c5077e6b78d6503be03f4545827f01ae02fc0b481da83bf141c1e280751d2208fa0d8cd511ade35940f882db109a04d20d6c52d0d3a35ba0c2d0550c060a5a021c04307dd060e5128a27030641a46dd8a2a830745fc513411780120684097811680b30b1402c82688087010c1cf417791ce0bbc18289408037041400d416781ca0a920aec1051781054e22d853a827f067c17c40818102007209ec0e502b9043e072880a821b03940c240ff81ca0c743428fae81cb128c00e40e3936212fa00dc01b0769029e17e8222800b1054002406d801216fa030c4ab1b4d01668bf801d803a03942b2805900da0e1421e8041086e041403082df0b020f941df810d045601a44af83c9014e192c20c40a7803a04345634061803a039402c855d021a15940368385087a0e1c3428061008210dc03483c907b62e941ef8645075a10ec2b1810f0c76169c1a384df01c201cc09f406d803a03942b280690792016408290cb05be1a14053806d0306038a053c069003a0394082805921960b7c08782c90d0a19141d9855d0aca158c020862b098e0d1c27280ff04aa0de409f845108ba0074072810505be04342b28069014e423c25b410d80b204140a940e580b204140a980a2803b01a400e8059021a0394259817681cb06b400ec059020a007484b82de803b0104034801d0c8a070200ec05901ca159403483c9003a12cc09e834706f604dc1d185390b2e0f1c370413d80b203940d8856500d20104259816708ee0f242918ffd08ca04f431586310aba041416f831f0b020bcc2a681fb08de1a24113815b148904f60828393027906c603481de82b7056c07e82651b8636ac8418d3082b709c413e88891abe420c73640e582b60394020415b8aca157403485a281cb119c08284ce8143145c13a40578cf62cca00ec1b10142007402b805b9806056a02bc60f00820b3c31d401d8362039414c801d20560c9404490b302b50076082918d0722004c00e805b00ae132c0454299836202840728399020a201c1df84fd217e3672072c06900b241b40728e18814301a405081df8aba15942d18467008102860d88105100e028429985351b39028608281b100d2159c27f81f117f202840ef427589c212ea0d8c1b1002e42cc13a424f9b86093c6d842758932056a0d8c1b1093204144038fe9231a0f0c0348ffd035a120a0d8c499021906b627f815b821a01040518105035a133c1e3805900d207c48c683e502b626220d6c04108ca028a086c0a30082119402080a3020a0d3c26740a380b20414034810d035a1eb48c683c3108a149405141ad821a01640828069231a1acc34582b70a4a2b2c19691890a6a223c2b3410d821a0144563410d80b2151408681b1147228cc511819f180a28c424389b517fd0436020884508c616e456f40df8012148a02cc10501be0eec02c81ac81bf01042328059020a037c02084610ae9037e082804108c2155a02cc041020a01642ab846102190166834827518060b8c02082990c5604141dd82cf0aba1594034841301be01640f883a5044e2512171c0690256307c7a042cf820a18c41714275820a0eec0208275059e0b8e33f84ce859f09d42ae8565020a0eec02080690a62133a13ac069079215942ae86310c5609d414cc105190e0eea13ac105079a104c1d6881903f6037c60f846f020108d64c7853c825319e42c640c584ea018a020c469008208d408282df1f7a28ca020c041046a01a406281051e820b7c0f8815b069204a213ac50f059d04a603481051fa63ea422884b9025108d62348069008210e41198069018a08d47a0815104b33f4c22142358bee1e9c7e981190012135c3f085e8818b0314020c0690081031611a80c504b2095413a8105100e043e034810e84eb08d4062806904b2046414c803b046a031412c8105014e167c12a8547049a09d4263833485330414403410f87920dea062c0c5021d09d6034810508720b7a11ac069020a07c47d483b0830704140348183014a3fac16f41df820a0eea0bdc57115be2a1433a817a834f0cac0314177820a159c8898732812f025c24082410b62108204bc097047a0f5a04bc48104820c4408281a708421a1c171817705f6094c33b833d0e261bfc16283b915960f2c1b990f5012d069e24085b1048106660588e3a80ab095c19082048033236485d85d1020a15e43e5864d046a006408c84b31ffa3e2423b8393012e16840d081df046e0ff40d3811d064e414c2808199040a11fc21f8eff1e1a09d482f401988f2041411a85790b2642ec2e88bab0b0a0ae411b83fd03da0dfc14c8037023a140c1de85d507c200647d1804700aa2914183831115590ef62c285d1020a08d408e85d70732042c19083bd07ba41022eac0370ba9175e01b83270a02175603380bf040a15bc73c87951c150a662e8857907820a6223cc5d120920e7c1e0872086ff0dfc23c45d18012215a29dc1a9057e3ec2184c133064d09d6184853b1c6a09d4722453b84fe09e476b43099be2369418480fc89c3067c1354037881e138401b41f7899614ec3238390803f007c0fb4059803e)))) (q (q (ReplayFast.packedGroup 6 0x1aa41fd8d9280f7004408285851b3e3964274851a809b454c0768782807302bc23283fd00060aa4057801901d608dc00885852176116c02682b9007213ac121809907b20c0c03d833b015a025a03dc7130e1e1bf4376807b00fe15bc0178031050d01fe38986ff14c20a448ad829302e6280c144834280f71b6407b85b114ed01361fe80af003203ac1d58105046e00442c290bb08ca116c001803909d60134154811102260ae40858099097a117c1ff8cd9093a07cc0ca842f0176173c338852918560cf48a987110f061b9c83286ad0bf600c4109404d87fa02bc85d80eb009a0c9c7a08098809b00240a88098807302bc01c80eb122d000e03f807b000603ac11b803f009a1dd487483cf079602340f182d317b202665078a5a811b2d043f180bf0272034407484c9060e2a9a026c0eb0756013400183c100fe0eac0b480eb1f6601ec0578cd9109613245228515055204bc265808d00722a9c58b867b13b60a2a03fc0eb00dd01ee85d80ae80df0c9c28080be800702bc03790bb000501be0578039a2060f3a001c011020a161403780031a9e00e403d84471aa901ee057839f003201e2001c06f015e0e6400c80110b0a01ec001807f026a16646a0850505cd01fe20b840e8007041408e80af003203ac11b80110b0a350c296807f017e1f0c4e789a50aa20b5417a87870006071203fc3270732055c0b1815f006e001c1fb85990c8e284203dc0110b0a00e428f8c4106621c7c34d85b1098501be08280eb0b0a360c6a5806f1ab6041411b807f1afa352c00880af1b0601d41cc839f01d611342838037035a0abc05f9041064d01be106852d139e27342d88700809b05f405f403381d20462008c23d002200cc07583268067019c11e801101d61402008c0df020a1614019807b01d60f0401f8237075607bc117823d0022395c7978f311b0a01340048df700de019c0a7887f1d5d01be108862704fe0722026ce5709423abc193846c802300cc11e81ed00f607bc11b80991a9a03040f78e63020a399c1d583c1007e08bc0758da7005e00440338627009a05fc290813120fe41143dd89ce809b07bc6d38e6300ce05140828e670c4e00bc1d583c1007e08bc075804d0f761284314907b156e0c0c27880d10aaa397a026c9cf034a076a008c1ef1c1a01340da81051cce0d5401f80eb09e6053c70d832700de020c0af8455000e00ac05a80110e7644446fa83d308d60fdc0658e5e813308f40f781b7020a08dc03d8585013614ac0ae8d8b0df2084404c8067082e43a40698e01058e02dc765415d813614ac11e80eb0b0a05740338211072a1be43808d3d0012184a0aec09b0a5600cc11e83ab078201ec01f822f046e03ac2c280c1029e2ec4163815d041a0674037842682bb17746de414f818207bc0db80eb0942034c83d815c813700cc11e83ab078201ec01f822f03de06dc082823701d63ce46c780310136128420b907b029e034c0aecc17138d053e70284a11e72019c09c84f904c6034479a409b847a0eac075809b02fa019a04dc1051d6a00cc0f68e8500f608f41e080eb064e02bc3c68f2d089a045a03dc3cb0067041407583fd029e00cc733807b047a02bc28f839f0666388c141407b87fa04140198e67029e03ac11b83ab07a208f403b807f1d6a02bc35180190732082c03d806717620c9c0af815705d60224003802a806700cc0a786a3018200cc0a783fd0b0a369c0c7809b1cc60f1472b852b07ce353204dc3fd0b0a10a411088850a52228c70d4033829e0ff4075858502ba07b411e82371a9a00cc0bb8e231cc606c45a081d70a5a026a0d8c5850a52026a0bbc14f07fa05746a68033046e161403387bb168214a4311886682bb08441068067018205dc6de823702b905de1088067029e04141fe80eb046e057411e8e2301320a140dd415d80ea03040a783fd01d608041698c17088a200c11e8e22829f0ff40828f271c9e0574108820d00ce3aa411b841721d236046f982c705a63b2405bc0b7029d05761fe8e4f020a04740ae878f0dae23740608df282bb041479383fd023a16145b88f8d1d5221d478e414f8fb609bc0a740d3a14606e465440cd87fa07c203cc45b211101665228a81084900961ff8025050210440bb402580f21024012837700820334260805902d5033625483cb092101e61ff85b505723e8c0338fd9036e10940b580410b16130202cc58b00cd00961ff85b501a606c406984250b6a057415d893900b20074012820507fe0f2c08e8079019900961ff84a7004a0ebc0804079828201e43c280b504a906c602c848503623fdc2fe82bb034202720d8c485087e0af410e415d82ba034e2128b1707e2234204ac0bf00ce3b5c10280951e1901ee03d85ce80b706244d583eb07f100d614280fc800b016c00281e30069016e02d8d65079a06c407e884701a506b62748f6481a7016c6b283cd1ae2034c29583c11acd034e0d68d4700b635941e68d711ade162c274854f0f1e1b5c0f54035800a0e340d68d47006a034c02d8d65079a35c427a8d570362145442381ce800b06b402d8d65079a35c40e98d67036235b405f8d47072a084407e8005053e35a20e9c05b078235920d8c05b079635920d6c05b16f6359202dc1b1035a016c6b841b1835a35c4834801c835b06c416d8d47035a02fc108836703620b6c6a381ad017e) (q (ReplayFast.packedGroup 6 0x152413c820d1ab6142c7bf8225091a0122005c3c1078a01dc0d7839f0732017428c801108b644bc00b816b075e3fb2000c001085a00041e0811d01ce00dc257871b0e3e002c34d80610b16130c08f833080030f0408e80e7006e12bc1b48001001602f4030400b81ce1c9c36b805f0782047401b8da907aa0732000c3c1023a039c01b83690e4e1ae402f83c5059a00047338d4f1cca2fdc06e8fb71eee086405680ab001a012c37580db0286002a000c3c1023a017c05e83c1059a039c01b83690e4e1ae46a68f77016e0002077c0730649017e1e0811d03da039c01b83c5095e001407e87cd00be10a41b2871f0d361cfc44080ef04ba03ec1e980ff071e0fb207fc4af03da039c1e080fd0f2a1f3207dd01111760e7c22980d08147007483480a281df1c7439387290d5e449203dc03d00f5039e00482e11e7501ce03980e7062e15847ca40e7820e06a4073811501f612cc09b8073004e0c5c2ad8561063203bc01e81e91eaa134415585cd0c36046400c811501f6158420684a708de056a077c02702a207c416b823306922832073c34500e70afc03981310ea61944174807501ce00f403640e780e604c43a9865105d2105c0454073857e03bc1ae837d00e6039a077c2bf01de14dc01e852101cf039c17440ef857e022a073c65102e1022e2da802680f30d140f7836a80a30c44013c08b00a2022c83485df004e01e46dd816a81b300a4200408b804e022a029c19b0471009e0298a33004e13dc3d34053804e01468bf87a6804f009c0289069095a177c6dd84b080a31204013c5df00a228cc06c8027075e21ec52280e706de04ec0ea805281cf007406c8a45075e0f4424c80539b76296a013c051004e014c0c181531465014e02880d91466009c20183390169009e0288a5101b228cc1f585df1496039c19c8187148a0fcc0138987016a432c1f28375074210c4238875112661c64014888d14b5009e1f985c50ec61d943a786f30866009c218817906ea432c029849513b1039e0c180511496294400e86790bbe29141f98dbb14b61a14860847d12662874244833f0ad2161c2c482c31e6901462ef9069108a043c09980ff180a039c83483eb0bbe01440778dbb14a903be834819f0cf2177c08f883f126e293c2e283f3089604bc33687130e2e16ac2d9874f0f521c3421984310bda081c077851d0c0a185a097c33920d2087c0aa411f8bbe36ea07fd06907d603fa087d0b50305039e83483eb0bbe039c07fca410b5e28ea073c8cd20d22112072c1ef12a902f62c5816a816f09f46d340a9850a37ca014c02901fe0c740d180e5078a043c0df83c10112002405e8509070100a605c813d094a03941e080b700ee00a433f815f02ae02d41cc8007015207da05cc4a5021a3f7a05bc0b5014a059c03b8089083502a609e831d016a128c04fc0a5016e034204ec077002102568348308803302541e0809d025e027c834801908c601442d780b8813f025409783c1017602761f280b4812b04bc01f80950106068c04e834502c62d44612409d812a0f0409783cb0f5a02ec0b7809d0dc2062c073409d834602ec32a851107be2ebc80d81ef00120acc04e84d4812b0f0409783cb0f5a02ec1f2811f007e15842ad85bb09420704290829d013e160c2be86630caa197421b843b01520d5c3cc834b068e0ba41808094823f0f2c1e6811f176a0c747d085ba825f0e4c097818902df0f041e582310766432c1f186550b7602d42fe80c1175d04be5bd839306da0f0401f818904620ecc865855f10f605f4097816f2255062623080d108ca02de05b85b701b1016e02d80d08303072c0bfc84522fe2b7a06fc21b0169016e069848d01bd000e001805a80af000c02b40438006010a00fc003003d02a600180a882d7000c0b5417d80060bfa0bbc003031105a600182a082bb000c1684071800601c20a7c0030b29051600182ca8273000c2a3413580060ec2097c0030625049e001822c8213000c12641058006064a080c0030b3503de001859081db000c2c740eb800615ea06fc0030ab10366001855681a7000c2a040d180060402066c0030211032e00184fa8177000c1dd40b98006138a05bc00309b502d600182de815f000c349409b80062c0204cc003164d025e0018970811b000c194408b8006295a03fc003156501e60018a5e80d7000c5024059800622aa026c003114d00e60018b32804b000c59a401b8006282a00cc0030aed0046036808a800708f405790bb015e000c1cf801b030212840828237036e0ff40758003015e0e7400d8181064e065c1c1839f00320eac1e0803f0ac20db41e580110a0208bc2d2843f051a1fec158401b80360ff4057801900060e7480880cd073e03ac1d583c101823f5c08b855b064e0e441e582e909b21b4c0128058803702bc00c8003073a0e7c11b83890b82128403a803f0b39004600d840a800700e40578019019a01e401c803f00f60eac1e0803f079608bc1fe80af0726000c02680eb00220414250806b087e3cac7298f29096a3ab2035c03f038212842b083fd015e0eac1e083cb045e0e4c1b08039009a03ac082801108a6101c28083271e0a3c1c0938199040a02e4289404d80720ff405780110b0a0dd4001839900d613bc018804c80d700fc035807b810601b2035c3c107fa00442dd84a1038201ac03d80d90a5e) (ReplayFast.packedGroup 6 0x25b44b985c5009e01cc4a1404f8ae20cbc33a8601031a3bf201cc461009e13dc01c85b1004d013e02780570b5e0a2a02bc04f07d6152c18a823308b6000415f805721ce086202bc54b0d420c5437286ed0b5e15cc5868aeb011e005c7e183af151a07cc3838734809f152c27b83150466281c273801700e62a3a026c19b08ca1082025c2330106022402581ef00d9012e03990e9003200ac0008021068a01e410785db023a3e02014c145001e00ac01484a500320f4200fc00109a5004605080b500020044026816b003e012c42981f30426044402883f1004d013600880b5001e0134232803d1569013605a800f01420134154821b08920cec389874f0dfe00f4232845b057200e45948a7707d60612026c465084200f62db80268023028405a800f089201bc026803d04a6119422d867d068210841b987130e2e17143a786c101c6094c1a087170d821084509814d02420354008403d814201bc05a800f009e116c55780ed07ca00f41d086eb0e1a11c48168ab0809f0134050806f016a003c22483eb0cfa0d0438987170e221d3c36086e7007a119422d8b0315ea1714027817502f21ffc1f48146809f1714441888701420d0438b86c10e261d3c027404d814201bc05a800f08920164046807f009a119422d816900ae00e404c87130e2e1c442e2874f0d821b9c01e809b0122013e82180e307ea1ffc0a6817302420354027843480df05ac00f803d01a1012e321828a807b02d4000885303e6154c21c401f8dd21c548128aa6802317140468253099a131481287130e9e0fd400885cb0009004634c8085009610d2003c03d0002001c12d865d0caa156c007801f00ea0f9400c848a800f01d41f28233003e00640f7803d001e01f4037816102b2001c8978071002101f603a801f003200ac1e8407b84ee09f4102407583de00f404e406f80320e6200fc1ef05b60462007c233001e007c185817f05e201bc8348a85094a0432037c30b02fe41a4061401f81e6003c03783b7191a2a62007c00f00f604fc03a806f008a007c54c83e520d20ebc6468250801f01ec03a80450bbe07440d7800110461c44373800f02fe41a405d839b10a5003e03a806f043600ac000800f012a3a0c03e88551b11025600785e50089003e03a81af008a177c0e8807b10461c4437381b30e2a1e5c10d802b000204a42b685a90b5a01f43668f570ad6003c0ec8e8480fb01142d685b100f606bc2ef81d110461c4437387170d621b0403a813f00de19e4000807d042e07cc42980bb191a03aa03ec7c5039a07ac018902080f701141d3906902fe16bc19b4075830241a405d80750002214c1f2902d035e060483480b9008a19e456a80c312a604945098489158d01d6079818080df01142ef81d1089201d4037807b003d01be0d7858b00ea01bc834817f008a16bc082407b835e011405d9069030205fc185807c80eb000403a885280df000403d80bb10a6029403780cb05b20ea203dc00100f601142ef81d103e601bc21c82ed0386085437487150fce2a6203ec679067a1c4c3d4879d0e1501d602285df046607440378075012a009c022807d0b6205fa03ec0450bbe08cc0e881af0cf20bb454c833d0e1e1c0c01382ed00a20ae418d80b9080229ac5428fa715a901d600081f105da07cc04a81c3008a06bc33c8a99067a1c44373821280df08a410d823300de07bc1d4810b0226044403e802704ce000400c803700ea02fc10280651cde09b470540758e720bdc18181f914f901be00081f1007a01d400840618256009a028c0b504521a0c1d44045835e0184834817f00a201148bf869100de1d4c543823313e20d7c1a9406f80c245fc15a906902fe06bc4ab86a107d62b5c6028ac0808b0184834918f000201440f8806120d20604015806f017e019c73f805f09da0114781406f800201440f881c3035e0184834817f0cea060403782b5153a04fc7f1406f80c241a41eb405180c241a40bf80a300a204cc0374051868a014405f40a381460afc15a806120d205fc0c081af153a04fc185815d07d61c4456086e7073603da051c06120d2060416080270156071c05680c1014502b6142802681570184160906903de060401580011c1e399c278805e80c32b741628060814700ac0008d3f1c0a017c6da406195ba01840de805d0041020613c820480ef002c259853880c32b7403b806080f7214c05d407783de14942478fa10175018656e8001103d017e05a821b0a1a2d1a02ec1ef009302ec0e18001009202d442981f3035e05fc33a818115320e9c18581fd0529012602f85bd0092017202fc181046606bc4f7807302f501762bf8009096d012603d80ee805702040514021800207c200bc1f5042e029c372400d81ce0462000c1ed03d20004073808a800307b40f4800d0212049c00081630996002c0648089010600aa000c0010076148400680b5044e03a43f04001801a02d411381e1027207b40f480010232006400b85270039005e18f800b05ae005c2cf832708e60f4200bc5430a060eb2006c1ed01ce12cc0f481ed01ce002c1a3834900e608cc00680e1053605b41cb400d83da039c7fe400b82a2009a000c1e9078e0f0407384af0002002c35a8d9a80170f04000805f023a07b41e2800b1e4e360c7928e510856142a005c3c1095e44fc25783c1078a0084073858b0016))) (q (q (ReplayFast.packedGroup 6 0xbe00489ae805b01ec4dd888b00c1006e3ab81ab0491003e007801a804b086c01240238436080a001c0031ccd00860018e2c803f000c71c40198006384a009c0031cc1001e0068013003207a400f800706b62dec01080b50c3212cc11a853d034240248238c9b210d00861ad80270892018c003906908b612cc4dd80d703b60364153917a803f14fc00cc00d016a07c400081dd02ee0064013801f08ca263200fc003001a0e3a00cc00d016a10e408c8259007603a2009c4f70026001c02340138a7e009c00681f107ae000c05a800103ba05dc006898d071d003615f800d002241a424f400d857e004c003835b001a04cc0d0810b016a033405284cb0259004e08b800d804e0034003846108ca00ba006c2bf01820e7c0a781ef03da0f2c00184f1004e003408180b0801b000c10d904900460c9c18f86550c3a0b1c08081ff193600b460b849b17b201946c887bd1c11001621c801a8007009c002800301ce0082001c1c3000a07c40098233001a009c1ad8405003e0004001802505ca0c8c00c402180060082009c1c3000a009c0018f4103860014001801306b602d421c8258803f098413680fc8033000c6e282791d75004e00280348013001c00f4005804e000c0e18005068a03041ff400583da001406084f9004e000c14281c3006e2f6444b826f172a36aa002c02703da006427c8003050a070c0608bd9182e126c13785e500be36aa001c00900060f3401381c30466039c03990e90026013c0188771000900c615f800880270024073800300320d1408c4005879a013c00280fd08f600c413f8067078206b476940098012000c01f80e900a2009a004c003003200fc01982b900060f2c00480b301ee030400c8fa308ea0342001c0030026009c060805185020fc2009c003038607c4000802700260d6c41d805108460d9a028c2811389004e013804f01fa09fc0e1885a8007000c060800306b60e7c00181c303e207941ad80e9002601447d481e680a3000c1ad81c303e2000402880531f46192c22c89ac80a7070c09a81f080a3000c1ad85f68007014c0288345016603dc1cf800280a70464028c035068a02cc07b800300a2009c029800703da015426e80a880ab0a146d84053850a34da028c0070d4500d6013827b0069013e13980808043070c1a8881480170504005804f00a2008415f8561000e007405a839f06de12841e58247064e016c32040518016001c29f404f8016001c02786550cba031c1cf404f8016001c0a0804f016a00040c8825a809f002c026c2330049005e119801a8017005c022801f009a26640a0801d003e11f4000834500161584342837104aa198c5f8404d83de177c0a08999068e458c1ad80e4802f003c00d808f003e05fc0c08315002e01cc542402f939a16dc4dd4025a16a00940d48145057e054c27b874d007a00bc3f2804f009a0d6c4aa404d804a0afc3a6803d0d0a06a40a2815309ee42d401787e5009e2e740f4804d03b6009c2598053019e056c06b874b1b6601441254053822a03d425981db004e0074331865d176a12641d185a702b61edc06b874b1b6601466bf86dd049d013e03b802706b63f34062404d804e2dec0f89131018a0d6c03b402f857e00ba012c4f7057e00940bb802f800e0032012c073003642d40178fa9004a0f62017c153057e0074026802f13362a3c003854b092500be0268051005e264453b8a75009d00be01789cd0b5e26ea017c00703ea013c1c5802f0b8e25ca028c04d0842170c003834d034d01361208b2b14f22a444e7808f01e23bf400386f50716014c4ba402f9f862934840401b816a01cc00d897b216a25e2014c00101f2046c08a401b803641a40148a07004e16dc2b940298bbe013200dc01b00960afc1c5401b80a2006c02284f7140d006e028802900362824227806b1256066c2a5802f148d01467de802513e600942b985af008900a64f380290266249a014c05113d201544f089e70052279424b836313c501564f189e712ee00947de4051a0d2279a026c4f7008900a60148572807b04dc1ad8fa8803719e4339801a80730d6c045402f891a15ca014cf5d0e2e1c34360830d091a0522001c01f0005008e03483450475007e00780b4802302d400789ae801341a41224007804a002400380b4801311842328025016a086c0158001007a00a4057801100120684013832104ae015403383ff098202fc017806500461ec2008c029004a02d401e801f08c2082400880d28053009405a803d003e118401480270072034a01ec00103e211842328025016a042c089803d013e07e201ec025004e118401c80d3004e044405a800110a6029402883a905ba0ffa01cc30f0021002e073800a804b118427b8057007208cc22d803d05fa048c0268a09165609040128b370b8a066c0478efd014e1bc435e874f0296038c58c404d80ae00f409182fd0466009c02c8a0709ce013458b80a701ae1d5202cc2330d0a009c02b803d05fa00ac14785b702d615cc1458093161900f60398a8f007a2a3202bc039009625d402b81651285015e025809704d608cc4958efd0dde1c140fa803912ea1a14015805705460a3c220896e80af012c04b803912ea116c4b68233125609ac77e86f30ae20cbc342802b12e619e42e285d30c120a3c4b7403988b600e423084f70096025c119892b04d6) (ReplayFast.packedGroup 3 0x1140018027055a00f420e40038006001e02680008007000400180071f79000e0008003000a002c0bf864512a5000e0d78005008a18742a5801100ba00ac001801e802300142a5861d000e00ac0248012800f0004002804b000e002683480ef1f91001e00080050016012c4a94005800a45fc8348046800717ac00140058002005c01289ae8003000409980050082003408c803b003500160138001026641a4309832706b60024230820503b6035c4d64001803a0034016801102320b6c006838b1fa6001c06f802703e2001400081350086263401086131fc2021a016c01d005e001c01c8b7b08b60024013835b0059)) (q (ReplayFast.packedGroup 2 0x7d400d8b9d0031002e0bf800b000a00ac2a580108013004c000800500960022009c001000a0d6c02285df001e000c009817f002e06a4421874d004600a42598539083a115c00dc0050b92009a00bc001000a01140018027055a06a43a680290839004e002802b0c3a152c005801180ba007a005c001000a) (ReplayFast.packedGroup 1 0x15800d000e06bc00080091f7a00040048005008a177c00780030016005c0d480150e9a008c014841d08ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25346 : (runProg 6 (evenMask 217) (s25346,get4 s25346 0) p25346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h48 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4254 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1070 u86 86),(R Z5493 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,Z6236,Z2125,Z2125⟩,⟨(R u63 Z3128 63),(R Z7167 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R Z4622 u106 106),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u58 Z1306 58),(R Z5659 u48 48),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨(R u127 Z3292 127),Z7356,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4884 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z5832 u48 48),Z1510,Z1510⟩,⟨(R u113 Z2577 113),Z6654,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3578,(R Z7694 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5329 u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,Z6111,Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R (R Z6845 u68 68) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1150 u24 24),(R Z5531 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u58 Z2148 58),Z6275,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u58 Z3194 58),Z7217,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4698,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5725 u106 106),Z1389,Z1389⟩,⟨(R u102 Z2389 102),Z6514,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3325,Z7440,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5084 u48 48) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5853 u48 48),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6691 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3635,(R Z7756 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5363 u36 36) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,Z6150,Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z7047,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4418 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5565 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2237,Z6316,Z2237,Z2237⟩,⟨(R Z3229 u122 122),Z7242,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4764 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1438 84),(R Z5766 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2505 u104 104),Z6555,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩,⟨⟨Z671,(R Z5131 u106 106),Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z5960 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6748 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5402 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6182,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4510,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1290,(R Z5586 u90 90),Z1290,Z1290⟩,⟨(R u76 Z2286 76),Z6410,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3256 127),Z7285,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z484,(R Z4834 u48 48),Z484,Z484⟩,⟨Z1493,(R Z5786 u36 36),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z6592 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7648,Z3506,Z3506⟩⟩,⟨⟨(R u70 Z712 70),(R Z5172 u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1712,(R Z6006 u68 68),Z1712,Z1712⟩,⟨(R u102 Z2791 102),(R Z6807 u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3735⟩,⟨⟨(R u84 Z950 84),Z5443,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2024 u104 104),Z6211,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 Z3073 58),Z7119,(R u58 Z3073 58),(R u58 Z3073 58)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4270 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1075,(R Z5505 u48 48),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z6250,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),Z7175,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4642,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1341,(R Z5671 u36 36),Z1341,Z1341⟩,⟨Z2355,Z6464,Z2355,Z2355⟩,⟨(R u127 Z3296 127),Z7412,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4888 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1514,(R (R Z5839 u48 48) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2596 49),Z6660,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3594,(R Z7709 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5338 u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,Z6124,Z1812,Z1812⟩,⟨(R u40 Z2865 40),(R Z6876 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4354 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),(R Z5540 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,(R Z6282 u116 116),Z2154,Z2154⟩,⟨Z3201,(R Z7224 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z353,(R Z4710 u48 48),Z353,Z353⟩,⟨Z1394,(R Z5735 u106 106),Z1394,Z1394⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3351,(R Z7450 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z632 15),(R Z5095 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5858 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z6702 u116 116),Z2700,Z2700⟩,⟨Z3642,Z7772,Z3642,Z3642⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5372 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),Z6156,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u58 Z2966 58),Z7051,(R u58 Z2966 58),(R u58 Z2966 58)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4426,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1247,(R (R Z5571 u90 90) u106 106),Z1247,Z1247⟩,⟨Z2242,Z6330,Z2242,Z2242⟩,⟨(R u63 Z3241 63),Z7246,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4806 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R (R Z5771 u36 36) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z6560 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,(R Z7594 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z694,(R Z5141 u106 106),Z694,Z694⟩,⟨(R u88 Z1647 88),(R Z5968 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2766,(R Z6753 u68 68),Z2766,Z2766⟩,Z3697⟩,⟨⟨(R Z886 u20 20),(R Z5410 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1967 102),Z6190,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3037 63),Z7102,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4534,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1294,Z5607,Z1294,Z1294⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨(R u127 Z3260 127),Z7296,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4849 u36 36),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1497,(R Z5818 u106 106),Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z6607,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,Z7658,Z3531,Z3531⟩⟩,⟨⟨(R u70 Z717 70),(R Z5176 u106 106),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1736 u36 36),(R Z6016 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2806,(R Z6823 u68 68),Z2806,Z2806⟩,Z3745⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z5453,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2029,Z6216,Z2029,Z2029⟩,⟨(R u58 Z3087 58),Z7124,(R u58 Z3087 58),(R u58 Z3087 58)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4294 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1094,(R (R Z5511 u36 36) u90 90),Z1094,Z1094⟩,⟨(R u58 Z2139 58),Z6258,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3154 127),Z7189,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4660 u48 48) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R Z5704 u48 48),Z1362,Z1362⟩,⟨(R (R Z2370 u38 38) u48 48),Z6487,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3300 127),Z7426,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4898 u48 48),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1518,(R Z5845 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7721,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5348 u48 48) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6131,Z1817,Z1817⟩,⟨(R u88 Z2900 88),Z7037,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4374 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R (R Z5546 u36 36) u90 90),Z1181,Z1181⟩,⟨Z2210,Z6288,Z2210,Z2210⟩,⟨Z3218,Z7229,Z3218,Z3218⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4718 u48 48),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1407,(R Z5743 u48 48),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6536,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R Z7483 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5105 u36 36) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5868,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6735 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3651,(R Z7815 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R Z5379 u36 36) u86 86),Z811,Z811⟩,⟨(R u102 Z1900 102),Z6162,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u58 Z2978 58),Z7058,(R u58 Z2978 58),(R u58 Z2978 58)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4466,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1260,(R (R Z5577 u48 48) u90 90),Z1260,Z1260⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6338 u116 116),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3248 127),Z7255,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4815 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1473,(R (R Z5775 u36 36) u48 48),Z1473,Z1473⟩,⟨(R u113 Z2527 113),Z6570,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z5150 u36 36) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5988 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2776 u38 38),(R Z6767 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3724⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5415 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6196,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3051 127),Z7108,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4550,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u58 Z1298 58),(R (R Z5634 u48 48) u106 106),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2317,Z6432,Z2317,Z2317⟩,⟨Z3264,Z7332,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),(R Z4860 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1502,(R Z5822 u106 106),Z1502,Z1502⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6615,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3539,Z7678,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z730 15),(R Z5187 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1757 102),(R Z6022 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2815 63),(R Z6827 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5471 u36 36),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2083,(R Z6222 u116 116),Z2083,Z2083⟩,⟨Z3116,Z7133,Z3116,Z3116⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4308 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5522 u36 36) u90 90),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u58 Z2144 58),Z6270,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u127 Z3165 127),Z7198,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4670 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R Z5713 u36 36) u48 48),Z1369,Z1369⟩,⟨(R u102 Z2382 102),Z6500,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3319,Z7432,Z3319,Z3319⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z5076 u86 86),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1530,(R (R Z5849 u48 48) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2636 113),(R Z6678 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,Z7728,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5356 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6139,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7042,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4406 u48 48) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1216 88),(R (R Z5550 u36 36) u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2223,Z6310,Z2223,Z2223⟩,⟨(R Z3225 u122 122),Z7236,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4730,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5752,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2501 u104 104),Z6546,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3420,Z7568,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z658 79),(R Z5117 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5872,Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R Z6742 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R Z7849 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5398 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6172,Z1911,Z1911⟩,⟨(R u58 Z2984 58),Z7071,(R u58 Z2984 58),(R u58 Z2984 58)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4494,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1285 u90 90),(R (R Z5582 u48 48) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2276,Z6402,Z2276,Z2276⟩,⟨(R u127 Z3252 127),Z7270,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4824 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1481,(R Z5782 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6584,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z7640 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u70 Z706 70),(R Z5156 u36 36),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5995 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2781,(R Z6782 u68 68),Z2781,Z2781⟩,Z3729⟩,⟨⟨(R Z940 u20 20),(R (R Z5427 u48 48) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1981 40),Z6202,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4033 u48 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4576 u36 36) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1302,(R Z5649 u48 48),Z1302,Z1302⟩,⟨Z2328,Z6442,Z2328,Z2328⟩,⟨(R u63 Z3269 63),Z7343,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4866 u36 36),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1506,Z5827,Z1506,Z1506⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6620 u116 116),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3553,(R Z7685 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5317 u36 36) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),Z6104,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z6836 u68 68) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨Z1039,(R Z5489 u106 106),Z1039,Z1039⟩,⟨Z2104,Z6226,Z2104,Z2104⟩,⟨(R Z3122 u116 116),Z7158,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4174 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4258 u86 86) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1071 u86 86),Z5497,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,Z6242,Z2128,Z2128⟩,⟨(R u63 Z3137 63),Z7168,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4633 u48 48),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u58 Z1307 58),Z5662,(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨(R u127 Z3293 127),Z7390,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4885 u48 48) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1511,(R Z5833 u48 48),Z1511,Z1511⟩,⟨(R (R Z2593 u116 116) u122 122),Z6655,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3589,Z7695,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,Z6112,Z1799,Z1799⟩,⟨Z2855,(R Z6846 u68 68),Z2855,Z2855⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R (R Z5532 u36 36) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u58 Z2150 58),Z6276,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u58 Z3195 58),Z7218,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z344 79),Z4702,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R Z5728 u48 48),Z1390,Z1390⟩,⟨Z2390,Z6518,Z2390,Z2390⟩,⟨Z3326,(R Z7441 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z5086 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u86 86),Z5855,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6692 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3637,(R Z7763 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5366 u86 86) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,Z6152,Z1886,Z1886⟩,⟨(R u113 Z2956 113),Z7048,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4419 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R (R Z5567 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨(R u63 Z3232 63),Z7243,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4789 u36 36) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1439 76),(R Z5767 u36 36),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2509 49),Z6556,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7584,Z3458,Z3458⟩⟩,⟨⟨Z678,(R Z5134 u48 48),Z678,Z678⟩,⟨(R Z1631 u24 24),(R Z5962 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2750,(R Z6749 u68 68),Z2750,Z2750⟩,Z3692⟩,⟨⟨Z864,(R (R Z5404 u48 48) u86 86),Z864,Z864⟩,⟨(R u102 Z1958 102),Z6184,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3023 63),Z7097,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4514 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1291,(R Z5588 u36 36),Z1291,Z1291⟩,⟨(R u76 Z2287 76),Z6412,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3257 127),(R Z7287 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4836,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1494,(R Z5787 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z6594,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7649 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u70 Z714 70),(R Z5173 u106 106),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6010 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R Z6818 u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3737⟩,⟨⟨(R u84 Z951 84),(R Z5444 u36 36),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2025 u104 104),Z6212,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3080,Z7120,Z3080,Z3080⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4274 u36 36) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1081,Z5507,Z1081,Z1081⟩,⟨(R Z2134 u106 106),Z6252,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),Z7177,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4646,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1343,(R Z5688 u106 106),Z1343,Z1343⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨(R u127 Z3297 127),Z7423,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4890 u48 48),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1515,(R Z5842 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R Z6662 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7718,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5339 u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,Z6126,Z1813,Z1813⟩,⟨(R u40 Z2871 40),(R (R Z6878 u68 68) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4358,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z5541 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u58 Z2155 58),(R Z6284 u116 116),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3212,Z7225,Z3212,Z3212⟩⟩,⟨⟨(R u40 Z360 40),(R Z4711 u48 48),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1395,(R Z5736 u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6528,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z7451,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z5098 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5859 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6703 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,Z7792,Z3644,Z3644⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5374 u36 36) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1896 u38 38),(R Z6158 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u58 Z2968 58),Z7055,(R u58 Z2968 58),(R u58 Z2968 58)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4450,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,(R (R Z5573 u48 48) u90 90),Z1254,Z1254⟩,⟨Z2245,Z6331,Z2245,Z2245⟩,⟨(R u63 Z3242 63),Z7251,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4809 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,(R (R Z5772 u36 36) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2524 49),Z6562,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7627 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z695 u6 6),(R Z5144 u48 48),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u88 Z1649 88),(R Z5970 u68 68),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2768,(R Z6754 u68 68),Z2768,Z2768⟩,Z3701⟩,⟨⟨(R Z887 u20 20),(R (R Z5412 u48 48) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6192,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u127 Z3045 127),(R Z7104 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4538 u48 48),Z194,Z194⟩,⟨(R u58 Z1295 58),(R (R Z5613 u36 36) u48 48),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2300,Z6420,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7305,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4852 u106 106),Z512,Z512⟩,⟨Z1499,(R (R Z5819 u48 48) u106 106),Z1499,Z1499⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6608,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3533,Z7662,Z3533,Z3533⟩⟩,⟨⟨Z720,(R Z5177 u106 106),Z720,Z720⟩,⟨(R Z1737 u38 38),(R (R Z6018 u68 68) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6824 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3746⟩,⟨⟨(R u84 Z998 84),(R Z5457 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z2040 40),Z6218,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3091,(R Z7125 u116 116),Z3091,Z3091⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4298 u48 48) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5514 u90 90) u106 106),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2141,Z6259,Z2141,Z2141⟩,⟨(R u127 Z3162 127),Z7190,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4661 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1363,(R Z5709 u36 36),Z1363,Z1363⟩,⟨(R (R Z2372 u38 38) u48 48),Z6488,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3316,Z7429,Z3316,Z3316⟩⟩,⟨⟨(R u76 Z610 76),(R Z4899 u48 48),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1519,(R Z5846 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7723,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),(R Z5350 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R (R Z2906 u104 104) u116 116),Z7038,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4378 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5547 u36 36) u48 48) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2212,Z6298,Z2212,Z2212⟩,⟨Z3219,Z7233,Z3219,Z3219⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4721,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u84 Z1425 84),(R Z5747 u48 48),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6538,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,Z7484,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5111 u48 48) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5869 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6736 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,Z7833,Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5380 u36 36) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),Z6163,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u58 Z2979 58),Z7062,(R u58 Z2979 58),(R u58 Z2979 58)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4470,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1277,(R Z5579 u90 90),Z1277,Z1277⟩,⟨Z2273,(R Z6339 u116 116),Z2273,Z2273⟩,⟨(R u127 Z3249 127),Z7261,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z459,(R (R Z4816 u36 36) u90 90),Z459,Z459⟩,⟨Z1478,(R Z5777 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z6571,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,Z7635,Z3493,Z3493⟩⟩,⟨⟨Z703,(R (R Z5153 u36 36) u48 48),Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5990 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2777 u38 38),(R Z6768 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3725⟩,⟨⟨Z917,(R Z5416 u86 86),Z917,Z917⟩,⟨Z1977,Z6198,Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z7109,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4560 u36 36),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1299,(R Z5637 u106 106),Z1299,Z1299⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨(R u63 Z3265 63),Z7334,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4861 u36 36) u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1503,Z5823,Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6616,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R Z7679 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z731 15),(R Z5188 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),(R Z6023 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2826 63),(R Z6829 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨Z1023,(R Z5472 u36 36),Z1023,Z1023⟩,⟨Z2084,(R Z6223 u116 116),Z2084,Z2084⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7134 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4310 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R (R Z5525 u90 90) u106 106),Z1129,Z1129⟩,⟨Z2145,Z6271,Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R Z7199 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4672 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,(R Z5714 u36 36),Z1381,Z1381⟩,⟨(R u102 Z2383 102),Z6502,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3320,Z7434,Z3320,Z3320⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z5077 u86 86),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1536,(R Z5850 u106 106),Z1536,Z1536⟩,⟨(R Z2645 u116 116),(R Z6679 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,(R Z7730 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5359 u48 48) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6140,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2932 49),Z7043,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4410 u90 90),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5559 u90 90) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,Z6311,Z2224,Z2224⟩,⟨(R Z3226 u122 122),Z7238,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u1 Z421 1),Z4732,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u84 Z1429 84),(R (R Z5761 u36 36) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2502 u104 104),Z6547,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3425,Z7569,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z659 79),(R Z5120 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z5890,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6744 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z6174,Z1923,Z1923⟩,⟨(R u58 Z2986 58),Z7072,(R u58 Z2986 58),(R u58 Z2986 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4498 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1286 u90 90),(R (R Z5583 u48 48) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u76 Z2277 76),Z6404,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3253 127),Z7278,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4825 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1482,(R (R Z5783 u36 36) u48 48),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6587,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z7641,Z3500,Z3500⟩⟩,⟨⟨(R u70 Z708 70),(R Z5165 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2782 102),(R Z6783 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3730⟩,⟨⟨(R Z941 u20 20),(R Z5429 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2015,Z6203,Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7115 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4034 u48 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4578 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u58 Z1303 58),Z5652,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2342,Z6443,Z2342,Z2342⟩,⟨(R u63 Z3271 63),Z7349,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4867 u36 36),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1507,(R Z5828 u48 48),Z1507,Z1507⟩,⟨(R u49 Z2551 49),Z6622,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,Z7691,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5323 u48 48) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1789 u36 36),Z6106,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6837 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩,⟨⟨Z1046,(R (R Z5490 u48 48) u106 106),Z1046,Z1046⟩,⟨Z2107,Z6227,Z2107,Z2107⟩,⟨(R (R Z3123 u116 116) u122 122),Z7159,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4262 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u86 86),(R Z5503 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z6244,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3138 63),(R Z7170 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z4634 u48 48),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u58 Z1308 58),(R (R Z5668 u36 36) u48 48),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2348,Z6459,Z2348,Z2348⟩,⟨(R u127 Z3294 127),(R Z7395 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4886 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,(R Z5834 u48 48),Z1512,Z1512⟩,⟨Z2594,Z6656,Z2594,Z2594⟩,⟨Z3591,Z7699,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6118,Z1808,Z1808⟩,⟨Z2859,(R (R Z6860 u68 68) u116 116),Z2859,Z2859⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4342 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R (R Z5535 u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u58 Z2152 58),Z6278,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 Z3196 58),Z7222,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z346 79),Z4706,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,(R Z5733 u106 106),Z1392,Z1392⟩,⟨(R u102 Z2394 102),Z6520,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3327,Z7442,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),(R Z5087 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5856,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6695,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3639,Z7764,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5369 u48 48) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z6154,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),Z7049,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4420 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1236,(R (R (R Z5568 u48 48) u90 90) u106 106),Z1236,Z1236⟩,⟨Z2240,Z6327,Z2240,Z2240⟩,⟨(R u63 Z3235 63),Z7244,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4795 u48 48) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5769 u36 36) u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 Z2510 49),(R Z6558 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R Z7585 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z690,Z5137,Z690,Z690⟩,⟨(R u88 Z1643 88),(R Z5964 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2753,(R Z6751 u68 68),Z2753,Z2753⟩,Z3694⟩,⟨⟨Z881,(R Z5406 u86 86),Z881,Z881⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6186,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u63 Z3024 63),Z7098,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3959 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4522,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u58 Z1292 58),(R Z5598 u36 36),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u76 Z2288 76),Z6414,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3258 127),Z7288,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4839 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1495,(R Z5788 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z6595,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3527,Z7650,Z3527,Z3527⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z5174 u48 48) u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6012 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R Z6819 u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3738⟩,⟨⟨(R u84 Z952 84),Z5449,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2027 u104 104),Z6214,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u58 Z3085 58),Z7122,(R u58 Z3085 58),(R u58 Z3085 58)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4276 u36 36) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1083,(R Z5509 u90 90),Z1083,Z1083⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R Z7185 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R Z4654 u106 106),Z300,Z300⟩,⟨Z1356,(R (R Z5689 u48 48) u106 106),Z1356,Z1356⟩,⟨Z2367,Z6476,Z2367,Z2367⟩,⟨(R u127 Z3298 127),Z7424,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4892,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1516,(R (R Z5843 u48 48) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6663 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),(R Z5341 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,Z6128,Z1814,Z1814⟩,⟨(R Z2881 u24 24),(R Z6879 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3814⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨(R u88 Z1161 88),(R (R Z5543 u36 36) u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u58 Z2156 58),Z6286,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3213,Z7227,Z3213,Z3213⟩⟩,⟨⟨(R u40 Z371 40),(R Z4714 u48 48),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1398,(R Z5737 u106 106),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6534,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z7457,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),(R Z5103 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5864 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6704 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,(R Z7794 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R Z6159 u116 116),Z1897,Z1897⟩,⟨(R u58 Z2976 58),Z7056,(R u58 Z2976 58),(R u58 Z2976 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4454 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1257,(R Z5575 u90 90),Z1257,Z1257⟩,⟨(R (R Z2263 u36 36) u48 48),Z6335,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3244 63),Z7253,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4813 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R (R Z5773 u36 36) u106 106),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,Z7628,Z3488,Z3488⟩⟩,⟨⟨(R Z696 u6 6),Z5147,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u88 Z1650 88),(R Z5980 u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2771,(R (R Z6761 u68 68) u116 116),Z2771,Z2771⟩,Z3703⟩,⟨⟨(R Z888 u20 20),(R (R Z5413 u48 48) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6194,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z3049 127),Z7105,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4542,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1296,(R Z5615 u36 36),Z1296,Z1296⟩,⟨Z2303,Z6428,Z2303,Z2303⟩,⟨(R u127 Z3262 127),Z7320,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4855 u48 48),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,(R Z5820 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6610,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z7673,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),(R Z5179 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1750 102),(R (R Z6019 u68 68) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2811 63),(R Z6825 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5466 u36 36) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z6219,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3096,Z7126,Z3096,Z3096⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4300 u48 48) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u24 24),(R Z5520 u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u58 Z2142 58),Z6260,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3163 127),Z7191,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4662 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1364,(R (R Z5710 u36 36) u106 106),Z1364,Z1364⟩,⟨(R (R Z2374 u38 38) u48 48),Z6494,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4900 u48 48),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1520,(R (R Z5847 u48 48) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z6674,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,(R Z7724 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),(R Z5352 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6136,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2912,Z7040,Z2912,Z2912⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4396 u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5548 u36 36) u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2214,Z6304,Z2214,Z2214⟩,⟨Z3223,Z7234,Z3223,Z3223⟩⟩,⟨⟨Z406,Z4722,Z406,Z406⟩,⟨(R u76 Z1426 76),(R Z5748 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6539,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R Z7486 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z656 79),(R Z5113 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5870 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6737 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3663,(R Z7840 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5381 u36 36) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),Z6164,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u58 Z2980 58),Z7066,(R u58 Z2980 58),(R u58 Z2980 58)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4482,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1282 u90 90),(R Z5580 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2274,(R Z6340 u116 116),Z2274,Z2274⟩,⟨(R u127 Z3250 127),(R Z7262 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z477,(R (R Z4819 u90 90) u106 106),Z477,Z477⟩,⟨Z1479,(R (R Z5779 u36 36) u48 48),Z1479,Z1479⟩,⟨(R u113 Z2529 113),Z6572,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z7638,Z3495,Z3495⟩⟩,⟨⟨Z704,(R Z5154 u36 36),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5992 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2778 u38 38),(R Z6777 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3726⟩,⟨⟨Z934,(R Z5417 u86 86),Z934,Z934⟩,⟨(R u40 Z1978 40),Z6199,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3057 127),Z7110,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4562 u36 36) u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1300,(R Z5639 u48 48),Z1300,Z1300⟩,⟨Z2319,(R Z6438 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3266 63),Z7338,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4862 u36 36),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1504,(R Z5824 u48 48),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R Z6618 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z7680,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z732 15),(R Z5189 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R Z6831 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3769⟩,⟨⟨Z1025,(R Z5481 u106 106),Z1025,Z1025⟩,⟨Z2087,(R Z6224 u116 116),Z2087,Z2087⟩,⟨(R (R Z3119 u116 116) u122 122),Z7135,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4314 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R (R Z5528 u48 48) u90 90),Z1141,Z1141⟩,⟨(R u58 Z2146 58),Z6272,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3177,Z7215,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),(R Z4678 u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5715 u36 36),Z1382,Z1382⟩,⟨Z2384,Z6504,Z2384,Z2384⟩,⟨Z3322,Z7436,Z3322,Z3322⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R (R Z5078 u36 36) u86 86),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1542,(R Z5851 u106 106),Z1542,Z1542⟩,⟨Z2652,Z6682,Z2652,Z2652⟩,⟨Z3632,(R Z7745 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z761 15),(R Z5361 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6146,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2952 113),Z7044,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4416 u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5562 u48 48) u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z6314,Z2229,Z2229⟩,⟨Z3227,Z7239,Z3227,Z3227⟩⟩,⟨⟨(R u1 Z423 1),(R Z4758 u36 36),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1430 76),(R Z5763 u36 36),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2503,Z6548,Z2503,Z2503⟩,⟨Z3451,Z7573,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),Z5127,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z5918,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),Z6175,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u58 Z2989 58),(R Z7079 u116 116),(R u58 Z2989 58),(R u58 Z2989 58)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4502,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R Z5584 u90 90),Z1287,Z1287⟩,⟨(R u76 Z2278 76),Z6406,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3254 127),Z7279,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4827,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1490,(R (R Z5784 u36 36) u48 48),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6588,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩,⟨⟨Z710,Z5167,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5998 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2787 102),(R Z6791 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3732⟩,⟨⟨(R u84 Z948 84),(R Z5430 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2016,Z6204,Z2016,Z2016⟩,⟨Z3068,Z7116,Z3068,Z3068⟩,(R Z4035 u48 48)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4584 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u58 Z1304 58),(R Z5653 u36 36),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2343,Z6450,Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R Z7350 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4876 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,Z5830,Z1508,Z1508⟩,⟨(R u113 Z2573 113),Z6623,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3566,Z7692,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5327 u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨(R u127 Z2849 127),(R Z6840 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨Z1048,(R Z5491 u106 106),Z1048,Z1048⟩,⟨Z2108,Z6228,Z2108,Z2108⟩,⟨Z3124,(R Z7160 u116 116),Z3124,Z3124⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4266 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u86 86),(R Z5504 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z6248,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3139 63),Z7173,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z4635 u48 48),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1309,(R Z5670 u36 36),Z1309,Z1309⟩,⟨Z2354,Z6460,Z2354,Z2354⟩,⟨(R u127 Z3295 127),Z7411,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4887 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1513,(R Z5838 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2595 49),Z6659,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3593,Z7701,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5336 u48 48) u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,Z6120,Z1809,Z1809⟩,⟨(R u40 Z2862 40),(R Z6870 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),(R (R Z5538 u48 48) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u58 Z2153 58),Z6280,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3197,Z7223,Z3197,Z3197⟩⟩,⟨⟨Z349,(R Z4709 u48 48),Z349,Z349⟩,⟨Z1393,(R (R Z5734 u48 48) u106 106),Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R Z6522 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3328,Z7449,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z630 15),Z5090,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5857 u48 48),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6696,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3641,(R Z7766 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5371 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),Z6155,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2961 u122 122),(R Z7050 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1241,(R (R Z5570 u90 90) u106 106),Z1241,Z1241⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R Z7245 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4803 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R (R (R Z5770 u36 36) u48 48) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6559 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7586,Z3462,Z3462⟩⟩,⟨⟨(R Z692 u6 6),(R Z5138 u36 36),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u88 Z1646 88),(R Z5966 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2762,(R Z6752 u68 68),Z2762,Z2762⟩,Z3696⟩,⟨⟨Z882,(R (R Z5408 u48 48) u86 86),Z882,Z882⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6188,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u63 Z3025 63),Z7099,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3978⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4526 u106 106),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1293,(R Z5601 u106 106),Z1293,Z1293⟩,⟨(R Z2289 u106 106),Z6416,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3259 127),(R Z7290 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4847,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1496,(R Z5817 u106 106),Z1496,Z1496⟩,⟨Z2541,Z6596,Z2541,Z2541⟩,⟨Z3528,Z7655,Z3528,Z3528⟩⟩,⟨⟨Z716,(R Z5175 u106 106),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6015 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),(R Z6821 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩,⟨⟨Z969,(R Z5450 u48 48),Z969,Z969⟩,⟨(R Z2028 u104 104),Z6215,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 Z3086 58),Z7123,(R u58 Z3086 58),(R u58 Z3086 58)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4286 u86 86) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1085,(R Z5510 u90 90),Z1085,Z1085⟩,⟨Z2138,Z6256,Z2138,Z2138⟩,⟨(R u127 Z3153 127),Z7186,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4658 u48 48) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R Z5703 u48 48),Z1361,Z1361⟩,⟨(R (R Z2369 u38 38) u48 48),Z6480,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3299 127),Z7425,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4896,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1517,(R Z5844 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2610 49),(R Z6664 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,(R Z7720 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5342 u36 36) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R u88 Z2889 88),(R (R Z6881 u68 68) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4366,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,Z6287,Z2191,Z2191⟩,⟨Z3217,Z7228,Z3217,Z3217⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4716 u48 48),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1401,(R Z5739 u48 48),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6535,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,(R Z7465 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R Z5104 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5865 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6731 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7812 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1899 102),(R Z6160 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u58 Z2977 58),Z7057,(R u58 Z2977 58),(R u58 Z2977 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1259,(R Z5576 u90 90),Z1259,Z1259⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6336,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3247 63),(R Z7254 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4814 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R Z5774 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z6564,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,Z7633,Z3489,Z3489⟩⟩,⟨⟨(R Z697 u6 6),(R Z5149 u36 36),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1655,(R Z5986 u68 68),Z1655,Z1655⟩,⟨(R Z2774 u38 38),(R Z6762 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3719⟩,⟨⟨Z889,(R (R Z5414 u48 48) u86 86),Z889,Z889⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6195,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u127 Z3050 127),Z7107,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4546,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u58 Z1297 58),Z5631,(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2304,Z6430,Z2304,Z2304⟩,⟨(R u127 Z3263 127),Z7321,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4857,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1501,(R Z5821 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2545 49),Z6611,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3538,Z7674,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z728 15),(R Z5183 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1751 102),(R (R Z6020 u68 68) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 Z2814 63),(R (R Z6826 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5469 u36 36) u48 48),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z6220,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3107,Z7131,Z3107,Z3107⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4306 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z5521 u90 90),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2143,Z6264,Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z7192,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4668 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5712 u36 36),Z1366,Z1366⟩,⟨(R u102 Z2376 102),Z6499,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3318,(R Z7431 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z5074 u86 86) u90 90),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1529,(R (R Z5848 u48 48) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2635 113),Z6675,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R Z7727 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5353 u36 36) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6138,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7041,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4402 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5549 u36 36) u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2217,Z6306,Z2217,Z2217⟩,⟨(R Z3224 u122 122),(R Z7235 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4726,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R Z5749 u48 48),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6540,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,Z7567,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z657 79),(R Z5114 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5871 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6738 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3665,(R Z7846 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5393 u48 48) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),Z6170,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u58 Z2981 58),Z7070,(R u58 Z2981 58),(R u58 Z2981 58)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4486 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1283 u90 90),(R (R Z5581 u48 48) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u76 Z2275 76),Z6343,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3251 127),(R Z7269 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z478,(R (R Z4822 u48 48) u90 90),Z478,Z478⟩,⟨Z1480,(R Z5781 u36 36),Z1480,Z1480⟩,⟨(R u113 Z2530 113),Z6580,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7639,Z3496,Z3496⟩⟩,⟨⟨(R u70 Z705 70),(R Z5155 u36 36),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5994 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2779 u38 38),(R Z6781 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3727⟩,⟨⟨Z935,(R (R Z5421 u36 36) u90 90),Z935,Z935⟩,⟨(R u40 Z1980 40),Z6200,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z3061 127),Z7112,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4030⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4574 u36 36) u48 48),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u58 Z1301 58),(R Z5648 u48 48),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2326,(R Z6440 u116 116),Z2326,Z2326⟩,⟨(R u63 Z3268 63),Z7341,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4864 u36 36) u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1505,Z5826,Z1505,Z1505⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6619 u116 116),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3543,Z7683,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z734 15),(R Z5315 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),Z6103,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6835 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩,⟨⟨Z1038,(R Z5488 u106 106),Z1038,Z1038⟩,⟨Z2096,Z6225,Z2096,Z2096⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7149 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R Z5530 u90 90),Z1142,Z1142⟩,⟨Z2147,Z6274,Z2147,Z2147⟩,⟨Z3191,Z7216,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z341 79),(R Z4694 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5716 u36 36),Z1388,Z1388⟩,⟨(R u102 Z2388 102),Z6512,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3324,Z7438,Z3324,Z3324⟩⟩,⟨⟨Z618,(R (R Z5081 u86 86) u106 106),Z618,Z618⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5852 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2668 u36 36),Z6683,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,Z7755,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z766 15),(R Z5362 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6148,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2953 113),Z7045,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4417 u90 90),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5564 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2236,Z6315,Z2236,Z2236⟩,⟨(R Z3228 u122 122),Z7240,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4761 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5764 u36 36) u48 48),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2504 u104 104),Z6551,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3452,(R Z7575 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z669,(R Z5128 u36 36),Z669,Z669⟩,⟨Z1629,(R Z5958 u68 68),Z1629,Z1629⟩,⟨(R u113 Z2744 113),(R Z6746 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),Z6176,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u58 Z2990 58),Z7095,(R u58 Z2990 58),(R u58 Z2990 58)⟩,Z3884⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4506,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1289,(R Z5585 u90 90),Z1289,Z1289⟩,⟨Z2285,Z6408,Z2285,Z2285⟩,⟨(R u127 Z3255 127),(R Z7280 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4828 u36 36),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1492,(R (R Z5785 u36 36) u48 48),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R Z6590 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,Z7647,Z3505,Z3505⟩⟩,⟨⟨(R u70 Z711 70),(R Z5168 u48 48),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5999 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,(R Z6806 u68 68),Z2790,Z2790⟩,Z3733⟩,⟨⟨(R u84 Z949 84),Z5442,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2022,Z6210,Z2022,Z2022⟩,⟨Z3071,Z7118,Z3071,Z3071⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4586 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1305,(R Z5656 u106 106),Z1305,Z1305⟩,⟨Z2344,Z6452,Z2344,Z2344⟩,⟨(R u127 Z3291 127),Z7351,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4883 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1509,Z5831,Z1509,Z1509⟩,⟨(R u113 Z2574 113),Z6624,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3575,Z7693,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5328 u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,Z6110,Z1797,Z1797⟩,⟨(R u127 Z2850 127),(R Z6842 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3795⟩,⟨⟨Z1063,(R Z5492 u106 106),Z1063,Z1063⟩,⟨Z2121,Z6234,Z2121,Z2121⟩,⟨(R u63 Z3127 63),Z7163,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25346 ok25346)
