import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s38687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 9002839851673342902292) (lf 57349)) (node (lf 221207) (lf 1008926174237950042) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 9297969753449839362088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 1098959680724262932) (lf 16712016103) (lf 16712016103))) (node (node (lf 92919001325703) (lf 3424633) (lf 111055640952868) (lf 92919001325703)) (node (lf 57727112241161) (lf 963849490866225168) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 8265123224305089069100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 6375997500) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973577) (lf 1134996726496591896) (lf 882803388868755506) (lf 1140973577)) (node (lf 925737) (lf 9297915701458217795608) (lf 925737) (lf 925737)) (node (lf 67626072694859) (lf 8855401024664405458996) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 666607514057605128) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 107214866432046) (lf 8560235113882099269700) (lf 31337759285257)) (node (lf 3825639449) (lf 837755296490569756) (lf 3825639449) (lf 3825639449)) (node (lf 17248821469) (lf 666607518017028104) (lf 17248821469) (lf 17248821469)) (node (lf 17248952545) (lf 7231952416195958210572) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3440975) (lf 909808493958610964) (lf 1204363)) (node (lf 999887088542466190) (lf 6641512492847125954576) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1630345) (lf 9150548923247225389096) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 122609640030244) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812045835) (lf 3441023) (lf 1098989367538040868) (lf 1812045835)) (node (lf 127555698237606) (lf 7896044212248988041232) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 1135006070465789998) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1004423676336767044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 1098979471933276216) (lf 5570207763)) (node (lf 8929061900174174208146) (lf 963853888912736280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029609626) (lf 8265105217603160948794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 8560036922513145774088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416393365) (lf 837768497676632116) (lf 9002956974950468698186) (lf 12416393365)) (node (lf 136901614182553) (lf 8855274910680699322396) (lf 136901614182553) (lf 136901614182553)) (node (lf 1892547) (lf 1098953083654496264) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 7453367388276404027404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 91263491948580) (lf 4630814725)) (node (lf 15100813457) (lf 7895909104260166680592) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 1116987273641312300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980418733) (lf 1004423674323501094) (lf 16980418733) (lf 16980418733))) (node (node (lf 24740957921293) (lf 837759150552727568) (lf 1098969576328626214) (lf 24740957921293)) (node (lf 3020251173) (lf 9150512881256066826256) (lf 3020251173) (lf 3020251173)) (node (lf 6241804309) (lf 1080977167783411758) (lf 6241804309) (lf 6241804309)) (node (lf 16712130775) (lf 945866978798223434) (lf 16712130775) (lf 16712130775))) (node (node (lf 3556974613) (lf 981877088682983464) (lf 8560280143281303289912) (lf 3556974613)) (node (lf 64325255864341) (lf 7896134288639582126104) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057741) (lf 1080987063388209228) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 1098953083654373384) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 963877535123947578) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 8265123215508996046876) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 909804096918732812) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 9003001976861882023948) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 828760191729549348) (lf 11208351879)) (node (lf 10847144907794660253730) (lf 9297915697060171284496) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 51132727140421) (lf 9150422824656682041388) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080995317913796814) (lf 1004423675128807474) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 702640716170477700) (lf 878294296514854936) (lf 891806189405831210) (lf 702640716170477700)) (node (lf 11142328842320922066958) (lf 9298275985030361579536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134423) (lf 8264979113515059462196) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 1099000918718709842) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910023) (lf 927836092177694764) (lf 134148203872316) (lf 1677910023)) (node (lf 134152566751380) (lf 6862945485923151052828) (lf 134152566751380) (lf 134152566751380)) (node (lf 138553499295900) (lf 8855419057754612645974) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105473) (lf 882782497342259212) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 131954482479180) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 810740295393460264) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1004403881905946644) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 9002758786880050085908) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 81369229656084) (lf 548869)) (node (lf 778263) (lf 1135026965952036954) (lf 778263) (lf 778263)) (node (lf 13893165191) (lf 9297996775047603634216) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 122607492284452) (lf 16175145189) (lf 16175145189))) (node (node (lf 92918464454789) (lf 3187075) (lf 127550328635428) (lf 92918464454789)) (node (lf 31338833158153) (lf 1116971880478523408) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192783) (lf 9150593961442522431532) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 120952655151164) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957257) (lf 774708756574732316) (lf 990889780731052082) (lf 5435957257)) (node (lf 1466419) (lf 774702703892070424) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 9298140896832749518900) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114248065300118170422165562) (lf 7748299118475156291592) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10330428896601853558792) (lf 113262784528430) (lf 9003056050843736145988) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 1008892084880785436) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 1004393985495842824) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 7748461250260765179916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3178833) (lf 945837291111841812) (lf 1597587)) (node (lf 6509830173) (lf 8043465042451602014224) (lf 6509830173) (lf 6509830173)) (node (lf 15637979273) (lf 9298140890235679752232) (lf 15637979273) (lf 15637979273)) (node (lf 1925291) (lf 134148203995172) (lf 1925291) (lf 1925291))) (node (node (lf 9597722763) (lf 734170311808974864) (lf 134148203872292) (lf 9597722763)) (node (lf 127555698237576) (lf 9297996761853464100880) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438020456222074355730) (lf 1008908577555300398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028021) (lf 1099000917779185732) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 8117450199120411656248) (lf 12013707411)) (node (lf 64325255864371) (lf 1116976278525034520) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817037) (lf 1008919572671742028) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227422780) (lf 828737103596027912) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6789122479188201341064) (lf 981883685752750132) (lf 1044956066809086032) (lf 6789122479188201341064)) (node (lf 32439015923739) (lf 963856087936237596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 76972189581324) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 9002893890470824935436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 990883183660941348) (lf 10000375941)) (node (lf 352291) (lf 9150287701274697891856) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 7600869300864496861228) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573144236) (lf 1004411579963850794) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 8560172046994641551398) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8855401004873196158992) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852499013) (lf 1080981565829988398) (lf 7852499013) (lf 7852499013)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1080971124227833896) (lf 990899676335603772) (lf 99516339626131)) (node (lf 64324987297813) (lf 8265105198911463276568) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241755165) (lf 1135039055815114828) (lf 6241755165) (lf 6241755165)) (node (lf 14093889000144529899614) (lf 666609713080860684) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 33537051025429) (lf 1008913531397734458) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 9298239962830412316700) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 1004418175020449804) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 882786895388770324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 97861903990820) (lf 13356032135)) (node (lf 15503532199) (lf 774698305845559312) (lf 15503532199) (lf 15503532199)) (node (lf 12249052440094493409292) (lf 981879282807177260) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7584161873) (lf 882806688410271800) (lf 7584161873) (lf 7584161873))) (node (node (lf 774704907479523460) (lf 107212584632344) (lf 1044928579018129450) (lf 774704907479523460)) (node (lf 3154452497) (lf 8043483061248158040088) (lf 3154452497) (lf 3154452497)) (node (lf 1843415) (lf 927840484519936052) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 1099000919389798492) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893331) (lf 981879287706239020) (lf 1098999263142838332) (lf 10268893331)) (node (lf 16577405107) (lf 8855193845887406506012) (lf 16577405107) (lf 16577405107)) (node (lf 778327) (lf 9150593984532266614870) (lf 778327) (lf 778327)) (node (lf 1056893) (lf 990868890009763852) (lf 1056893) (lf 1056893))) (node (node (lf 121506840682637) (lf 981897981551394894) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 1008898681950552104) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1004410478975811604) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 7231925398996240449556) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 7453367392674450538516) (lf 1106053)) (node (lf 1319055) (lf 1135030264486920288) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 1008898681950797864) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 122608700391460) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3391869) (lf 945863679390810148) (lf 11342520453)) (node (lf 7046897705) (lf 7600869285471334072336) (lf 7046897705) (lf 7046897705)) (node (lf 53331750395921) (lf 9298276000423524368428) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 891820484734795844) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 810737553593761820) (lf 9003001997752602951730) (lf 720655664502898824)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 138003542139083) (lf 9150666023434607001652) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 828737101985251336) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 123156241842222) (lf 8117513257211776352326) (lf 10268893333)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 106994141370981130044981282) (lf 1004411577682149384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 882782497342455820) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 8117513229723985657876) (lf 1409359877)) (node (lf 270353) (lf 9297843639466133225488) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 9298275998224501112872) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 756694357259911184) (lf 1099005860212703268) (lf 11476787339)) (node (lf 102815948431499) (lf 1008885487811264528) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361344659) (lf 113254932774958) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863540) (lf 945864779774967878) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013756563) (lf 92369915854888) (lf 909828285167910968) (lf 12013756563)) (node (lf 29140480991253) (lf 8855247886883911794712) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369947) (lf 981902372551442508) (lf 8389369947) (lf 8389369947)) (node (lf 17249050869) (lf 909801896486076424) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107389979) (lf 1116991674574110772) (lf 9003056058540317540434) (lf 6107389979)) (node (lf 137451504287914) (lf 1134992876326453276) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876069) (lf 801717705861644300) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7748542315054057996300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3375457) (lf 882798990016725028) (lf 1105927)) (node (lf 1466531) (lf 6641584550441164013584) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 9150395803058917769260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1044928579018416170) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 1080953530431176720) (lf 8560199068592405823526) (lf 86321394720907)) (node (lf 4094009357) (lf 8855419019271705673744) (lf 4094009357) (lf 4094009357)) (node (lf 1531287651155066948) (lf 1135026961187029038) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 66528440393785) (lf 122609640030288) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99516339626117) (lf 94568939110444) (lf 111056043720764) (lf 99516339626117)) (node (lf 101716973740181) (lf 9298140881439586730008) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709890977949) (lf 9150548944137946316878) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 7453151215494289850380) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 1135014320964337722) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107765) (lf 774711499985092648) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 1044957718492545036) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 945837291111481364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 101159096746020) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 8264916043329066860560) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 1135001672419475500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 1004418177973239864) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 107212584878104) (lf 8117477213021594533930) (lf 5301985295)) (node (lf 7583686673) (lf 6346436649659320827928) (lf 7583686673) (lf 7583686673)) (node (lf 1761433) (lf 1080962874132234292) (lf 1761433) (lf 1761433)) (node (lf 16712114409) (lf 630578717038575624) (lf 16712114409) (lf 16712114409))) (node (node (lf 1237139) (lf 1080958479508570156) (lf 7748542345840383574084) (lf 1237139)) (node (lf 16577355943) (lf 6862963500321660567580) (lf 16577355943) (lf 16577355943)) (node (lf 1827031) (lf 9298276023513268551766) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 7231871351402665394188) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 6862999535715749363752) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 1004413777510744084) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 8560172037099036901396) (lf 1597573)) (node (lf 1826971) (lf 5756068777307456864272) (lf 1826971) (lf 1826971)) (node (lf 1630405) (lf 8265069178910537269288) (lf 1630405) (lf 1630405)) (node (lf 16712016041) (lf 122609103093796) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342651529) (lf 3539325) (lf 108857020432420) (lf 11342651529)) (node (lf 128105521160359) (lf 9150395787665754980368) (lf 128105521160359) (lf 128105521160359)) (node (lf 12396644407632502292496) (lf 981883680853491758) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121131109) (lf 122608700489796) (lf 8121131109) (lf 8121131109))) (node (node (lf 87970662170760) (lf 927848736091652124) (lf 909828284765143096) (lf 87970662170760)) (node (lf 12550824083) (lf 810731499300438040) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1080966172667117626) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 1044909887320260616) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349909) (lf 136350381572142) (lf 990902974870585418) (lf 101715631349909)) (node (lf 16711622825) (lf 9150395794262824747036) (lf 16711622825) (lf 16711622825)) (node (lf 1876163) (lf 1004418174752014344) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 945832893065166860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 9003001981259928535060) (lf 2483134469)) (node (lf 10805813393) (lf 6641530507245635469328) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 927836086473179180) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980467885) (lf 1004411579695415334) (lf 16980467885) (lf 16980467885))) (node (node (lf 13624500363) (lf 89619861717008) (lf 882796790993616934) (lf 13624500363)) (node (lf 1053936882281627786) (lf 7896134284241535614992) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1089990970752647314) (lf 131948912148526) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1044943972181205062) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 878304193193394216) (lf 1044936275599687736) (lf 1220629)) (node (lf 33538930286613) (lf 1008889885857775640) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 1135024762163740748) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 7748515291257270468616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 102265520750650) (lf 14698127515) (lf 14698127515)) (node (lf 4094124085) (lf 8043744272225569259548) (lf 4094124085) (lf 4094124085)) (node (lf 7852564549) (lf 882782499154460684) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 990868890010124300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 945849385739436068) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 7895963147455695224848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 7896044227642150830124) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 1134996725959720976) (lf 801734196187250730) (lf 95117487743109)) (node (lf 3154468903) (lf 9150593946049359642640) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1117024657037197358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 1004423677276291154) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810731505810817156) (lf 837764099630121004) (lf 1098989367538040892) (lf 810731505810817156)) (node (lf 101167217918100) (lf 9150666008041444212760) (lf 101167217918100) (lf 101167217918100)) (node (lf 123160135155868) (lf 9150593980134220103758) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023663) (lf 747674506507878412) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 119859854393420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 8264916056523206393896) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257863) (lf 122605478903828) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 6789149498030877360148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061028098951421956) (lf 3277173) (lf 1044936275599491108) (lf 9740061028098951421956)) (node (lf 2751782921) (lf 810727101253926928) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998051014) (lf 9150512896649229615148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332435) (lf 122608700391484) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 981891931351760920) (lf 9002839868166017318962) (lf 13892706443)) (node (lf 368657) (lf 756688305382555672) (lf 368657) (lf 368657)) (node (lf 2039961) (lf 8265069185507607035956) (lf 2039961) (lf 2039961)) (node (lf 141303956185273) (lf 7231754255613330292744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1761431) (lf 1135014320024813612) (lf 990899676335702084) (lf 1761431)) (node (lf 135252279607446) (lf 8855211860285916020764) (lf 135252279607446) (lf 135252279607446)) (node (lf 12986944728738600452128) (lf 9150666047623862812768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050865) (lf 765688906493804556) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 1008923977362178134) (lf 270363) (lf 270363)) (node (lf 125357547602052) (lf 8043591156435308150824) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860028456) (lf 990873288258060308) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506497) (lf 7453313349478921994260) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 882786895388966932) (lf 90117)) (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 8264979106917989695528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915945) (lf 1099000914557960212) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268778631) (lf 3449251) (lf 5369200676) (lf 10268778631)) (node (lf 3825541157) (lf 981863889644142608) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412365) (lf 9150566939844758159404) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 14965932092) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 1135014318682636312) (lf 9002893911361545863218) (lf 1140957193)) (node (lf 7583637521) (lf 774702701878804504) (lf 7583637521) (lf 7583637521)) (node (lf 104575551798932480008470554) (lf 9150548929844295155764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 6789068426640514777096) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 10939367470) (lf 9002956971651933814852) (lf 84626873552489231146975240)) (node (lf 8120639541) (lf 85767007617052) (lf 8120639541) (lf 8120639541)) (node (lf 15101304993) (lf 1004384089891045384) (lf 15101304993) (lf 15101304993)) (node (lf 1157563659344281824) (lf 7305739392490930634764) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1335435) (lf 3457359) (lf 7748542319452104507412) (lf 1335435)) (node (lf 2214830105) (lf 6862873421732043227152) (lf 2214830105) (lf 2214830105)) (node (lf 15637995657) (lf 9298122875837170237480) (lf 15637995657) (lf 15637995657)) (node (lf 1958123) (lf 120952655151140) (lf 1958123) (lf 1958123))) (node (node (lf 2885787659) (lf 3506559) (lf 115454224498724) (lf 2885787659)) (node (lf 127554691580040) (lf 8264979093723850162192) (lf 127554691580040) (lf 127554691580040)) (node (lf 6107619411) (lf 102259682132014) (lf 6107619411) (lf 6107619411)) (node (lf 136905641320629) (lf 1044942872669577284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 7453367412465659838520) (lf 5570453523)) (node (lf 1482805) (lf 981868287690653720) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 9002758780282980319240) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805780617) (lf 98966985867316) (lf 9003002010946742485066) (lf 10805780617)) (node (lf 1116994424494424216) (lf 9150422815860589019164) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1892515) (lf 1099000913752653832) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 882782498147827724) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 882796790993436708) (lf 9463472261)) (node (lf 1008894837687255184) (lf 8043483056850111528976) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291233316286277107722) (lf 1135001672419229740) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573144292) (lf 1098969576328912934) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 42333143965709) (lf 89619861962768) (lf 7453367402570055188518) (lf 42333143965709)) (node (lf 4094009387) (lf 9298086833846011674640) (lf 4094009387) (lf 4094009387)) (node (lf 7852417093) (lf 1117005965339246638) (lf 7852417093) (lf 7852417093)) (node (lf 2040055) (lf 1004418179181199434) (lf 2040055) (lf 2040055))) (node (node (lf 3557007381) (lf 981891932425502760) (lf 9003002001051137835064) (lf 3557007381)) (node (lf 33538661720085) (lf 8265069170114444247064) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555702301) (lf 1117015860944044108) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007711) (lf 8117513223126915891208) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 981886984287633466) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 9298140883638609985564) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 1004413776973873164) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 801722100888141844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 97860561813540) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 774698303832293392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 9297996777246626889772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1098976173398679602) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 774708756306296856) (lf 909820588183748650) (lf 774698310208405636)) (node (lf 385069) (lf 6346382606463792283672) (lf 385069) (lf 385069)) (node (lf 16577650887) (lf 8855274923874838855732) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 1044956066809110620) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 927848737165393964) (lf 990907372917112892) (lf 5838675991)) (node (lf 134152768102548) (lf 756690504405811228) (lf 134152768102548) (lf 134152768102548)) (node (lf 1826911) (lf 9150566962934502342742) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 891789696731217932) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 136352529055820) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 837761893560336424) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 81370236289044) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 765693304540315668) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 945837291111677972) (lf 90119)) (node (lf 10551960966120767406094) (lf 1080987066810892384) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 15503909063) (lf 927833887450169384) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 122607894986788) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731907717) (lf 3219847) (lf 134148203708452) (lf 9731907717)) (node (lf 57728185999397) (lf 1134986279256440848) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412305) (lf 9298167914032467279916) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 122610311200828) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 878296495806578716) (lf 1044932977064804402) (lf 82209907356971112272592904)) (node (lf 11289920812058490978322) (lf 7600833261072361553944) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 121510733439179) (lf 8855446060660679245876) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 9002677715489687502856) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 117660831105070) (lf 909835981749305414) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 1080949679992455196) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 1004403881100640264) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 8117396131735627300876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 990873288056635412) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 8264825971336519286800) (lf 2214797329) (lf 2214797329)) (node (lf 1908873) (lf 8855446054063609479208) (lf 1908873) (lf 1908873)) (node (lf 16040943819) (lf 134155384815652) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 878285499884830736) (lf 990907372917112868) (lf 10403029131)) (node (lf 1400875) (lf 927820693310636048) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1080966172666970158) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 909835982755938374) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 33538661834789) (lf 1134990677302951960) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 1080977167783411788) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025498824769596) (lf 8560117987306438590472) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1269787) (lf 981891933230809140) (lf 1098999263142838352) (lf 1269787)) (node (lf 11585104750433446281242) (lf 981870486714155036) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990851) (lf 122604942032908) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 891789697402585100) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 1044926379994693668) (lf 13221601413)) (node (lf 417827) (lf 9297861653864642740240) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 8043591158634331406380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554170441900) (lf 909820589593149482) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 81000834017453136398098442) (lf 981891930814890000) (lf 9002893904764476096550) (lf 81000834017453136398098442)) (node (lf 33538124898317) (lf 9150548910053085855760) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241689621) (lf 1135024762163740718) (lf 6241689621) (lf 6241689621)) (node (lf 2023655) (lf 1044957722653294666) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657349) (lf 1116999921246863400) (lf 1098986069003108412) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 9150548914451132366872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369885) (lf 1135043453861691468) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 6789068428839538032652) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 774711497971826728) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 891794094777729044) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 990889780730806308) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 7600833256674315042832) (lf 15503515783) (lf 15503515783)) (node (lf 44535523139655) (lf 1008900880974053420) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 1004410481391730744) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1171471) (lf 810737553325326360) (lf 1098971775351881770) (lf 1171471)) (node (lf 7583686697) (lf 8264843990133075312664) (lf 7583686697) (lf 7583686697)) (node (lf 16711950551) (lf 963869282075770932) (lf 16711950551) (lf 16711950551)) (node (lf 141303956283625) (lf 1099005860212703327) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 981891932693938220) (lf 891820483728162884) (lf 10268893319)) (node (lf 12416508055) (lf 9297915703657241051164) (lf 12416508055) (lf 12416508055)) (node (lf 778319) (lf 9298167937122211463254) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 1044912086343516172) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 1008919577168183374) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 1080956277062221864) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 891794096455729172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 7305712375291212873748) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 882786896194338836) (lf 1138821)) (node (lf 1826977) (lf 1117024662070427760) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 1080956277062467624) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081641) (lf 108858027065380) (lf 16712081641) (lf 16712081641))) (node (node (lf 92919001391241) (lf 3416479) (lf 990899676335603748) (lf 92919001391241)) (node (lf 7046766601) (lf 8043591143241168617488) (lf 7046766601) (lf 7046766601)) (node (lf 62127843418129) (lf 837768490630152238) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131123) (lf 1004411581708681284) (lf 8121131123) (lf 8121131123))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 9003056040948131495986) (lf 720655664502898824)) (node (lf 16308936883) (lf 8855211858086892765208) (lf 16308936883) (lf 16308936883)) (node (lf 121510733373595) (lf 9298276004821570879540) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 74770817515528) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893321) (lf 123158389325870) (lf 9002956972751445442630) (lf 10268893321)) (node (lf 12416622745) (lf 810733699934355484) (lf 12416622745) (lf 12416622745)) (node (lf 1892581) (lf 909801897895477256) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 891789696731414540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 8560235087493820203028) (lf 2483101701)) (node (lf 6509830161) (lf 6198808649475800924176) (lf 6509830161) (lf 6509830161)) (node (lf 58829174317131) (lf 810742494416715820) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 122606687060006) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 878294295977984016) (lf 765703200144965670) (lf 13624270987)) (node (lf 129205167038635) (lf 1080943082922934288) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970954113218) (lf 117653516156974) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 1004418178912763974) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161240211) (lf 107213658374184) (lf 9002920936257845018680) (lf 14161240211)) (node (lf 64324987412517) (lf 9150395792063801491480) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869853) (lf 1008923970718318668) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 74772159889416) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 1116999922052169780) (lf 9003056064037875679324) (lf 10537361555)) (node (lf 137451504287898) (lf 7896134290838605381660) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852597349) (lf 1004403881369075724) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8117477196528920117260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 891806189405683748) (lf 2617319431)) (node (lf 29140078370853) (lf 6862945479326081286160) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 9297969755648862617644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1098971775352168490) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743115) (lf 1080971122617221136) (lf 990883183661285414) (lf 95117487743115)) (node (lf 33538124849165) (lf 9150566924451595370512) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531287651155066900) (lf 1080987063388209198) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 66528306077753) (lf 122610311200848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6641530511650192507012) (lf 107213926809644) (lf 945866977925742652) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 8855446045267516456984) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103053766813) (lf 9298122896727891165262) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 666609716033650700) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 113262784528460) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 7600833269868454576168) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 1098955282677751820) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 990873288056274964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 882806686598234148) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 8855211853688846254096) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 8043708252224643252268) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 1004423675531460664) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 927848735823216664) (lf 990885382684540970) (lf 9731956875)) (node (lf 368681) (lf 756688303369289752) (lf 368681) (lf 368681)) (node (lf 2040033) (lf 1116991671688069172) (lf 2040033) (lf 2040033)) (node (lf 136905641238713) (lf 6567671468958578475016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 1116987276527599660) (lf 8117477227315245695044) (lf 14429642899)) (node (lf 101167016493206) (lf 774704902915325980) (lf 101167016493206) (lf 101167016493206)) (node (lf 1827023) (lf 8855446081551400173658) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 747674509326467084) (lf 1056881) (lf 1056881))) (node (node (lf 990879889489084556) (lf 1135020368882270286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 810740297004122152) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 122605479264276) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 828743699323617300) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 9002893894868871446548) (lf 1138823)) (node (lf 1237135) (lf 6198790635077291409424) (lf 1237135) (lf 1237135)) (node (lf 15637995717) (lf 8855364989270316662824) (lf 15637995717) (lf 15637995717)) (node (lf 9150666052579048063144) (lf 6375997476) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 1098987168514752548) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 9297969740255699828752) (lf 128104447402121) (lf 128104447402121)) (node (lf 12396716465226540220432) (lf 1008905279020367918) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121131061) (lf 945863680263340100) (lf 8121131061) (lf 8121131061))) (node (node (lf 87970662154376) (lf 963877533110681628) (lf 101160438956088) (lf 87970662154376)) (node (lf 16308986035) (lf 837753097467314200) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 1135009369000869946) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 1098953083654012936) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 136352529055790) (lf 1044946171204337738) (lf 10805780629)) (node (lf 16711622809) (lf 9297969746852769595420) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 990866691188293640) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 990868890009960460) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 9003056024455457079316) (lf 4630618117)) (node (lf 15100813469) (lf 6862891436130552741904) (lf 15100813469) (lf 15100813469)) (node (lf 58829174300683) (lf 963864884029014060) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980517093) (lf 1004413778718703654) (lf 16980517093) (lf 16980517093))) (node (node (lf 7453250302387237781643) (lf 107212047761424) (lf 909818389160493094) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 8043708236831480463376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 136347495530542) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1098987168514957382) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 107213658619944) (lf 1098979471933440056) (lf 3556941843)) (node (lf 64325524332597) (lf 1080947480969445400) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321741) (lf 1008926169741606988) (lf 6510321741) (lf 6510321741)) (node (lf 1056891) (lf 8117450172732132589576) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 107214866579514) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 8265105201110486532124) (lf 4094124077) (lf 4094124077)) (node (lf 7852564517) (lf 1004410478438940684) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 1044912086343876620) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 990885382684229668) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 8264898028930557345808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688581) (lf 8043618180232095678508) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293082253) (lf 1135014318145765392) (lf 828755793951522858) (lf 95118293082253)) (node (lf 3154468879) (lf 9298167898639304491024) (lf 3154468879) (lf 3154468879)) (node (lf 12618104422856248573974) (lf 1135039055815114798) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 1044950569250971730) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 810733704834072708) (lf 878304193461829676) (lf 115454224498748) (lf 810733704834072708)) (node (lf 134152768102578) (lf 6346436651858344083484) (lf 134152768102578) (lf 134152768102578)) (node (lf 1135030266232520860) (lf 9298167932724164952142) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 765688905285795852) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 123156241842252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 8855211866882985787432) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1004393986301149204) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 747678906030800916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 1098979471933243428) (lf 84122371432583)) (node (lf 7046766631) (lf 837748699420803088) (lf 7046766631) (lf 7046766631)) (node (lf 999912930287337614) (lf 9298086849239174463532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 122608834625596) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 1008913529116033048) (lf 97861904072754) (lf 13892706439)) (node (lf 925741) (lf 8264898033328603856920) (lf 925741) (lf 925741)) (node (lf 136354475983000) (lf 8855364995867386429492) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018041) (lf 7748263089678137262088) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 98966985670702) (lf 1044942872669454404) (lf 1253401)) (node (lf 135251876954262) (lf 9150359765465805717532) (lf 135251876954262) (lf 135251876954262)) (node (lf 12987084341976450695200) (lf 9298240000213807661152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 765688907835981836) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 1080981571400237142) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 8264952085320225423400) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1004423673115541524) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 828743700665794580) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 891794094777925652) (lf 155653)) (node (lf 778267) (lf 1080983770423492698) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 8855274917277769089064) (lf 14430101703) (lf 14430101703)) (node (lf 15638257833) (lf 122606686879780) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342520455) (lf 3506553) (lf 115454224334884) (lf 11342520455)) (node (lf 2751766537) (lf 1008885487811018768) (lf 2751766537) (lf 2751766537)) (node (lf 62127843434573) (lf 9298140892434703007788) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880275) (lf 115455096930364) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 756694358065217564) (lf 9002902918560800620594) (lf 44531361882121)) (node (lf 925713) (lf 6641602569237720039448) (lf 925713) (lf 925713)) (node (lf 104576584825608357357961242) (lf 8265123228703135580212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 666607515668217864) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 13086851118) (lf 8560280149878373056580) (lf 10330320810210796666888)) (node (lf 31339638497305) (lf 927827290380156956) (lf 31339638497305) (lf 31339638497305)) (node (lf 1153045214564941984) (lf 74773166325768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 7453313345080875483148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3490127) (lf 8117477200926966628372) (lf 1597579)) (node (lf 2214830097) (lf 684626313297985552) (lf 2214830097) (lf 2214830097)) (node (lf 1908933) (lf 8265123222106065813544) (lf 1908933) (lf 1908933)) (node (lf 2056427) (lf 122610311200804) (lf 2056427) (lf 2056427))) (node (node (lf 5033271307) (lf 13086851107) (lf 120952453726244) (lf 5033271307)) (node (lf 1044936279962468488) (lf 8855274904083629555728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7718232147) (lf 927843783054671918) (lf 7718232147) (lf 7718232147)) (node (lf 139104664576181) (lf 1044957722250641476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 1116982328255512604) (lf 882806687403638840) (lf 10134659219)) (node (lf 33538930286643) (lf 1008889885857529880) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810525) (lf 963883575726948428) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619388) (lf 765686707470549000) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12416458905) (lf 107214463926324) (lf 990907372917112912) (lf 12416458905)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 666609717040283660) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 7748515293456293724172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 909818389160312868) (lf 10000343173)) (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 6862999537914772619308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063198040236) (lf 1099000915765919782) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 42334217805837) (lf 107212048007184) (lf 882796791798988838) (lf 42334217805837)) (node (lf 3020251149) (lf 8043744265628499492880) (lf 3020251149) (lf 3020251149)) (node (lf 5570600981) (lf 1135020364117164078) (lf 5570600981) (lf 5570600981)) (node (lf 16577880279) (lf 990902975072010314) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 1008898686447255592) (lf 909834881834975292) (lf 86321931657363)) (node (lf 64325524299813) (lf 8855364980474223640600) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 1135030259721961548) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 9002956938666584981512) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 981891933633462330) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 8855446047466539712540) (lf 68723570860085) (lf 68723570860085)) (node (lf 2007269) (lf 122604942393356) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 828743699055018004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 882803388063301668) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 6641602564839673528336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 927836086473424940) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211049) (lf 1099000916571226162) (lf 7584211049) (lf 7584211049))) (node (node (lf 774704907479523466) (lf 878296495538143256) (lf 93463857561642) (lf 774704907479523466)) (node (lf 3154485265) (lf 702645107840745496) (lf 3154485265) (lf 3154485265)) (node (lf 14430036119) (lf 9150422829054728552500) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 1044957723861254236) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659603) (lf 963864889196724268) (lf 1098993765584617532) (lf 5838659603)) (node (lf 12416606375) (lf 8043537106642709839900) (lf 12416606375) (lf 12416606375)) (node (lf 794719) (lf 9298140915524447191126) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 909804095509135372) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 92364077383720) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 122605479100436) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 7453250299084138692628) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 990873288056471572) (lf 155655)) (node (lf 1319067) (lf 1080987068958376032) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 963862685006004264) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 14965768228) (lf 16712016101) (lf 16712016101))) (node (node (lf 92919001325701) (lf 3244411) (lf 909834881834975268) (lf 92919001325701)) (node (lf 57727112224777) (lf 6862999522521609830416) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 9150666019036560490540) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 134148203995196) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 89620667023388) (lf 1098976173398556722) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 7895981166252251250712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 9150593965840568942644) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 747672307484622856) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345582600) (lf 119857706909742) (lf 990900775847329862) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 1116978477548290076) (lf 8120639513) (lf 8120639513)) (node (lf 843843) (lf 882780300131205128) (lf 843843) (lf 843843)) (node (lf 3227907) (lf 8560117989505461846028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1044916484390387732) (lf 1089541)) (node (lf 270361) (lf 8855121781696298680336) (lf 270361) (lf 270361)) (node (lf 127556637982856) (lf 9150593959243499175976) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 1004396186532397094) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 734172510832263184) (lf 1098993765584617508) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 963849490866470928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 1116994970222805038) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 1004413780866187334) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 774711505823563816) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 33538661834773) (lf 810731500911099928) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 1117005965339246668) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 882780298319200264) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959660571) (lf 1008913530995081268) (lf 1099005860212703312) (lf 3959660571)) (node (lf 11585104750433446215706) (lf 1008892084881031196) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1990819) (lf 1004393985764278284) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 9002902897670079692812) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 828755793682972708) (lf 13221666949)) (node (lf 1368227) (lf 6346436645261274316816) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 8264952087519248678956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573095084) (lf 945849386612178986) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 81000834017453136196747268) (lf 1008895936393117712) (lf 891803991053746214) (lf 81000834017453136196747268)) (node (lf 4094009381) (lf 9298122862643030704144) (lf 4094009381) (lf 4094009381)) (node (lf 7852498965) (lf 1008926169741606958) (lf 7852498965) (lf 7852498965)) (node (lf 2023639) (lf 1098989367538212938) (lf 2023639) (lf 2023639))) (node (node (lf 99516339658901) (lf 1134999476013858856) (lf 108857020432444) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 9298122867041077215256) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718491165) (lf 8043744299713359953998) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 666609714691473420) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1080971125435793466) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 6641602578033813061672) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 1004423672578670604) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 909808493555646484) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1044932977064558628) (lf 1122313)) (node (lf 1035920284480454790) (lf 7895981161854204739600) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028197556295) (lf 1080958476085723180) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 878304192119652376) (lf 882798990822244394) (lf 3154255887)) (node (lf 385041) (lf 8855139800492854706200) (lf 385041) (lf 385041)) (node (lf 15101255833) (lf 981883680853688372) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 1099005867393450088) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253527) (lf 1008900885470511148) (lf 9002902928456405270596) (lf 1253527)) (node (lf 16577405095) (lf 774704900902060060) (lf 16577405095) (lf 16577405095)) (node (lf 1843423) (lf 9150666042126304673878) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 1098955282677268492) (lf 8658034785) (lf 8658034785))) (node (node (lf 720662262378037388) (lf 1008919579315667022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 1116985074618056744) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 1004411578487455764) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 801722102901522452) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7748515297854340235284) (lf 1204357)) (node (lf 1269911) (lf 1135039060579942512) (lf 1269911) (lf 1269911)) (node (lf 127007486173319) (lf 1116985074618302504) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803241) (lf 122608834625572) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268844169) (lf 3441021) (lf 1044942872669356068) (lf 10268844169)) (node (lf 57728185999369) (lf 8264952072126085890064) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 98961147199534) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 909834883244310596) (lf 8389599349) (lf 8389599349))) (node (node (lf 79724123619464) (lf 878304192388087836) (lf 882806686598266936) (lf 79724123619464)) (node (lf 102816485367955) (lf 9150359763266782461976) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139035) (lf 963872580610654266) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 882780298319003656) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393367) (lf 131952334995502) (lf 9003002008747719229510) (lf 12416393367)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 1004413776705437704) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 909804095509331980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 9002956945263654748180) (lf 4630585349)) (node (lf 794657) (lf 6346382602065745772560) (lf 794657) (lf 794657)) (node (lf 58829979623499) (lf 837764092583591980) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517099) (lf 882796792805621798) (lf 16980517099) (lf 16980517099))) (node (node (lf 11476885643) (lf 774708755769425936) (lf 801731997163995174) (lf 11476885643)) (node (lf 837764100167843978) (lf 1116971880478769168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981902380672499858) (lf 119852807847982) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 990900776048754758) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161436819) (lf 878300894658461736) (lf 945857082321141816) (lf 14161436819)) (node (lf 64324987412501) (lf 927825091357147160) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605901) (lf 1080981565829988428) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050845) (lf 990866690986704904) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361547) (lf 1135006073083625524) (lf 10537361547) (lf 10537361547)) (node (lf 137451504222362) (lf 8265069172313467502620) (lf 137451504222362) (lf 137451504222362)) (node (lf 7047258181) (lf 76972189777932) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 9002920912068589207564) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 909820588183601188) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 756683907336044560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 837764093791649836) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 1004403883919212594) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049483) (lf 1116982327450206224) (lf 1044926379995037734) (lf 95118293049483)) (node (lf 11611234445) (lf 9298140877041540218896) (lf 11611234445) (lf 11611234445)) (node (lf 1761367) (lf 1117015860944044078) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 134155384815696) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 702645114753925252) (lf 810742501865848876) (lf 990902974870536252) (lf 702645114753925252)) (node (lf 134702322573461) (lf 9150593950447406153752) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218653) (lf 8265123242996786741326) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 8117234002149041668108) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 117658683621452) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 7895981175048344272936) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 1099000914021089292) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1044916484390027284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 101160438923300) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 9150359758868735950864) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 8265069181109560524844) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 1099000916973879352) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 963859940656201752) (lf 828760191998033970) (lf 9731956871)) (node (lf 3020234769) (lf 6641584554839210524696) (lf 3020234769) (lf 3020234769)) (node (lf 1843353) (lf 1135006070465986612) (lf 1843353) (lf 1843353)) (node (lf 16712114361) (lf 6789032397843495747592) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 9002920942854914785348) (lf 1237127)) (node (lf 135252279705766) (lf 7895981168451274506268) (lf 135252279705766) (lf 135252279705766)) (node (lf 1843297) (lf 9150593986731289870426) (lf 1843297) (lf 1843297)) (node (lf 1056865) (lf 8560036924712169029644) (lf 1056865) (lf 1056865))) (node (node (lf 990878240020267148) (lf 981902379597906006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778626117) (lf 7600869298665473605672) (lf 6778626117) (lf 6778626117)) (node (lf 13282196222757368004648) (lf 945837291984273428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408193) (lf 7231952420594004721684) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 7748524305053594992660) (lf 1204359)) (node (lf 1826967) (lf 6346364587667236257808) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 9150512894450206359592) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 14965932068) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3383707) (lf 111056043720740) (lf 1138699)) (node (lf 128105521160329) (lf 837748700628860944) (lf 128105521160329) (lf 128105521160329)) (node (lf 12396716473473078771728) (lf 1080962874132037678) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389566517) (lf 1004418178778546244) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 981891931620196380) (lf 990893079265771576) (lf 1204243)) (node (lf 16308920467) (lf 83567984361496) (lf 16308920467) (lf 16308920467)) (node (lf 8191345281055680184474) (lf 8265069188806141919290) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 747672308961034248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094446217) (lf 138549404860462) (lf 1098989367538090058) (lf 101715094446217)) (node (lf 101716973658265) (lf 837755297698627612) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925351) (lf 1004423672310235144) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 1044912086343712780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 765703198936973348) (lf 2483200005)) (node (lf 10805780625) (lf 702640711807500304) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385855918146) (lf 1008900880973807660) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175112365) (lf 1004418176765280294) (lf 16175112365) (lf 16175112365))) (node (node (lf 1155085) (lf 810737552788455440) (lf 91264834306086) (lf 1155085)) (node (lf 1053944578863022218) (lf 8265069165716397735952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241804357) (lf 138546787221550) (lf 6241804357) (lf 6241804357)) (node (lf 16712130803) (lf 1099000917913403462) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 927848736896958504) (lf 8117513249515194957880) (lf 29139004497941)) (node (lf 31339638464533) (lf 1116976278525280280) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 1080983764853276748) (lf 8389402717) (lf 8389402717)) (node (lf 1056887) (lf 9002893888271801679880) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 4094124061) (lf 8855401011470265925660) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 891789698409218060) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 1098955282677628940) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 1044928579017981988) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 8855193839290336739344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 8264979109117012951084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 1004411580500721714) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 734172511369134104) (lf 828755795293700138) (lf 95118293049477)) (node (lf 7449468971) (lf 9150666003643397701648) (lf 7449468971) (lf 7449468971)) (node (lf 14430134471) (lf 1135043453861691438) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 1044957723190165586) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 810733705035423876) (lf 94568939356204) (lf 120952453726268) (lf 810733705035423876)) (node (lf 1098979476296319124) (lf 756690502392545308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135030266232520860) (lf 9150666037728258162766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 828739301008506892) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 123158389325900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499769) (lf 9150359772062875484200) (lf 499769) (lf 499769)) (node (lf 16040911047) (lf 1004396185324437524) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 7231871355800711905300) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 107756703416356) (lf 92918464454791)) (node (lf 31338833174537) (lf 79169937850384) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 8265105209906579554348) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 111057050353724) (lf 16577896691) (lf 16577896691))) (node (node (lf 927820697673220230) (lf 1080971123154092056) (lf 990889780730888242) (lf 927820697673220230)) (node (lf 7583670289) (lf 8855193843688383250456) (lf 7583670289) (lf 7583670289)) (node (lf 1794139) (lf 9150512901047276126260) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 8117197971152999383048) (lf 16712016057) (lf 16712016057))) (node (node (lf 13745439023113) (lf 107214463729710) (lf 1098986069003206724) (lf 13745439023113)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 630578720997998600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 8117333081340843999244) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1117010368419266646) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 8855247895680004816936) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 1044916484390510612) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 7748461254658811691028) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 909808493555843092) (lf 286725)) (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 9150422822457658785832) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 122606955348004) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 84122371432581) (lf 3539321) (lf 120952453562404) (lf 84122371432581)) (node (lf 7046766629) (lf 1080943082922688528) (lf 7046766629) (lf 7046766629)) (node (lf 44535523155985) (lf 8855446056262632734764) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 122609640030268) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957261) (lf 878294296783290396) (lf 8117477217419641045042) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 6862963498122637312024) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 104576584825608357357895706) (lf 8855419039062914973748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 7231790284410349322248) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 113260637044782) (lf 9003002007648207601732) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 981870486713909276) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 122604673597448) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 828739302619283468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3539279) (lf 9002920916466635718676) (lf 1335443)) (node (lf 270365) (lf 7600743184681767469072) (lf 270365) (lf 270365)) (node (lf 1613961) (lf 9150566937645734903848) (lf 1613961) (lf 1613961)) (node (lf 1925323) (lf 127550328922148) (lf 1925323) (lf 1925323))) (node (node (lf 5033517067) (lf 119859854393379) (lf 127550328799268) (lf 5033517067)) (node (lf 1044936279962468488) (lf 9150422809263519252496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63228026216531) (lf 963872580610506798) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 1098986069003329604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 1116999920441557020) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 31339638579237) (lf 1080947480969199640) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321755) (lf 981897974504865868) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 828737102253850632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393353) (lf 927848737702264884) (lf 1098993765584617552) (lf 12416393353)) (node (lf 33539064487979) (lf 927827290380402716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 1004384090159480844) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 8117450174931155845132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 91264834125860) (lf 13221568645)) (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 810742496027377708) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957100675244) (lf 882798991828877354) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 80999653353768227677749252) (lf 927848735286345744) (lf 7748515307749944885286) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 8265105194513416765456) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852417045) (lf 1008923970718318638) (lf 7852417045) (lf 7852417045)) (node (lf 2023667) (lf 1004423676739420234) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190675) (lf 1008913530189774888) (lf 107757508788284) (lf 99516071190675)) (node (lf 64325524299797) (lf 8043744270026546003992) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369933) (lf 1117024657037197388) (lf 8389369933) (lf 8389369933)) (node (lf 974943) (lf 9003001974662858768392) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 1008908582051905594) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 9298167905236374257692) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876165) (lf 945832893937762316) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 81367887282196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 891810587452260388) (lf 13355901063)) (node (lf 11342766215) (lf 6862963493724590800912) (lf 11342766215) (lf 11342766215)) (node (lf 51132458639373) (lf 963864884029259820) (lf 51132458639373) (lf 51132458639373)) (node (lf 8657969257) (lf 122607895019576) (lf 8657969257) (lf 8657969257))) (node (node (lf 774704907278172292) (lf 89620398587928) (lf 990885382684377130) (lf 774704907278172292)) (node (lf 385065) (lf 702645109854011416) (lf 385065) (lf 385065)) (node (lf 9076798001593970114710) (lf 9297996781644673400884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 1098999263142862940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838659591) (lf 963877534184423468) (lf 1044956066809086012) (lf 5838659591)) (node (lf 12416606359) (lf 8264898035527627112476) (lf 12416606359) (lf 12416606359)) (node (lf 778331) (lf 8855446079352376918102) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 76971182948364) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 927833887449923624) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 882786897200971796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 801722101559345172) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1098959680723976212) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 1117015865977405536) (lf 1319063) (lf 1319063)) (node (lf 15503777927) (lf 981877083783921704) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899561) (lf 107758515421220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268778629) (lf 3375485) (lf 107757508788260) (lf 10268778629)) (node (lf 3825541129) (lf 810727102864588816) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192781) (lf 9298239971626505338924) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 134155384815676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 107212853067804) (lf 9002956961756329164850) (lf 88520417976457)) (node (lf 12550840499) (lf 8043555118842196099096) (lf 12550840499) (lf 12550840499)) (node (lf 121510733439131) (lf 9298167918430513791028) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 765686706262540296) (lf 16980599003) (lf 16980599003))) (node (node (lf 84122774184073) (lf 119859854393390) (lf 1098987168514834502) (lf 84122774184073)) (node (lf 66524279021593) (lf 1134992876326207516) (lf 66524279021593) (lf 66524279021593)) (node (lf 843811) (lf 1004410478170505224) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 9002839847275296391180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3293521) (lf 1098959680724140052) (lf 872488965)) (node (lf 6509830169) (lf 9150269686876188377104) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 9298167911833444024360) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1004400584578973734) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 878287698908119056) (lf 1098999263142838308) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 981863889644388368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 1135009369000722478) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513076) (lf 122608834707526) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 878296496611885096) (lf 8117459206319666413624) (lf 14161207443)) (node (lf 64325524299827) (lf 7600869289869380583448) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869901) (lf 1135020364117164108) (lf 6241869901) (lf 6241869901)) (node (lf 16980599005) (lf 891787497708158984) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107144219) (lf 1080971125033140276) (lf 9003002015344788996178) (lf 6107144219)) (node (lf 102816283967642) (lf 1080949679992700956) (lf 102816283967642) (lf 102816283967642)) (node (lf 8929278100447367282850) (lf 765688908842614796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 909804095912099852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 93462515236900) (lf 882786900221427845)) (node (lf 1400995) (lf 756683905322778640) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 8855247897879028072492) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 990885382885965866) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098436) (lf 1008913528579162128) (lf 909818389563260966) (lf 81000834017453136398098436)) (node (lf 3020201997) (lf 8265123208911926280208) (lf 3020201997) (lf 3020201997)) (node (lf 7852302357) (lf 1117012562409111598) (lf 7852302357) (lf 7852302357)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 1135014319756378152) (lf 1044943972181000252) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 8265123213309972791320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 139103322218715) (lf 8265105228598277226574) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 7231790286609372577804) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 6862963506918730334248) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 1044912086343999500) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 81369229459476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 1098976173398310948) (lf 22541666230281)) (node (lf 1384489) (lf 8043555114444149587984) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 1116987273641558060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952553) (lf 122607895183416) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 89620398833688) (lf 9002893906963499352106) (lf 5301739535)) (node (lf 925743) (lf 9297861658262689251352) (lf 925743) (lf 925743)) (node (lf 2040023) (lf 1008905279020564532) (lf 2040023) (lf 2040023)) (node (lf 141303956283577) (lf 5460866824533992112136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429659287) (lf 1008913530458210348) (lf 909834882237677636) (lf 14429659287)) (node (lf 12013854871) (lf 6641602571436743295004) (lf 12013854871) (lf 12013854871)) (node (lf 1827035) (lf 9298239994716249522262) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 747674507984289804) (lf 1056889) (lf 1056889))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1134999473395974184) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 909808494965243924) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 8560090972305744085012) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8117450179329202356244) (lf 1335429)) (node (lf 1269903) (lf 1135043458626453624) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1134999473396219944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145129) (lf 111057050353700) (lf 16175145129) (lf 16175145129))) (node (node (lf 11342585993) (lf 3506557) (lf 1098986069003108388) (lf 11342585993)) (node (lf 101716168335497) (lf 8855247882485865283600) (lf 101716168335497) (lf 101716168335497)) (node (lf 12396716473473078771788) (lf 927840484519739438) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 68727597867061) (lf 1004413780731969604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87970662170764) (lf 107212853313564) (lf 891813885987225656) (lf 87970662170764)) (node (lf 133603213615283) (lf 9297933715856727310360) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855819) (lf 1008908577555447866) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 990866690986508296) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520954912905) (lf 131954482479150) (lf 945866977925791818) (lf 88520954912905)) (node (lf 12416524441) (lf 8855247889082935050268) (lf 12416524441) (lf 12416524441)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 76971183144972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 8560280123490093989908) (lf 1409392645)) (node (lf 10805813401) (lf 702640709794234384) (lf 10805813401) (lf 10805813401)) (node (lf 50032947060747) (lf 94563100639276) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175161517) (lf 1004410480183771174) (lf 16175161517) (lf 16175161517))) (node (node (lf 13624369291) (lf 878296495001272336) (lf 8560118003799113007142) (lf 13624369291)) (node (lf 1053944578930204834) (lf 1134986279256686608) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1089988771729391762) (lf 123151745384494) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982748852) (lf 1004423676470984774) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7748434236364146507923) (lf 837761900606865448) (lf 990893079265935416) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 963853888912982040) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398229021) (lf 1117010363385823308) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549853) (lf 1044909887320457224) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550643867) (lf 1135014320561684532) (lf 12550643867) (lf 12550643867)) (node (lf 1126002723126591642) (lf 8855364982673246896156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258149) (lf 122604942229516) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 945832893065330700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 93463857414180) (lf 4765048839)) (node (lf 88255274414894044227608610) (lf 7600815242275805528080) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 51132727140427) (lf 7600896322462261133356) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194347) (lf 122607492366386) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 1116999919636250640) (lf 9002956955159259398182) (lf 86321394720901)) (node (lf 11611226252) (lf 8855446040869469945872) (lf 11611226252) (lf 11611226252)) (node (lf 65426780905495) (lf 1135030259721961518) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259515448) (lf 990907373118521426) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 810733705035423890) (lf 878300894926897196) (lf 1044946171204288572) (lf 810733705035423890)) (node (lf 134702591025301) (lf 9298167903037351002136) (lf 134702591025301) (lf 134702591025301)) (node (lf 138553499295962) (lf 8855446074954330406990) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056415) (lf 9002677717688710758412) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 117660831105100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 8043555127638289121320) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 81370236092436) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 1098959680723779604) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098951421958) (lf 3482023) (lf 990893079265738788) (lf 9740061028098951421958)) (node (lf 3825541159) (lf 9297933711458680799248) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 8855364991469339918380) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 107758515421244) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 963877532842246168) (lf 828760193340211250) (lf 13892722831)) (node (lf 7583670313) (lf 6862945483724127797272) (lf 7583670313) (lf 7583670313)) (node (lf 16711950489) (lf 8043708256622689763380) (lf 16711950489) (lf 16711950489)) (node (lf 17249018089) (lf 630578718649188360) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642887) (lf 1135001675037114412) (lf 945863679390908484) (lf 14429642887)) (node (lf 135252279705750) (lf 8264916049926136627228) (lf 135252279705750) (lf 135252279705750)) (node (lf 12987084341976450695248) (lf 9298167939321234718810) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050873) (lf 6789167508031340363788) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489035404) (lf 1008923975214694486) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 7896017203845363302440) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044840) (lf 1004418175557320724) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440961) (lf 7305739396888977145876) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 9002902902068126203924) (lf 1597575)) (node (lf 1826959) (lf 684626311284719632) (lf 1826959) (lf 1826959)) (node (lf 1908935) (lf 8265105207707556298792) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 115455096930340) (lf 8255266891) (lf 8255266891))) (node (node (lf 1006739467) (lf 3408255) (lf 1044946171204288548) (lf 1006739467)) (node (lf 101166412513416) (lf 7600896307069098344464) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396716473473078755344) (lf 1116991671687872558) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 112434676557187077582389300) (lf 990899676537126980) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 1044936275599523896) (lf 3422724115)) (node (lf 133603213598867) (lf 927825091356901400) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 8043744288718243676218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8117315064743311228936) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 138551552344110) (lf 8117513259410799607882) (lf 10268876937)) (node (lf 136901614280873) (lf 8264979100320919928860) (lf 136901614280873) (lf 136901614280873)) (node (lf 1990887) (lf 1044909887320743944) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 828753594659684388) (lf 4630683653)) (node (lf 15100813465) (lf 7600761199080276983824) (lf 15100813465) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 1080958476085477420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980517037) (lf 990883183862710310) (lf 16980517037) (lf 16980517037))) (node (node (lf 15944059559947) (lf 878300893047848976) (lf 1044926379994873894) (lf 15944059559947)) (node (lf 1417261) (lf 8855364976076177129488) (lf 1417261) (lf 1417261)) (node (lf 7852499027) (lf 1008919572671741998) (lf 7852499027) (lf 7852499027)) (node (lf 16712130791) (lf 122609103142986) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946361877) (lf 963877533915988008) (lf 9002956965054864048184) (lf 1946361877)) (node (lf 64325255864357) (lf 1134990677303197720) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321693) (lf 1135026961187029068) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 990866690986868744) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 9150548916650155622428) (lf 8389107771) (lf 8389107771)) (node (lf 1908965) (lf 1004411577950584844) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 8117513225325939146764) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 1098971775351734308) (lf 13355786375)) (node (lf 1368103) (lf 9150341744470226436112) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 8855274919476792344620) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 990889780932476978) (lf 16040911055) (lf 16040911055))) (node (node (lf 6346382602072256233604) (lf 878287699444989976) (lf 882798990016872490) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 9298239956233342550032) (lf 3154436111) (lf 3154436111)) (node (lf 16577650899) (lf 837768491838160948) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554793) (lf 1098993765584724050) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 107213927055404) (lf 127550328799292) (lf 1237015)) (node (lf 1098979476296319124) (lf 6641584557038233780252) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553297944732) (lf 8265123247394833252438) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153058960071049438) (lf 76969840771084) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 86322065875085) (lf 131952334995532) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253529727008) (lf 9297933724652820332584) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911015) (lf 1004400583371014164) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 7748380189865518874644) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9731907719) (lf 3408249) (lf 108856349261860) (lf 9731907719)) (node (lf 57728185999399) (lf 927820693310390288) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998018190) (lf 8855401020266358947884) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 122609103093820) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 1116999920173121560) (lf 1098976173398392882) (lf 1187857)) (node (lf 335889) (lf 9150341748868272947224) (lf 335889) (lf 335889)) (node (lf 51133398278219) (lf 8043744285419708792884) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 9002641686692668473352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301653) (lf 102265520603182) (lf 8117513256112264724548) (lf 31337759301653)) (node (lf 3825639465) (lf 810733698323693596) (lf 3825639465) (lf 3825639465)) (node (lf 12987084341976450596896) (lf 1004379691844468744) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 828739301277106188) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 1135024766928781398) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 9150395800859894513704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404841) (lf 1044957719029415956) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 8560117993903508357140) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p38687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc90a51ed84a247b290dc3ef243548161f29204a3ab154c8ea44818ae6120215ac24f05690ae612782b8856f093c15b52bf87de46e228dc56f0a354af61f583f888a70fbc229444d87de1132225c3ef089511ee2b9847a88f315cc23c447f8ae611fa259c3f109650aee12782ba89770fc425d44b587e212d2273c57109cd0c861288320857b093c15e441787da105a227c3ef089d11461f7845089730fc425c45238ade148a28fc56f0a3d14762b7851c8a4315bc29051c987de47222c2c56d0b094aae1f692aaa4cb0fc493252bb809a20ca959d2b302314ae60c392b790aa1eb644187ac8a1f143c11047bb8f76082a41fc85b107d4ad611e8118a19706dc0f64fdd9fba432a959c06104d94ac62e383f8a55f18d431d85aea55b07040ae52ab80d2179420b52a98b42007c13652a78aca1dd42bd5221891e4882863c7750a7e04fc942921d254d3f7e38785530e7112de1f884b69fbb3f747ef84cf218d3f7626384c31fb94a9e11383bd254b06b40eb52a3898e45fa8c0c4cf098e4602950c1c1253f03cc110483b8eda15a494b84a31086211444e889310a220ec2bd81fb09b14a763b6853f250a4a6e114929990ba075c3dbc7fd0f6d4a5e0d887070946141294ac095252708f40d452918e220ec292dd25b21223f2426090928aff15942bf528f8cb2195c2d7528d82da0dca945c2290a7e4a262b2876d0af61b54943c8551103220c44052858aca08a429f857aa5070e2c1c688e0a503176c30d5275a072461c26291ae896f1a3425b4ba3a4ea2e8c1dd8b7aa1af06d406a81eca1973f8486b84c5219549fe7018ee1098a3aa225bc135096d49f63bc920b24c616ba4a5c94b071223fa93dcf991e9a13147c85279877a273a93bc3ef0c6616ba93ac3d3077a3182939c20d042a06a23ecc7f10fb149c6109821d035149be9308237042a07c2936c12b097149ae00c801f013549a600e809aa4cf15c42b684faa4cb15bc2b884b2a4c7178c2ef875e8617092c1855261846e06a292fc3f1025612da92ec7110765496e92d8fd1097a3f4a92dc4cb098a42aa905c779241549661f884b6a4af173c02a85f500ea4956436879b909e1e6a929c93d071223ca928c38911e13eb67d68fb508d63ef28b6d16d22ea11ac8be524f8e220ed2926c1b703e5492e3b186970e4d492611c80db022d491e2da85f4a48b1194231845922e5490e08381091de9490612480a7055d201642788049e773d0c7a384c31e751c762ce859f0e3948fe0a181d688fb15b407b847ca47b1da41ef523b81b603548de8061005548e62318105156148de3ea87c2a46b03a43bb875e8fbf0fb42b98571082d1b9e37386f90ebd0ab605382ac823722243ef41158236084408a523381ee044a918c5af0d42190a917d1790b7246aa916c135097548ae01a83f700e248a63cb8800a44f00d41fb52258056475c18e8376a44702bc2265221892a122455547db913a1f6a90fc5650afa075490ec8530f67224c3d940e98e1a1c2c2d740e581ca004c074426d849a09b290dc0af089d48662e086f30c35485e0d78506a42b02bc22852138b7e189c32352118ff2216642d8858a41f1c1c0d883aaa41b1c64905c6570ebd48262b7871b0ebd07de33e85af0d7e1aca0fac1f5041a07da903c5b704b548162e980570805480e139920184b247fe03991fd8f8a1e5e4458796a3f701540bd8074a3f3061c8fbc839113a1ea28fac28d04b147ce14382c104b147c61228345058e09720cbc6cd02f20dda0c7c197031e08828f7c66f0cda1d7a8f6c68b0e360c828f5c5bb06920972375c229041615ec3dc889d10a11b7e36f86eb0ebd47a60b186bb23cf062c36d91e58f5e216c44246f78c5216bc01282ba82bb1c3c28f415782ba00540ab46e58dca1bdc3af51e3815e189c227857308fe1d3c3aa866d0e72190a8f0c3ef0c6602e422751df8e320ec2092c127024a08823e7d1df0f9d46f60ef81e501aa0884092824d01c200ac0ef81e523791f4e2b9847c8f271e4c3e948158fa2204642788109013222440a47878f0e2022003c0070002174413151df911221a2419c3eb23bd1f5644487d48f1f1e3c419400980120004435c5cf08011e2e3c5886a8fc71e3c3f1480b8f16202a8efc5c907f11f8644487ce8faf1f8443d87d6a3bb17442fa51db8256056a8ecc8570f4b21dc3d2464d82e605dc01546498c9a165432451d782ea05c4015416982d605a401551d58e1e06e428f51d38b7e19c235bc07d011200aa358c6b70b2e1ac28e8c20f042a07ca8e4c1b50372114287bc1b7036a43e2194c75103c2079c110432586520c9487b832f22750c9619d832522190ca687d911b065245828e2c211042e07ca12cc24504b1418683091c92389470e8e191d1064a0cdc83451d1a1f60c9c84151c9a392422c19390fea0c3418419d8325066e41ba8e7c9d90946275a8e6c74b239706dc1d951c986520cfc83151c1a382265c17688d2a38b41848e250f9825200ac2d58320a0c343e4197834520c143e683d832b21f1471e177830514f5471683890f5066644828e1d0f720ea0cac88d51c185de0c1445d51bf930a0bbc4f051bd80ca08828ddc2ef060a2a228dcc04b07f13d26024815a9ddf46e4777802f00663d22777d1b91e0200e477751b9806200dc01e8ef0a36f16b42d58085012200aa8dac23507bd) (ReplayFast.packedGroup 6 0x33cc2418cfd254e196c23f885510a60fec202883d10f2340c0b184db0e821ca297bd353153208d43ba8e8119e6120c67e92a701ee217408c87fb25ee0f7a9cbc2e318a11eee0b187baa72b07d48e281f3272a044a99bc23b266d4e56022807f26bd339611c89b313620f541df8c5119ca036c92481b7022a07b410f80f3271a04a41d991cd0eaa4e4e2158670a72302e415c538f80964ac29c6c04500b200aa9c5c1a109f54e262028478a70f016404d5385a4564b029abc21702314bde04b92f6a58f088c09f818d258e07529aac229027e4d5c9424e81a6aa3a04741d37901b63a0a9c1c1b90aa207ca9c0c0f3022d3a067418e8126ca18fc688537f83860eca9bbc5950b4a1aca740ce811d0731441718c9e9d032e6468983d726aa4d9468893771a1a09049bc80d901a618dc31e82d51d024a045ff4e81a1ca344c5cc8cf3017a1534740822726aa327c16d82d9217a3a0c0d5821703b204643d88093052e1e445998157223605fc8044e83817a1da4741822726aa26cc4d8937b0fea0f7c1be937d021a475c110537d82320aa407a85ff0b5e1b1c912537b8ed21ecc43c933f0e52339438083b4a6f34d5408a9281012e2ffa9bbcb991a2633cc2a6915d0aea15829b3c2b126cd4dd6204847ea6e704fc0ea5371908a214a9b7c1d926db1ed43fc536b8f024c629b4c06d08594d9e18c802aa6cb0bbc64f53638272061a99cc1ad26714d86036818aa5ef2ffc1c492f6a6bf06cc0da802aa6730f2c99c535d8d02497a40fc845103d4d6e0db924ea6b315fc9abd2b703194d5654c935385da327a9a8c6b10d1d4d3e2a0863f1a254d36362875ea69710c49a4c65508dd4d1e38a83b30d0f1a1c3af53458bea4d0e3c587c4a6831c641da533f835a0ef40ec5231879648c299ec7a510ae15e299dc5450ece100a99cc70507594cde3c08584a66b18a415b533381b64c027bdc2cf1ef54cc643c87f4a65f052c0a2802aa65b209443352eb8ef64baa995c57f256e062a994c1ad03b21ecc4298578a64f1f344035325a3b215fa987c093047a4c3c991c21b03514c8638384310a0d022604480d902294c7e1ef92c503154c768eb8378a6371c6c29153198c2e19c298bc09725fd4c5631e85aea6270364069802aa623158429052318e0a15143b39230a61f024c11e8110a61b05b41bb530b80920382984c0f502311eee3d987baa60f1ca4982c7b711314c0e30b90f8a603025c08a52ff81ee046297ec1b10a0d4bee0b68378a5f3025495a52f7812a2cca97ac05d04d94bce07b847f0ce24bc62118118a5df48c420152ed8bb609b2975c23b0aaa1612974d2c703094b9e0dc8520a5cb194423752e3842e044a970c7030a0d4b7e2108118a5bb1fc444b52db827e075a96cc7f910b215fa3d3c7a70ff14b5e90e81d8a5ab484420152978eea4a5a969c54319e54b4602192cf815e039a966c1d9243a100a965c70f0a414b261208584a58f1ecc3d552c58f5e1fe2950c19104414a5e1c491b4a50706bc282c70309461412940c2e7193d49f63818504a477117484752318e5248ae43c8852a44f2164953521f81f2088290bc86310a1482e3c8885080b3016402d8220a40f16fc30d52038416219a8f9c65b08fd47c600d809aa3d716fc94051e38e0621aa87cc65b0ce143de2a292c0929704d43468320914721e439548a18b7e478a44fc24d24f92276024923a9137171491846eb8aca1baa41dc6bb1075224e114921e87c70f8c91548918066480a2bdc76d0af51bde12786f6911b094487b488b84a243e2444c56f2541220e2b392968e1b1c34905487ba506252a1fcc3ef07f121de1f19226855b1884156486b8ace485a42dc3e510d5213e01e91ea909716ec8f847fd848a481a2bec5b723e509561228254855f0924157444587ce1112201c5650af90ff61f283fc84cb0f942014247848e0992130c24704c1098e123826288830f9c220425b848a096a12bc24504ad0976122825c861b092c18643f787c60fda1ffc3e507fd10061f2840089530fa425445038ace140a283c5670a0d11be2b5846e8f7b1ff43de47fb8ffa1fea3f7c7fd0fdd082e42d820a906f216c41b47b590b61ed2412c85b10491fc642d884a8f4f216c3d347af90b61eba3e6c7f10f991e8e3f887a28f3b1fc43ce400f909e003a417c84f105d1e8642787a090eb21dc43a482390ee208a41ac88310691f9e44187e6907b220c41e487991262242422c8931089206e449881a8fd7224c3f54863913a218a3c8c89d0f21210e44e88429073227441c481d913a20723f4c89d0fd121c643888788e1321ec384482d90f620b240cc87b10311f7643d87dc8f3f21ec3cf482b911620aa3e0c8890f811e1644487848e93227c3a4486791461d22432c8a10e91218e44d87488e132234384459190ca1642430c8630b21217e43085908f83217c2c847bf90ce1642105c7bf04151ef63e0820a8f731ef410547918f72082a007c791001d1e363c6800e8f131e2400747858f0a003a961c04d257914262b385088a0b159c28244d98ad2136226dc56909b511c62b58470887f0f9c21f444387ce110a21ec3e708794b062b2857a8aef15942bb45798aca15e2958c3eb25614ab62b792aca54f08d4953415d8ade05728dcc3eb237149de1279276a4db0fc493652418c424902911c3ef244548b6346922ca42b)) (q (ReplayFast.packedGroup 6 0x112a8eec5b50ae215cc9fc8dbf255647746d654c788b6119c6e154c58ece1caaa61c71b03860ed2a60c24d054152fe2b2853d0d2a15ec577d2870dad2ba65748aef15d552f61cb8378936726cc2f952e3841a4b8aa5dc05704c552e61b283b2a83f16ec1a282d3283e0972a5bc70f0a3552d63148646a967189c22754b18c661142a57d34304b152b6387875ea95706940ca8220a953155c0dc8560a94f155c2b094a58372148aa51c5cf00aa10029bcc5d126f152862e785f4a93f48dc15753bf8d9a4efaa4ec04104b9526e15881bf075d522e091832b061a522c12e539986aa4e62a4cc04902b6525e01080e6a92b142c936549387be5246a3f86d6a91f0084071548d8b7619dc12d830b2917046c3e1548985b20ab2a43cc45077a2dbaa42c6270c95520e2e286b4a9031bd4358547f8ff6221aa3ec3d718c551ee08d830aa8f31694356547786fa0d6aa3ac015004203829ecc05304e64f62a39c7cd0af951c62e7946ca8df01cc92a85f290831ef442093caa8db19a42f9546b8b9e17caa1fd43f04b551a616b86290579519e532946585da30caa31c59d0c9551863cd944ca8bf0bb45e5545d8b3a190aa2dc5c50d5a1694321545982c64ee4a2bd1e5030d515633185f2a8a7189c90d54518e6e1ab2a27c01102b15116020944504b5513602a8074a8971bd4a0154498b3e1ad2a23c5a50d5d17c612b93430be151163e2878b27f1510e02a818100e9028e05180c8a8831e2c2f9543f8f9620141fb543d8c6602e415e543b80660ccc3fe54398f821f0c12b5437a68617ca220c621088150d600892bca867005495e543189fe2eaa555c46b155550be53e82ef156550b62db93450ff950ae8fe8074a85347f412c54278ad603c410554258c4e4852a11c01b01c1508602692b0a83f1f2c3d080cc87fb173c1fe541d8a164852221c0a70c42110aa0dc7372833171435654178b9e1f02a0ac5c92371504e3e488710d3d504634086aca81f189c321540d8006001415787d70619502e1768c9c99cf0ef467354098f3e1f1aa03c5c10d6550160f58f48a8071cdc35854018e6e1ad29ffc5c727e14ff65c883bf17354fee2e7805504c94fe62e79246a7ef137492f53f5825605629f9c5c927e3011c95e53ef87a248f29f6c70510c54fae9938258a7d312bc27353e7894610c4297919e8d0f1a2c34353e58e0a1ca29f1cffb22760d2483a53e1807a09529efc0c3044a07629eec78125914d260789348a7b71aec0b184daa7b301d48fe825aa7af1aec0b1876d045e061c3d487af1072221426d86db07f617a421653d583861c6c28f52ef8ece4bba9e9c0f301ea00aa043c08700f600aa9e8c1ad0e0a0eaa9e7c5290862120c8cc53cd8a8a07629e5c16327931aec26c53c78a9a33ca9e2c7cd0f7d48ae2a28cf29e5748ac3954cf3879633ca788cf1105260a1483c4f119e560a1c788474590aa215c44088750e8a1b6a94bc705252d1d163a2866aa787475c015831106ed0c5618a83b2a5af4b5c96053c18d764ee44428859107e15fc0fd84d8a77f05e42734aef8a562bba9dec703252d4eee117818aa7731aec36b4133836607b2097c133025e08829dbc16327614ed62a085430a522f0a59fcb3f0a8215145734b3f967e150c57753b383e649340da82baa7631db4995c22f26554ebe008801b01cd4eb611683d10ed20e041ef53aba7562b642418ac0a75712442438d58a75306dc11053a78aa216129bac0fb0cb64dd29d1c1b707694cce3a587150e32474c2d74d79a5d64e8c6bc93331ab212146a153339af2123c2448d2c9af34bac9998d5d9aba35e23f5c7eb0fe94e9605693a0a7474ccc975939b04724c5a9d0c62905714cce3bc930326664bac9d093a319120b8c66a53a38906330c1718c78a74332ec1718c6ea73f0ae405880ad022d4cce31f92eb26664e6a6aecd47090635729cdd39b15b22b742478ab4a73b06dc92e539ba736124424a8d46a73735e42498d42a7331a0c35953978aaa08ec926537d835e14cc91f520b8aca058c905857ea6f71714357537980a6091a0c1c1d70402060a9b2c13d0446075a9a9c7030e511fb63f681d6a69f1d4c8f68376a60f208c42b52f78a7a08bc977d2c124561c9a969c0ef01da330a94bc76725dd4a061f883ef0a393a0e34e81432071209e3de88269d0306f41104d138f6a075a688c74b0e9e1484686c2170fa5340e98281d88fdb1ed43f64cf3835a1c1498381d88f731eb43dc4ce58342055a64fc5b507ed3146982872697ff1fa43c883ab02be0c241bb4b998fe21fb2599c2170a412a6606487a3100d26ce3c5880093634d946888b331a1a26c46728d1325d633cc5cc49b1a6ca34449a98a9926f24a045ff8c9f05c6314431f80db1a262e64113935315324d946888769166634343c082410b0a14949bc80bd136626c464f82e318a2034c06c863d0c6e0b546818217021a4dec3fa83df06fa4df2681cb331a1a4d4c54c824119fb025c08c4b3396664d4c54c8ce51a2633f47418b9899fb4d946888b3319e70f4c31f8c5099cb4d4c54c93651a220f5c6728b9896674d4c54c93651a222ccc5cc823925ee33cc64f934f272d2cce9a98a9926ca34447408d031a261de496992f7047a2ccc679848319fa4a9c32d885d0ce21fec30b929717fd340e9a98a9926ca34443ba8e810a8a4bdc108823d1666) (q (ReplayFast.packedGroup 6 0x380ca7f856f0f12369ca128df107ce12ec6ec85b7048a376c6f995191bd2171ca8d885f0f1654762db828728d951562db8ddb0c520b5414394550c8d546e2b787891b4e50946f8875d0ea218743108ddd05aa19c432355198ade50946f885b7008211541fb88070f9a0a1c12d83451bc9545e2b78573015e114aa7fc5710ade19d433b8df729a2377aa0fc1eb0ada15bc2ac52c5843e084c08c4c73833e499a55dcdc9284236ea54cc18714874b141ef489180a622423c4d4cb0f12290c54c9421007212ec2db94df2a1e1f2c4028c73157653fc74e4abba9be53dc55d4c738976543c3e58805284200e42db94df0ada15bca7b85590aae071c31f8c7315772aec76184c31d9d31cea8787c3059e00e42db82450ade15cc74b8e9d2a123aa473c83e7014a19d43e0941f086a10cc63955158252054aa87c0390b6e0b3c14382589533290c54c803b2a1d53fe05e821f04263a6408b8669020e15c42b794fe9533290ca108a991c22537c2618e20aa2711ac200550fa842384254cc7891486543c54c94f71d9d543e1688e0c9533543c22e8a98aa1f5084a7b8ea89533029425d85b529ee3b541fb8107153149a6022926902b1542e2e880530502098aa7fcad109462b228fac5b723e953f62db8258a9f717442e78ebd9c0a4aac70a4abb88ba0fda521d4fb0f13290c55d8dfb1be21e247018dfb099237a26edc5710ae617442e78ddb255637b23c4c4bb0f1237dc27f8df3017a087c109856f0ae610642138ded1b06044ca7f478987d602941f385710ade48b46ef9265096a092c2cf8597023a00749f887df1b0637b46f9802f08d601543c4880b29452aee52180bd043e15b4109856f0ae653f4a8594df2a1e106421381131d7a3b447598d9908d6041455e852715753af652194fd2a16543c25f8ed5017a087c1098419084e3af40898da3157311ac0828ab8aa230684933550fa9be3b0c25f8ece9c7715c42b985d10b9e38ec9558eacaa1753f4521950b29be543c2648ee0aa1f53f452184bd2a155436955842c904f209c237550ba9be3aa425f8e9caa1315c42b985d10b9e541e71b92ab1d2554162b885731c8a4aac75e51dd8ae215bc8ee550382520c82a80d4df1db153f65218ee929be3b64a1084c31d4153562b885730ba2173c693ce4125563ada521c4bb14864aeca6a94fd1d42117401d84bb0b6a536476c95012a061a4405e8d272a0e541471255078ada15c410982190a02128c6998d390ece1c8c44b8859250a07cc5d45505aa0202f42b8856f1a6234fc2528213043215bc0f98e8b17560f2c1ed948b19da0d547304d27a9b23b642b6856f0ae618fca8384a31a76349ca828d3caa0f15b42b885731a66349469a950589123b4aa81c5710ade31a42518c66aa0338941698e8aa9fb535405294d908be53f42da803b097a0fdc40387a3299a033471082d31d0d53362b6856f0a665332a7ec45f29b202f42b68213043215bc74e84ff1a7614fc0f98baaa9ab53647618ec7097a3a5a521d4d9017a087c10982190ade37ec6f881ef1bee13fca6a84bd1bd24fcc6c18df30226041452154d59be237eca6c8df709fe117c2b6856f299b14fc69d549d8d0604a41aa8320a8c716f4a4e54318ade15cc9114865910221923ccc79900e54ac6a0a856d042608642b792bb29a9100602b85d308014a1e25a9265003a167c3ef4ab98ae215bc2b98ab909462aea776c22f0eda4b04772d2870db53b7636792669d974ae49604ea580be1f7a6ffc59328c537466778b930a5a33b225dc4bb1dba537ca6c8dff25623bb225dc4bb1ba23a94776938f29f93a96a7b8ee5098212f4a668dfe897712eca7b8ee51d963a94a6c84bd1db93b2ea7b85c5299650c476554ff820a11ac55d54319dca117c05e8571042608642b792bd257600546ff81ef096a0734a188edca9ef1cdca7b44bb9dda12ec77294fb29be3b74a1094fd89863a92a7dc0bd29f315b410982190ade5352958c5710ade133c2638ea51dba4ac400a84b489773bb425d84cd1bfd12ee77694df097e3b72226c5710ade15cc226844b0042169425d54f78ada15bc2ab54f58ade15cca79c0b90c66114aa78c683064153be082846b144d53b62b78573089a112c009859525792d16241848916752cd659a848f168953ae44086daa9d321e439254e78ae215bca6854e5809a0562a70c12902b1535e3ab875129ae1ce25abc37706f20c4c5a8c2690b5d2ba65748b57169e15145a84b578a5a14e45ab54d78ada15c435484faa99f1d5c3a88738a99b4aec75247998f3e1e62a63d3310e4d50a6a148078a3bb04ac25d4dc99b92536c6d34dc9a98e3744a7094d729be3724a6794e5299a1e7443791dd097a1b3ca018dcca9cb15b410982190ade055c0f994e38e6e155aa70d4df1b92130c6ea54df8ae215bca6954c7a98e535e0208daaa98f3744a6794c7064637442da94d724ce1b3c8ee886f1b561f3412d54d7a9ae36aaa6ec4c31b91536e26784c51baa3724a6cc68124c9535e191857104b61f2c3cd94cd1b4e0d6426284b71b91531e19194cf0b6a15b42b88213043215bc6d5825b0f961f14402878b07ee477436794cb09f6531c0d08dcd29ab07b42ac54d3825612d2a68c3f12459533e1438daa9b5b36b46df54cd8ae215cc0bd819f1afe513403a8dbf00a636b69558daca99715bc2b994c98c4e) (ReplayFast.packedGroup 6 0x36b2253c5710ae6541a1f4c12902b509862f4878904c215f42b685710ade15cca6f8e0707d24aac2538e93097a362475b44a78bd21e24130857d29be381c2b9857107d24aac95d950509864e3c74943e98bd215f4a6f8e071c72129ca8284c307d1129e2f4857d29be381c3c482610ada15bca0a8e37097a362472044399d264ac475b43e9883238da15dc17b1b7d092e2108eaf084238541258323084239ec33482490b6e0a1c166943704ad092e2108e7b0cd21d442f4875d0ce238e415d859d049238542db824b050e0b3413095171d5a10e42be803d06860fa221cc3e7048a15c42b7857329be381c2c78cfb1a02341c12b8439094e4f122c7c32b066e163a1f4c2490f7d092e210824b0bd21e24a6c8e07098a38ca125c2bb0b4254141f4842104950fa62b8856f0cea19dc703922d1575092e70a82451c720174a8285b30576168c2d0859f0b3a09242f48e311bb61e242be828704c201148ee8e2d2a2e381c75683e90f82188472480ad005604a41258aba9bb73854a828349007a376a718c7c31c7216cc1438e2d04b601047194e2d86660cfc2c7cabb06ca0aba15dcea51c2a0aec55d858f055e3a947168ea51c6238ce2138e929c630aec55d858f055e0a2c2db94e71c0e17a4020825b0f9620147188261098a1e22718c0411d4a15bc2b98c9f24463ab422a8eae857708743ad83091c620dda125c309049602b4a7a8ead07ce1d5c10c8e7b07660b3412b87c30f82187416a82ba9c633a9471c829725e9376e1248dad9d5e1efe2db82872a3a4d0c12d458f9d4a36b2124c58f0b9e174412495050f7e0d142c4c5891cf52aee2b88573157509262e785d11c6251541248dda9c63173c2e8821d0ae21d6c2b982af1c624aac1bc424984925424a6c84c51c0d09262e785d1083209241578e318b1e173c3df8e2d866e39ea124c2490832163c19185cf0ba238b4a8286f50b921acc3418e5d065a39ea716c58f0b9e0d1c73d4dbf8ada15c437a84fa849317a4124458f8b9e17442f48dbf2a12109c3ea858f0f124e3c130458f8b9e17446df9509083238e42c785870b1600c43df8e2f0f86046c7164e2f851a096a6dfc5cf0ba236fc26784c52a0a53647034e2d86ca397408f830a9b7f173c2e8858f0bd215f4a6f94551c0e130ca824dad86ca38e26c4c1eb0ab12aee72e92ab1c5d163e2e885cf055e3624a738dad0faa0a542c78abb0302381c262950908323abc20c85d10b9e1f5401885870f7e505412d8dbf0f9604143cd80789c0f15c42b98e3d25563aca55dc58f0bd237722c7c5d10b9e0abc6d687d5052a3624a7385870b9617a4a828e070f1215f413087bf0b1e00cc0bd825b0f961e6c9c78abb2a12130c7594e078ea21d6c2f486ff1b5a38162b68571027249c427d4dad9b12539c2e784211d6636b46ed85cf0ba21314263950927e654126d6c19f0b1d362610e875b06ed2aee3ef805100e91f562b885731b224aac6c4458f8bd204e43df94d50bd21d442b685710eb6163637f84fa8b1315c42b992ab1c650abe2b885731cda4aac7184249849237742be8789097615bc2e5858f0b1a17442e787bf2a0a0984a128e3b055e38e471787df00a2006c02f8abb1b1200cca1d87c30b1238b405387850246537c71e45898eae086431482d50b110abe25d87570ae208642b992ab055e18a416a80ad0b130ecc15d42af8b9e3974199856f284a38ec2c585891c92029c73d83a7058e0abca0687d50f86212a130c5710ae636b2124c789097615c42b982610ba2173c6d684bb04c217446ee85cf2a0a172c124857d0092548c2db835102520d9471c8e2d1c661f7c163834500a2017c55d8d8904ae00cc3e5879b00ea05ec0ac4261897609242be8351025237743c482611baa01241b28e4502b209d40bd819d1b4600cc02980750f2a1f849bc426186ca15f40d082609b931f843ca4abb84ea0a346c44261897609242db857d06a204a46ee87570ea208646e4804902a607ac39c8261057e0b5406a8287076a222c19080510b4a165c32186630be621a443787e10f9a091c12b83451c6509862be81291b9237741308aba9b9315f43c48dc929ca36ea55dc1290eae1d4410c804902a607ac1da873906421f662d285970c9509862be8789274a2aea124d4e71bba1e2425d8dab1c5638842d9867504c21efc9d282488f7f15c42b994fa849315bca128e191c0e188412485b329ce388433a83e90f7e1f64703856f284a386470683651c0a0924161948884c315bca128e1929ce38841f482d51c0e092431083651c0a174413d82d90f7e1e4c1304ddd8afa537c6ee8e21257653dc70884bd1c49548e31482d529ff02b415c54558dea54426eecddd29aa15f43c4945500920c8ca7f86f509f205640949521aa420c9c19b8e56aa43399c1958e54aa3f1e7440954d58afa12eca7f94d50d9e16dc95d9509050e17d443787cd04ae546e1668e78a9ab53fc3678789097615bc6e49425050e01042db825b0f961f14402878b07ee17d471d94f708b65352a8ccec708aa3b4aa7fd4ff0afa08743ad951106f153fe2b98571255615f495d9267033e10b2a2acdc91b75377695d857c90bf0a1c25d457d8f1212ec6d38dd910be16dc9c78de9008253fc400878b100e1f342e294550afa3772a7fc56f284a37c41fb845b29ee37ea67bc56f0ae610d42198cf690bf)))) (q (q (ReplayFast.packedGroup 6 0x9ec78c47cf8ba2542c3e785f2aa7f2afc56b8483156554f61718cd2aa770b8c64e553985f20b8c5435537a03238f481d434f82821a6c1a755358ec61a5c36b5533884211eaa98c05d00b60deaa97c4832a5548163e88811240954b60818a688c1f1d3c3ac86ab0c1e1bfaa7dc2410b2a164ca7d54eb87be53ac3fb552b845a4f5aa94c23904822ddaa93d2b90afd54960c395178402074aa84c23527ad541e10d8110a9f7046407b8660a9eb1fe409e87b503b94846953921123694f5e3ba92d92369495692a8072a42f1c1c90b4861827a4f5a384c70910c15376177830514c55356772857ea99b026415454bf9c621982067c2ef186d032e0678003019548a61a881ec90e700d4039922910ed19ae33586db110221caa5eca77077e299a61fd4bd17b60b9c61f54bd86020bbc5e5487590ae21d433554a394e652361768c3ea9171a5c1c19120a86f50dc631c3d10772318aa44c2ef188151165ef83bf179d510e11c8118a87707aca4c543798a60efc6224dc9806a014ca858dc900e550ce11c81eca82b2f7c1df8bcf036e5032003c5d10be621a443687e1100a001c1fb540d97be0f5c5ad53e987620ecc05a82b8a7a3323c1df8c5e913b093444e53cd8cf6522a9acc22f26b14cce3aa9332a41708bc90552258b5648923f2c5270fc94f163b194bea77b14ac9de53a78b6a51129d2c22927994bde3b392f69d07152c7414e818baa3a0247bc22911ed1f7e29687de9c5f16dc7174439807a10e29a5c0f126954c860d89320a50714cc941457b8aca15ea92bc5bd24ad39760ba8e5ca3eb00cc8fa53958a9253329bcc28126f14e0e0b694bca67f1b149f4533b87964f42987c23b274d4ac611d9382a50f08a499d484f848a213a8dac775236949fe07b91f2a3ab15bc8ea525780820fda91bc20d042e045a866c5cf0ba24332916c2cd058243923d3c48701de08c491e87a7021547ee17182e71259477600b8019251d444e02592ce9e233c4414182911e314416605848b182140de28584509fdf04940ad4fed84724e527f5c045033e0562777c5d50bae1d7a76ec68306a61aca761c551266d3af6201930708e13ace0dc851e9d4b1d643aa868f251d3a0631185bf0b5d39ee03182209cbb099c1bc4e49851e3c42722c23901ea088271ec4c9099e40da71dc5d104c538e671c83310692443271cd02f06663fb271bce3706660cc480f4e379fd60d248824e339c66444c1a48fee9c670ccc198903a9c6315cc07b82209c5b08b40c34ddb849a0fb42f280e891ef14b496048f591ea23dc2d74dbf844e08c41168a189b7715942b48d689b5b128c29990309a0f0ee41de8b949a0340ac8528349235533de32e85ae98331a0c3564abb847a22240438ab98ade3a02432c241022d20de11b930f0126035c068816903511f7e0d787de8fcb220c9b885788fc708a40eb47df845207623eac227267d1f06a6e8dba8b230d2419a8e088b1f220436b458990ca4ee2252c83910f910e619e825a857717a409d8ddc855b0a1c12d4295848a213c91b82ac827704ec21c84a5052a0d0c73c94d9098a3a1a14ac4a529b210e409d824b0b120a5474e84c105750a56a6c803d0b6e15b42b884c51b320a541468e2f0dea1f2c27d879b23f5162625294d9087200f42db824b049215b42b885730b1213142688e710516096ca2287cb0f8a1b3c402878b09f60fdc2f9809501323b44910858d890a30622c4c4a529b210e401e85b7027608743ad8e9d09823a842688e6b0516096c2c486cf06ee1a0ca0d45898f8a1e2c2db82490be913462b685710dea069c27d44a5887200f409d85710ade12947548349098e3a741f8922d096a396c08e82872919129621c803d0b6e091409d813904960f9412485710ade15cc267927f07e248b425a92651cca047401086730b4a0cc42298ecf06161f943f188050b220fdc1b08cf6887304ec21c8e110877133c71544398872536471042959ce204e46cc9271052910e609d84c50982131c75482bba9ee3a8214ad267052a060436792568277171c9f8824b0ae215bc15d91b9027650cc25a413b8276366426392b11b4504ee09c8eef29da0fcc10f8213027636ac70c8e2102262ae470e413b80aa14941f28249048a16dc1468439289a495c3ca879d0f2e1e1c43787c5294609942f98e2f0d761dac1a48343067a04ec36b8785110a20dc26884a50f8210ec73f4439851a16dc124817b0282096c3e2878b1dba17d215dc5890b1a0aec2608e211b323b44146803300aa10e403a817b030236fc73844398f2a1e1ca51846b29da3b0a15dc58d049215b42b78e251db2367476985b7051a00cc02a82bb0f2a1e743c3886f294609942f984a30912121469d42bb9b3a015421c82bb00e916362c68ee9098e3b622c6c4cd09823b822c4c3eb0ae215bc2b9922d29b212d493280210b4a114c2c684cd1c56368c7328ecf1daa16dc1468033066211ac2c4825a8b1b38947748d9d1da63b1c730828d08d650ec2c4d4a3094f20443e544399ce63674018944284c31d442b685710eb649c42c6424b84960982157c5710ade4a1a130c5710ae63af2125c24b1c0e0abca8284c704c10abe2f484390afa515415783dd0b1110e61258e07098a130425384190871092e12594d92a09092e2b8856f07e248b455d824b0faa00cc1248333096a499400e859f0fbe) (q (ReplayFast.packedGroup 6 0x2c2c584848316210c2e1858c6b189a20869d683d12ae50c2e34a876306164f1424183d118910c2e62383d125ed046e2ca865b243617142d891ad104242a47a0919d234e443461f91f50cf6048c22d87c32356046ca1d8e39061521fe430858f0b8e18243b185950b265674ae7824109d257441c6822d10fe29b41738c3b02c61aec34a955a90ff0e343b1871f0eaa2f5443f8695281a5114a2c9415274604e4a7f81ec90ff1d8c5e88bd50d2a29bc43f93b8ab9f218432d95d12096573cac8cbd905ce30f2825d59105ce412c61b5591ab222f42ae8caf105ce2c0aae7c71f0eaa0e34a9583d1077e576c1738bcf282a575c5e650d5a14e09c486a55938ec64f12ac8cbd909062f4a959d2f525654f162a0822f2989412e61c84831879411e143827b208d29b61498279050a412a2c7d3c514da163cae782e309e62a229e2ca6d0b1e21849e282e32bcd4f16536858f278a1d8c11682e3071a0f5453e83df2ae71fd443c8a6f8ec61a54ab94a6d8b1e2184aee858f10c2196c9e295cf2b4e5644532860f14ea182c2cb85950b8a171cabe806d14d229ac34a9593146a3b0c274844b14de29b4259843109464682ac9c695071a04fc1eb9593031155f6abe82a2ab231da41c093ad07a21fdc3fa888110f217342798a748b9b1a5cac8458f85f22184ad3860b2b9e09bcadf95c505da1734aea95d10cb630e4327848701de182c33185b10b8a163a2e6c2ed0b9a13cc62045cd90c2571432d82ed0b9a30e2410c5c50b8e45f22c7c76304de1a548d690a904ae1f143c5858f28d60df48c7842105511736243838701de218433185b10c9e17142e3863b2b821a5c3b191ad22fa42a402082590f8a1e2c2c7d46b0be611c42e6858f1041573eae795df2bc629c2aefc8612b9e4f14aef95a70cb608bcaf282e314fa29e4adc860f15120e349eb83d52bcf18ec54555e5845e196c3aa8a6b14c6299453495b50c1e29d4ad5838d10a24f5c40e934b14de18eca5e81c32bad4f16af08a1ca5ef08bc9e286950e824bdaaefd5cf10c2196caef95e505c656e453e55e5abc657841c09574abc70b8c54255e185c6287aaefc65b143a29c453495b52bba57363ba822d2b99577631d8a76ab9f0be4ae788612b4e56fcae895d510c256f432d95a90eaa0bb4aedcc33071a54ac1df83d7186a2db4aecc1b72baf0c3c1d955d585da3104619860f873e183aae9c3912b41573e17c88610cb656f4adf95c52b52573cae8c63b2b81573e11987672b9b150420195cb90ba57263fd93acab8f154c97355c585da30daae1c2ed187157061768c42ab7f0bb458155bd85da30f254fcaa309062a7aaddca9109062a529d5d3ab156956e653f8483150956de5228483147d56d65358a69090629c2ad9d4570dad56c665d8487198556be64b8487192956b6ad68cb7090e32faad6c48b092232c2ad5c76d0afd56a6245849118c9319e63584e918cd4cf699e810aab4f517cad195a585e60b9c53155a3a8be29341718a4ea8bf0bfc17c945eab430c3c0cb559f82f20deaaa4c3db2a9144162ba84912209567697a8f19085953169c294c4ab3746b414390a8aae30254ab84f2b8a8a4a1c1ed8f2aab3304fc0a08b96ab2f04fc0a08b6ea53708bc2bf88530f6604f4a9393590402040c0e9521da536100a836d21d25813f2e7198fcb20da42c2acace3921523f3c19a9068aa3f01549fd951f00e5564e3b187ab0f5e21e444295918e4a1d0436b506d866a0d24836486190c2076aac3c7670a7a4b02430d58710c153763d2810a90c3537443080972945563e2a283d7242156361c88362a9bb53740ed558b87220a82a6ed4dd2b0f561ca9c55898a4a1482a6ed4dd2b0f025c4305585861e4972ac1c30f2b03497410a837aaaff148428d81bd24b155f621684e9255555d61e69508a913150ca44553b8eea522696a91b490ff21e443f4fd58ee215da7e5ce331fa938de71b8fca8cd71dac3354c7f8a9e1482430c1db2aa616542c9866129f603dc2e385bf05520df41cb8c7f2aee10b408c840504720e641c882fb2a7a54ec1718cd9171621846644c7f86fa03dc08c823929122c4c6438b79085a101463f8399072232344308c4ea9130df4ab0842d080a0e641c894892afa0bbcaba557d85de2db46198861187555ee09e818caaf32c0c1778b12aaef0bec1718b2690eb1dc443a857eaaeb0e5c58155738a8e1caa43ec87d277155c607b92b4a85300cca14556f880a19823dcc7b9030d55b63b4909aaad71dd49954a43845a04f41e78a43031155a60988220aacf228c3fa55658eea426aab1c3cf242155861778c3caabf070c0dd84b8aabb00cc8fa805523fd556e0c591e50dad55662ca85930cc1555e0bc8378aaab010412d5553aa72554261fc041187d5546a6e94a2a3b3476408554bb8ba652ea9f5c22726a70f5c91e4d03908a1fd261fd3eb24ad028e01c80a303f7502412c41f9835e340c9a941dbaa1630fa0c6c1db03f207720c4c18d03f60622aa7c143253955360d6929c830708942a292872a92215442981030f5a1ecc0c1554b8402075aaa4c545250e48740ee5547852209dc82555418ede426aa9cc2fb2a714c7e60d95411855426e116931ea0cf0b8c65c4fcba1363f2c19a9066aa8b02bc071550b85f6542aaa1c1c3076d55062418c12aa170bcc1718bea9e3301a41364f0d9e1a) (ReplayFast.packedGroup 6 0x313c1e789792421323eb15811b191e576c643566d8d5e4182b35c9512c760e448fd566985ce2f3ab33c37706ea05d413653e986364fa2b32c1b72ca5598e429966190f21c8ab2fc6570eaa0c3cb2ed653076259660df82b8991f58ac64796478236576e32b864aa7a340041d180970c2e0454a7f82a306ca0ec2647c755191e0e34ac792f716f24f441e895d9189d524610d81188b131c1435d8588a91b086c08b54659892120c623529b8eaa1d6418d8c43ac8e0dea539c6590cae1d640bc837b04a2581c9df83ed25be4a3c206842101e60c7401580d7022925e62a18c6c86bb25dc4bc85ae839358ac08d95bd2be6596ca32835d039229ca531c38d275a1a5ca4841c98cb61f7c531865b14d603c41c688b5116e4a3c3a787592a12072451a96592ca22994a5e95fd06261a947ef817902e212d475241c9871a54241e781c914ca057cafe435dabe6596ca32965b071a1d64b1d965b2b7a08bcb15948d0cb6570c245876d02361d5494d82ed12a630ccaed8c43251e57f418986a502be0d7409c9526acb756fc50e5465ab7a569cb15811b28ca596c53941c98eda08bc2b295ab2a12549c42881c90f21596e32d839114ca597451a96592cb5597632d83cf2cb71f7ca955659877259445335299879e4a62a32c37d2b4e0e44a32929bab7a4a6cb2a962b291a196cae1848b02365944a9582ed2caf0ee461a56518cae1d540db93a30766093c15c831b2ca14a6eb15948d0cb64a6ab2ac2ed16d94a6e3b683cf2535594e32b875507660ed4128831705725946012928ea5371f7c94d564f861e0ddab26c5a70cc1592e0d683c3247d592695b92c0ac8f08541db5645827e56cab21c6950d36314ab20c04902a558fe2ee842cac7b025c153563b849a09441ba554baa96061ab1cd3ed0e0a0f2c422c88f0e4d1d264228748ac6f175430d5635a7a608823f6d33b079606b43f65633812e0aa2b18c1410d364d64a9386d9069a0584b16562f85de2db2b16c03323fe47d2b15c6632c53046cb12562785de30cab12c6230c8d4a66117813f257214fc9428201253133de32f8cf6ac471a6c800561382f2584c9df562180320094073561f8eba58760928154ac370e0454c51e5a3ca38b2b0cc69b0286030c7ab4a99845a2a62b0bc95712aa16bab0ac1410d3656cab09c68d06f55846b0393be953304f41e78a98ac1f01240aa560dab8e320ab05c31306e958263a78759073e1a8c37f560784a20fc434685aeac0b25cc4ba85aeac0725844b185aeac0325b44b785aeabff078c07355fd86260ddaafdc31326194ae6117813f25724a1239ec31b07651b76acb8b0502862b8a36cc6dd0e7a1b62afcc8b7116a16ba788c6bb0db539267248f10abe729d41768c40ab7b56f453855a58ece57caa2fc0c50fa921861df87050d2a1c9a305c39d2999046e08d88610cb6182c137945f2b465692afbc0fd044121fe3b6869b0a7621fa3efc5750fbd4b562a083d125aa48f2305c11b10c2196c30595a38b26182404a84f10b8e4ad421680f5082d182e43095a30236026430595f5872e0aa2a44c235079e5222af9c5410aed56d604a81149e4709c41428f22ab5314ec29e8c708fbf56a4ada458f84521f7a08dd5f30b1e046c430863b05c62caaaf9c58f0236218431d8b168fbf15e442980c50f661f7aaf8c0b1057157be173921117b1503692c85228b1f046c2c788610cb6193c30485c70c762fbc04b82a9085a0df41fd83912bd25034af782e3198a335c65e8ca1079a54baaf7cc431922322c63d8c710eda08bc07884830a763af25f7d5ef05c60bcc5f755ef98860b9c5ef4d4b9a961a6c67a55df98ea31ac62e8c81103f4c8440f934aabbb31249a58c4aa82b050409f8b7e82375774430858f2bbe046c32d9415208d577643086092bb94c1698281d6abbb577c27988610b1e577c2e3811b0cb650349ee852517da1a543b183d5045a559caee55e78d2a1a744d855df8236218432d95df2af6579caf6c2e3163e120c58e55e790c2046caef90470c1655ec2c7809705520df41ea9508abbf046c2c788610cb6577c30385c72bd2579aaf5c011003608e407355e9812e13bca8682a2abcf181c3ac874f0b8a1bfc1be95e5045e0b8c3b395d50a824b0442e87fb07aa0f7aaefc11b2bbe0b8c66a8cb72ae70f5411695732bb9579617182f317d1577e08d858f10c2577c171860b2bca15041178767012e0aa4960885d07221fec9d695dd1361579665d83d5071a4bdaaefcbed05c608bc3b395d50a824b0442e87fb2bbb0f541c6923cabab0bcc5f25385a70a4f92ae7c88110f21732ac9c6972b2555ee1718b24aa570e34a955445818a55ea823c2f305c62bca5f6c2f305c62fb208dc58f10c2196c823811b282b182c2e3940d812e55f208dd047023613cc86a53c587a2484286acbdd05ce3102790c28704e23c82823c11b0b1e218432d86090b8e411c04b842d05520a8c95584ef072231e458a8c89136231bc24195cca08f21842e385c50c12046c32d85930e9e193c3ac959d0ed25744825822d06162f2c5e98bdd17b22f4407886ff0a8e3af41be84ef07f62f54216816300da4caa7a0c763275a0f4471cc6972acd2bbe1c68383160921fe57785768617411c86a411b8b1e218432d86090b8e21fc1378097022a10b4abe82a905460df495584dd07220d9434a811b0616))) (q (ReplayFast.packedGroup 6 0x162267ec76314d2299ca5e854710c222643fd822d07bd162634a87630236193cae195c50ad6121c89d86ad0d06065c1768c3b0b1230d2647c16106ba4baca338b0f191e2c0c5344c8f96065712640c42b0229316e2cf85a50cc12c0e116876f27de151c1e88a630fea1d0443c924a86bb0e341ae47498ad64c8438387488f7306bc3dc435d82c258a41ae8b0318b6090408d87592cd632045b6890b05ce4a3c62b8b5a990305843ac93dd0a4a090408d813f0ede1f8c1de965f186a07241738bcf18af0e4462b4c5bac52046c51a813f0ede30f4352889f0a4a1f8c1de8b0d14ce0bb461a47e384461f8c1ef4c3d8cb2195c08d95f9187a0bb44a84a35acaa28d2625c54f0e7130f632c8657023657e49478b7585da254a581c16115de565c5818b6f0ede08b434d945909d22dd2581caef06ba0584b14811b187a2c0a624c20f0b0930f6111959727ba14942a7876f188629cc1ef8c4b0ff206bc6894b038446565cb14811b0ede310c1ef87f70ff21eb43da8187031208040eb81d30a9254b21aec38d0eaa046c0b096290cae1964581875918920d74b2a8b6d1216242451a82e7251e090462b8b5a86bb31243aa811b2c52195c32c8b030cb2195c0b0811b0eb230f4120897917de0d7462bd5fd043633f2624c755023658a432b8659160631245b682e707222d6a624c755023658a432b865916060e444bc8bee987b25e4587d5c114ed2c3632b8755062e5972581c1572b2e1ac4b21900f286e4fa4b0b83d106b929ce11683cf15320f7c10087f90f6a48fa4bcc13f045a0f5c2a5923d0fc71fdc3fc87ad0f6a552a0e4c95912b64a3a0b0d62b02360584589865b16162c4411a8b1516061d540e487e3162e2c2429d84830af6214440e9349269610bcae38b0e8fc708d43b6853d0af6214c42e88790ff62184583966515de4fbc58241c98cb62c2c0788b110eda238c472928f0eb22b8c942853f10aa217441e87fb03922c5c3f186a512f248441be83132bfa065c752815f161a12849e449798d4a2b8c3aa874f077a1ce45838c590ab11f8e5778b05079e46d20e4c76d250a214c43c88510fb614fc3aa864f0eb2563c430837d15de2c1c18b837506ee097c10a82e105560eda0b0c1c92c56046c0b08c8d0fc643524b3c38113611f8e3f18b7b0cb631e46448775045e31043aa95db1af215fc6378851103a4d249a5842f2c191f8e3f18c9112e625d494786571912431c6308967062e594c94894ff246d259e3ba89b107024a623f1c97312ea4a3c3ac8c890a8a0f5c3ba822f2582563c09f885510a60df41c087ad0f6626c43f1818d2bfa080405e820f04360614036811082c30724b15811b191e058464389672b21142621881b10e0e483c539850892cf30f44b38b772a52196c63a80f10ad625b44b7928f045a1d543a7875918d625e4b3286a51fbe1ce462e8c810a4a06c4990884d0f7a311e0af83912bf925e6635865b18ea25b44b7928f045a0e343b78657189a1a6c0a0945918fa3114640844b0a5e10c44bc8683273e1cdc9ad90f122aa441c1d38c5c92f3196c63a8c6b190210c42978657089630f481391a303d64b0c7da91752ca2118caef496792da25bc947822d071a1dbc4b38979189929ce25083091d4925e64b6896f251e1a9409f896d12de4a3c3ac8391062657f4752819702be128463e818723ee4f2a4b3c22d079e0f7c3fc87b5027a2a64521937d0402058c0368c81247e074c63e84ab0a4a02f4971815c82c3323c4bc81612c5208bc0e4811b2cca1db43ac966b14e61a9494783f112be259c4ad91d50a7620ec4b54a73acca196411c87550e9e1d6439c8fdf0a4a4b044288843188e16ac1898ea514e64acc1c895fd032e3122539c2390eb229cc1bd8c4982e212d2623c6590cb6195c947960312be256c990896a92cb4e641bb489f8eaa1d3c39c41618392323c4bc8aef2c52196c32b811b113e259434091d508960584b288c470e6e31241dc94649893315462d93cf18ad311e11795ab10a220749e88c332bba311a0b0c691047208bc07f952b236a484482587f70a4a09bc04b87ad1102045408c86d9271e085c0f88139030e06240b0962d210a12f483e4965991e25e4b14865b0eda08bc08d87550e9e2594b288fdf0e7214949608851103a4f446198c49188e120caee53d1acae0ee462a8c5b26fe315a4b2c1c9191e25e457796290236227c2d685ab0cb608e43aa87592a56412c30b8097022a046406b938f27a610b418e84fb09ba1a3a44fc6590cae1db411787550eba1d64b0b869b028251644b3928f113e0944acf896492cf0fc41f693bf12cd311625591d492f3323c6228978a6ff120c9a54c59862e4dfa622c11b0eb259ac622876d045e1d543a787592cbe4f4435283130e721a3c29284a12582156442a84ab107a4f2c62c90c716e94f46947890b218e256a62fd28f250a242a622c38d0eb21db4b1581db16f20e4486392b918be057cb274c4398862dc65b894869887196432b875527d2585c62183cf1215310e3aa875d0eb24a3c44f824f04a2310a4bcd62b15de046c4bc86590cae07243aa81572b2e59bc62293e90d66585c34d93d0988b2dc45b790c718892dc61e783b916e159beacb822f01fe46d43fb87f90f5a1f9c44087b5030e0624100816100da045405e81d316da2dbc173869b069e58b436c497996f2) (q (ReplayFast.packedGroup 6 0x1fa44cd8999251e1d3ca848381136259943528cad1fbe14246674b878cb6330c2418775045a266c4cc928f07a6150c062840310a61ecca2287d513622c346564973ac8e29ec0b0811b12e632345c383cd077635e490b8c9b2cca32a26bcd29923ed2e1e6bc838d045a1dbc08d83df0fee1fe43f987e70fe21fa45c39217247e26444c98fe5251d48fe44087e70f5a058408d81410d360d3c0c386d7058208043a083ad2ca232a27f2c5ad0b56196c65f874f1fca326c65486a51fbe14246664fe58cae4d6c58694ff272e326a5c3cd790cae196c0b0811b170a2e248fb824127ba4e7c292854f08962e1c218932117024a645868141069e055c1608fe49af32e0c90b8cb6991b05841798973023635e491f83cd05860eec64691f721ba4d6cb32824f12fa4a3a86ec98112fe4a3a646c38d25323234b288c92991b196cb328c8d194a2f8c1c8848321b94a665bf8b0d170148fe1c6853b242135e64b986570cb6058408d87552baa2e0c6bc83cd07763254b328ca29af30e349088527196a025c6bc95c6a42f15549ee497382c225cc3b7838d07a6485c9ee85250fc704fc3f15217871a1dbc61e8cb692e71dbc1c6897302c147de486890f251d472eb328caca36b083ca465107871a25e253dc16114f6312e17c95e094f729ec0b096472a7129ee0b082f921e2058486a95390cb6046c53f88bb11724a3c1c68c4b2bc646d453c8b0d14f60eec88351b5871a0f34883d52f14f9312e1c6822d0ede312c53c83cd07be1fe43da8a7d220e4bac51b51078a925112625c22d117222ec947865b14fe1d543a786a5161a29ec53e83bb07be1fe43f987f10fd214246258a82a1e30b8c0b050d585c60be4544506d89563a92825d5b714793b962b2921711ed35e690d81148dd714b40d786ea9a271d7415c80ad01e60884088815f26c133f62a192cc991f151483693a4991b18b415b4c618c5a4e4262fc48f14f925ce117853f12e604fc94292b905a2214c10087b303a930f61e9813f0a921f8a61dc1630d760e1cb0a4c33a8ae1b6a5e5c13f16bd25ce95c820112e52b8e18b91ca92e704fc94e495789062782446d5ab0d763b920b0c88d09f20582446c16112e62234571895696f70f3c9be495792ae058427995bc92af05844b9888d12ae2b8e32d8615012e04549c795e892af05844b9888d0c2a1d3c3ac965b045e255c57196090dfe519c3508b0f0ece14f4ae592c0960f01b40c24ae3911a0e640b04957987a25ca446c16109f222340b084f32b212236ae895a712e6058430986590cae046c3a78759111a1bfcb33868312ad23961738c32911b046c4b986570cb205844ab839506fa184c277888d02c6239411c92b3273e4a6c5718b0712e60584309865904724acc571822f0282061c3d687f705ce46d41dc8bce95c72f2c619965714da5592472cae3160e15d417388e495c730cc5b68775153125ce4b9816103b6025c30c897587320aa24b9d62b294522365ea82e7187520deae28a6886bb089c1e783de83931cdc3254161839213d40b041c9ac52072464490d52be6046c32b86592c0a25d44b9816106ba2dec41b81610236195c32c96052be643541ae8b7b12ea25cc446435d8eb20d743ef89b086bb1dd411a853f250a0f3c42992110f660df4b25930d063631820e4c1612c52046c1ae81c90eb2195c32c87df2c0107261ae81612c5207241be83dd15c61d643ef8c5e9907051c0d44c5f8cb2195c08d8759187a255c11e809302da59ac98681a9251e0c3c09c890b2a9a256a0e4c1612c520d740e48ae3829a08dc32c865702361d640b683930fbe06a461e809312ad07263b681c892df093414f495792ae16bc8fd895092af254c173892e8393046c3ac816d2cd60e4c3ef837718be4a3c187885d121607243fd83bd23691f7e1c995fa86bb0584b1486590cae046c1ae896d12de580462695bd2b22024c3ef888d16ed1f7e1c1876f0d36089c1e783df0fee220436c85e92be90d760b096290cb2195c08d835d0fbe519c4aa8c3312ae585c1738bcd111b024c11b875d0eb205b41cb837724c2397418e814b111a58d23efc38315c61a6cb1481610eb205b41cb83770fbe024c62bc61705511f7e32d8c3d0d061f7c89d4c438466122c2bf4ae3ac520d741c1865b023608d482593d707725944b348c3486bb0584b1486590cae046c3ac8ae306ba519cb0b8b6f047a024c29f8c4306fa05b498681a9063a3d2408a4c4396de563c9088c4318a52c4ea61855886bb0e0c2c4869b0cb2195c3ac816d072e0ddcb1d8b1306ba242c2d78c430d064482589c6b116fa0f3c8904ae395c630cc583c2e717992b8e1c188e506ba0b9c5b6435d8a7e0d72472cb5b179614fc1e795ee906f0e740a688368b1314f49e2435d8706558a0b0c35d2c562c4c32b81610236596c9ee95d10b12323c57145898482195c9cf93dd0a4a2c5447288e3251e1d543ac8c57044e1dbc5778b0502861a6c1e783df0fee1fe43f387b50696592c91f8309160e06ac1db435d86ba58ac646865b18f2046c4ba8973251e195c0b087592be643549ee8589191e2dea2c4c2410b12315c4d845898a4a08b41c083cf14e625e439d8c910a9e31bc641937d08621ec4421886a86bb0e340b0835d2c52162408d865727ba323e2aa864a8b1305841ae96290cb6046c647966525d6569c5878cfd0722) (ReplayFast.packedGroup 6 0x25e4570554985da08c494e8ae507ae2caaa5ec2ed133528fe51f83d715854a6e1068584a3d30bb44cc48d1919a233c9474875ac56484456c466b85da23a2209c397245a142433591c101aa037420f861105320a742ea85e90c9e594431186430cc24bac56b822f09f6104c43a964d05da265243ac87511a1104e740864d08264cfc015487590ea0bbc56f466b872e48b456e91c10722107c308829906fa17542f480bd0c9e1d64b2894bd0c4647a411595491992058c33596472c86061c74087ad25361fdc5cb929caa9305e49df96072a9147a68e085e90eb229e456496651d02584c66c86bb05de53aa335c6bb04561dac335810923d159a6106855f0b09599617788d094f3599453c441381f61934035c41300d5502e182940aa9d753ac523566585de2a5aa92c223027a5492b2fc491092a317e1768cb895bf317c5434a8b95160bbc56f4b218d762c8214ac2d90529597662c8ad2831b1ed40c654eb844e53aa564ca87146e29e43b98201827a2a641008ce295032a04564816305de291c54b876f15312a065438a3714f22a043b99458acaf332466ccac915012b5e66c8ad6ac9b125443a4cc985da3322a6ac76d045e47a435d810929a933661828cd899930c146644ad7ac9a2b5a564c2ef159146ee1768b2499ab0bb466a4b2985da2ca266cc2ed19a52b7656e91bb05da336256ed1bb15b95946b28830505de287ab2aca9706ba291ab29c2350afd594651682ed164d593eb2782ed274a326ab27ca95079e2912a75c3cf29d559361778a84ac8f0c14acc5643802e008c07054bd8e9e1d743aa8eef0eb2093c31680ad2a7a16bc18d94bd042a5522b1cc40900d558d61eb8972ab831d64a4883772b824a3ab16c24d0eb201240a9802100520074912928ea8470044a11562b95b22b842a28a48a45b025c9165617829207b22f8d0cd0b6e17c29c2c54527095856187949aa45306dc91483b2ac1b171432155ff8d4a0c4c1ad55f98eba04b4ab4529f8eba54f4af0929eabdf0904af6c0f7022d57a614b91d706f5578e1bb829706f5578605a953cab972ffc3f953c58b4616a4330529d8ede0f7a91fc3ed278948b691f85090eaa1d743ac95cb0cb618f48f781150112521c8fb80db01a60aa4151922d25564a72916c24d0eaa1d743ac91ef271e10b41f6840d09ba48b4015815706ca04daaeed5dd1762577e1df8b9cabbb563c1de8d1aab97188c9f48661262e090407b8115290e1d64ae5840509ce4f1423d9425271e12ac2168e81049a09441bd55d5a2c24436886832b2151574684190fb06664582ae5d23f09f557160958154ab87171c21655c180520c82a7dd1f7290e045412094fb09d2046471891b901ea10b4adbc5dd082d56461778cbaaaf752f41b282a2a78b0fbc9e2957781ee11eaabac485176955ce22a8872a1a73cfc852889121a553ae3b794eaaacb03d40354c8f835a323aa5ec755076654f25acd4bd16b1558e02a954d8066480212ac03323fe0952aa5ce5d2785552614c837aaa7b18b415e41118472036c088552d80420c82a83c20f2a0d54a607a817500d52d664d8838116b20bbc59454bd871a0e0c59882ef1631528e59d82ef1639524672e9224a91b09442d7831d2625522e1dc83cf07a22e92a43c20f292151660b18a98a8af0f3c1ae9445a6da077291fd23f2ae2188c33093e98baa177c15153d1978a0bbc5c453c987a2522a671c227079e0d749b681d29743563c449854319e92e5e5d08b97077a338a5d0c3cf07722e829e2c5a12c992f265e482ef274b0f3c1e88b8e97930f3c1e88bc8a73f18ac22751058eba43c605580a90441295e8828a5709062952284d0f10a12569a9c8c0ab2bfd142687881db0a1256d411e80950eaa1d743ac95710cb2046407a91ef271e4d8621684f1082d43c60b090f12a72058417182fb0a12024c11e90f10eb226544cb9360990705a4641802aa6fb08a4aa45361872e05b41bb81a90252046408a804927a543c628484f521e14b3635d9638a1e314249b090f1073a4b3294ed2bd085943c632d816121e24a74966837d05f229e453f9575090629f29b0d2990a114d5e0d18220a59b026462b41b5846e05341ce926f03e2023404081b3036a00ac1288358a53b0be45425299812648fe30b95f4961b077c0734a7b8c2e0a8a284c1610a1255dc2848161208e2c3453d8097245b185c6894b0d82c2142491686570cb629ec586957b2bda48fc11c939f170d48fe0b0865b2bda1db41718b1915ca2c741c19488961b196c53d811b0eaa1d743ac91ef012e2c32916c2e3165147de1069356a3970c3c92e8fe5842a0dda7efc25f05c135e614b93bf02f2581c1bd450982c20b8c2844d1387220aa2646c04901ce30f60108154970f48b484182c320ad2c3608a91b92af921ae34d900e8a1358ac53d81610a1233644358b8b19722c345c392eb2a792e1e1c6822d047214ec2bd921110aa0eec3d68cab26b606dc3168d12961b1424b158cb919b20584ab98cda92e70e342a1921090d71424b158cd902c232e439dc76f071a30f22bcc4830af1142632d8a7b02c2046cb23897313362664661928f1976142466a93dd242e14942a78b8d199e04fc1e980c5086206343d88843264221ac656873b161a259c61e450999762e1c5c68509079a0eec8e589b08a1308b432d8cc309061dd42bf88511086))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0a2e6c23506fa1db42ba80bd048628fcb35929d24221fdc3fc87f5167e1eb444087b510f21734add8a8e8b9b1734a928a4a947f0df42ba87551a2601b402180e10156441498883b502be28fc908909b15d128feaee8483147d230ea6e88c2a6a318fc11a9350a3bb4f5c9f783b91551230e1c8850923ba035406e81850cb2195c91687592d36021431f863d118657a445f88ab118a573446d48c3915222f446195cd11b157a6af4802b063a16bab4ed3b711915a6e28480d5030a196c32c86570aea104c91682a306ca0dac13380fd0c7a46f4b4ac3ed07d610b28dec24d01aa03743ae802b237a16bc0d98137095f12bc27d51dd8aea48b4121823506fa2a043b6857f10ba1fecb4a91dd00da010c070910502be4ec450c835d14414d46b3593d6a3bb5a549168509082606142ba82430cb61d543ac82a306ca0dac88280e1009618fc31e842d23ba4aac26e9350ad330aac1705695846a2a043b6857f10a220742ba922d04860df40c2865b0cae14243aa95f500da010c070921b0156441431f815f26224ec45138a1f14524d2c51255f58826344a0c2c18529bb104c622c0992be92b7e3b6857f2762215c10394dc830b2a04209922d0a121d64b2891c1045e2b7ca608c45030a502c1c3969501ba0354b2f8e5d23ae00ac1bb83192d2f0c1417693d7077232aab4ac3870eda02f41004185a982594411791c10aea1d743ac82a9054201b4021954b01aa02ac054965f048656ac110885502be0dbc3d6818502720d62622c41315be530491691c10a121d6462280dd01aa336453c96812d2652448eb837904d25a36311957b8c8216baa8bd3d707723cae8e38aa499b353043ac954a988b2b7c9169651045e2a043b68575082602f41218c4514f25a04a8b4c458eb23974a6091c11a2651d40368043005644140af876d071a3cac9d84adfa45a594411791c108261424b468adf2cbe0e44a0580d501ba0df43aa830505da4f5c4ca83b9195606dc9d183b32af602149b34adf8a125a34916965115021d541be839114f25a4c11791c10eda1d3cb4a83b9253a54ac90887f715be1494440966505de1ce455986410d22120c29493b9157e2b4466c8c4519ed5a563aa9695191e2a92b4ac755191e471ab49c58915155a361be8a81245a59443b680bd2d1a0e44a058201860a0bb41008b8aad1b48b405e8a8106fa5944117876d072229e4a8bcac923b30bbcb2a8a470ff204f454c83cf0f6a545a795c22f15be344c177806d148e2acc9dd85432c912a06209922d0a121d7454094bd1e56037406a91d9298205a404c968d24c20a9c00e889cad231d6472e930d01fa5a1eafc802aa3b314249168add0c7e2a041be922d15ba196c209860b13624b54119968f19ba4764b4552d58aea2b8455a93ab25a708d48ecc77525a93cae284922d15ba18fc916841315022b74305865b017a5a1c1be8f2b04664b4cb478b8d19ba1d9c2a291d926fb01b41544f2b9362196c2ba8a4915c21dd49d5937d06823caab43d22d08262a0456e860b1362196ca7582332d1e2e3466e928710ba1fec9f754eb8aea2b84b1582350eea4fbc3fc88592756100aa5ed4bd11ad2a0691694eb150226c491685092d0e5a2c56e84912b9a18fc66e568f8922122c69654898eea5222b45c2ed19752e361768b8cad0f2a044d88575245a142455a8add0cb64eacae6863f15c12a069168a8129d72ca45174a81950248b456e865b29d614249168add0c7e33743b3865b25a608bc20980bd0afe215c3d2810b00da344ab3bd38f085956c61df8caca9d70bb4ad851d9a3b2100a66ec2ed19b92a06117922d0a122b7432d8575082602f43ac88d711aa18fc5708a810552010cb3c954b154e4eac55a80d5077e15049948a489503142431f8ae10cb61dd411785750eaa0df454093ab156a1504201885d0ff60f7c1df8aa7191f0b549d14a8186fa2924ac78ae0910f1db451c8a8d191e2a6a209d677245a185c56e888728160e0cb3b8617110e48b42098509150253acb26c4f515ad53ae04c861723821d64a75830505da265472e816d2d1953ae11980990c2e470430885d50bd21d543a7864f0eb2188c14f8661049a33dc98686430d060c6c39c85252c9a2e5c908488d8eda2232540d6770c2e221ca05922d15ba184420996511502188c32192eb19920c141768b8b079e04f47f954d5860a0bb465c8b0319b53326a3a96409503185cb2886110baa17a456b94d51992188cb438660910f48b430b8add2cee29e41c1922d2cee185c56e8611082617542f48509150202648e08623053e19841268cf709e2026414f824d0eb2221c06e80d52921221e3b796570d761b6c44387fb14f25a2ca75568d81aa4cbc930568b86ba5a261778a36950348b430b8add0c2259dcb2896890c46190c97584e915015a2620986170c221754311866109f65a1e0cb96118cba1014b085685871a0bb41c18b18ad0704d425c5681ad020e041c18a2ead0326c41c68a20acff0534930567d829a0d8ab3bc413245a184430b91c12ced59ee115830505da0e3466d8b8b197232ac1eb854d26db1f549b6929cacf31d543ac8fe5861e3f941d956778eb258ec3118e812bfe190ab3ad107148d59ce2a68ab4ace30bb4ad6952aacdf05e427d44138c2e104a75ec7671d7959aeb3583d107ae28e2b35ca4b079e2a6ab23ca2f1492) (ReplayFast.packedGroup 6 0x18fc0be82d5266e4e8c0f181eb00b207740b88aa100da46dca0d958d16562ca4b428ac2965722ac45491d695d30bb45954ac385da2c745958b1f16360efc3d3417d8eaa062c443865b0a12040431f823b01aa0374209922d05aa18f499b93a30a4a078c0f5805903ba057c0b88aa100da46dca0d958d15862ba417690dd0ede0e3484d83b902f92ba6a5e91e923ad2b0e0af968115864b64aa08f4115d14b6646c88db23ad01663ae826700b20a8a8dec55125cd2b0e5538ae1077e55b2080c101245a2b0c8dd8a2a95871424443863f245a0404284818b27da035406e944523ae104c5618ce3110e195c32c87550eb2533464d82d50c7a4e8c94795c1237a57a414b805f2c264b628dec5090826062c06e80d5245a04049f68ac3288a221c31e91d70eaa0b549d195c10cb6196432b82a304ce0d9407e91bca99b0404284818b245a338c20980dd01aa4fb45619456a88b511446652d985da335c96c8cc6a8af2b6c5588a952d022c0aa22c2ed13214fb646793e985da264a64dc2ed19354ec69e593b909421a44752535181de03b465f4ce399aa2b6266cc04301c1062e44385090c7e062a451c13d28ad062e08088870316336491693b1082602f411882ed0ede5a149a88ce32a922b9458c8b2b163a1fd49d2854d0d2e228a671c6570cb6486c6718b7f97062e3c5818b7e99c702f43aa876f0e9e4fa42928585041a4e3c290957d19c601b45218c94a7d31dbc11893e9220e32829f4d3a529ea0d729a8cc9b2c9e2c945c48cd726a232da9d8c0bd171a5a2c5948cdd136208949d853d78f661fd49d6537d8a5e1d22671c54d0a6e33420c5c509031618fc4434aa185520dac15141dd8eba4414afb418ba45a3364b4088870cb6195c0808413017a14243aa874f0c9e486c9be93d703ba08b46718aa109d2161416a938f041a0ed4abe806d0316441c5204aa18eaa02f432b865b243607746718763045a193c29282d509d24e3c2af957d298601b40c58aa083bb28645188a25144236fcb35929d0a9a1fe43da814303b9062e3b185690d76058c0c587a90f5a4fb43fb93ad1519338e1168a4b15361dbcb35813d06ba338c3fc81ab035e1ed456a958903b94f5e5248ab5145e2b844d88223276304f41ed854d288a4eb29bed64f1456291454a8adb156236fc9a8d3ad027a1534a224cd98a12221c32b8413245a590ca3a8d1300860384012863d19b52d661df83d714752a865508cf31481221e080922d2c9a0404209922d0a12221c06e80d515ba470456b965125d63364561940b16b2535266cc8870e9e48b4080850915ae08ec2c2852525d6594456e8413151633647a08a78a64b121c6ab52d98d2e1d8c118838327de51fc9dc51dd85de29f28ecc38729a935e61a1902e99b3470406a80dd15870e4466c48878a1248b42098add110e35e4561940b2ca202f410050f5a7d25a32100c3870ede0802561c509245a104c56e8887158635e68e0964328ea344c02186230c82336e1c8958b04d216bc54fc313153d2b260aa8360910f48b456e888708262b24a0580bd2ca20c146498763070e0802649c2ed19b52b26b2880bd0eaa344c02180e1015a02ac1da967a910f48b42098add110e2b0e05e968114f259443b78ac9150336fc8ec48879a26010c07080af01521734a9995588b9b188c32141859586120c55b4101830a196c540876d082602f491685090b9a08cc5d08101110e324c06e80d5046e4c94a6082a900da5a4408580ef01da2622649c8870826061432d85cd174204041198a810eda02f42bf885710ba1e943fd8c9326fa042a649c65b01de03b45c2860b192e0e0c1ae48878826061432d85cd174204041198a810eda02f42bf88570f4a4df44434adfad0a2b7a443c2330216221c07780ed071a2c7a5d0c49109160bb46584101872e040256fc23305da4f5c9d28b7f2b1e328254ec23305da4f5c0be93ef077232ba0becc93077e3282080c0bd1502061432d85cd06fa08cc3b6857f10ae1e94443806d2d3602f454081850cb617341be82330eda15fc42b87a5110e01b42ba922d0486104c284875d05462a74133836b220a03f411081ab0c7e0404119876d0afe21743fd88510aca0bb4aa493d70f224e940be8ba116fd2a7605e8a81030a196c2e6837d04661db42bf88570f4a221c03695f4910f08cc0858adf01de03b458f45cd830a196c5408413245a14243aa87590b9a530454e863d05aa18fc15482a10132010c44380d52746524451f928f1156231c4628c8f871a54ba443c65b046a15d405e8755048651d4070910501560dbc1da8a3f153e5a04b1688871fe643d41989070953f05541ac4a9d88261734a66922d0a12104c54085cd153a037406a8a9f2d0214240c28a810eda48b431f8755191e2cfe11a92d9046a4f5c8ee8a9b15d30efc5464a9f99b20aa41f883ed115601b49df838d2d392a7620985cd030a2a049168509153a5a049a84a9d8aea090c11a80bd1a2601b4021967901c2441431f815f153a0e341ee8a19167e4ca45114a9da76228c4ac78a188b9b104c62285cc9187120c51245cda45a061432d88c30826142432b921b0c7e0b5431e865915021d543ac85cd01ba03549d18a3f2d36021454e88ab115257a254ec29700da0df4aa0815f02c60dec12895e907da35e44644a3f947e2a741df8ab6947f15d42418a9f077e)) (q (ReplayFast.packedGroup 6 0x260a3f3c65b13120f5c3368d13130a1e9e03680c30f4d1f763f4863d0cb60b5c1558433267232943ee8ca28f4318f417687a10cb6331465e87dd8186121c7cb47a1933e26741de8433195d0d2e2f89107069511c612782d6869748b4238966b2d0217c411180a30cb2195c46c88db15361dbc94e813d28b21fdc3fc8acd0fce1ed43d085af0d621a6c1a58b7b061241b456a47a1814618f428444718be2441c23844338cb2195c3aa874f086616ba238c509014618f42f882230306196432b922d11b2236c2d7838d0ede11c494e87f7107a22041c88313032e4ec456644718eaa1d3c1de8aa90867316418b83e7acd20eca183c65b0cc60afc32782d70cda18f4127915f1f2e420c8f085b7048a00e4a8791510f861f2c3e383e7014a1e843ee80c9060e10cc22e80f1071a48f48a387f907d6209494784710ce6505a2f8c0a3245a196c1a685f1110e1fac1004887890e5a2a3f5c05907ae3e5c061968a8be348b4051865b069a15ac10082230eb22a243b483d701e217c41be96812cf22a9c0d6870517fe223cb3993e48be348b4b23434f8cc60afc32782d70cda0aac8af908305c2097c2f8434d95820bb4661420199ba2b820eec94b277d060e051865b245a07741008183237648b4051865b03ba08040c18cd510ea0bb48838b88848f015c1234183a45a028c32d81dd0402060c5d08ade830708d44d88b29171a33742a2876707b604f41c088a3020e060a100c20115b228ac56d910714890806b408235040228645108a31144e4fbc3fc885911864a1a100d66b0eea0f7c3fc8859040254ac0c2834f20950806a7589b083bb080444391bb0402221c43a80a30cb607741a6875904564d441c682ed171232a465f83d7035a1c142b587ea910f028c0ee8201069a196c3b68235110e2ba41768ae516362c7c2a292310916100a443c1dd014608041a6865b071a0bb446a958f17022e141df888691ab2e3c6578cc5077a221e245952a90eb0bb466b420183ba028c32d922d0eb20d341008a2b150a2b6c5228aa3157a36fc1c68b59035a1c142b580f10fd748f41c895ca84030d340ee80a30cb648b43ac876d046a1fac50c8a1f144628c45138b5901e21c140d685450aca0804ac747eb8fd62d641c6952b2b1e412a3f5caa914960ef40c2952a869b0e44b3c41dd8146196c9168ce303ba2e3466e834d0fd65a3c94347eb85da48c4656434da45a338c5c68cdd0a8a47a4a5e85090cb6196432b80590eaa18f45d0968b0b5e030c62c855d1f7107769168ce3046a52f428480a30cb6196432b87550eb229245448ae115820f5c07881dd154e2b843828a49035a1dd41eb962b046a159443a8201a5820df45ff885083bb235431e93ab0b5e4ef4b2e40a380b248b428480a315ba59440ee87eb069a08ac8e0965f0402502c1c396972cbe1d540db93a30766093c18d83870eda05049ac806d21e908068e082d7049e08023f5c1dd245a594456e87eb23b2502a3f5c50900b21fac16b943d0c460af405885cd2ab216fca998d128fd7028c1afc7552bb1077628480a300b248b41af81dd069b2b5c11d93970aaa07ccaf082d683bb028c1af922d0e9e077453c96812ca201643aa822f0fd62acc1a68aa52a2e0ee4908852508ca11840fa873925763e421a6c509150e1d3c53c8add0ede0afc3aa864f036e4e8c1d982ab06120d340fa87390b8a4e621a6c22f0a4a4b0442a88510d3605043d687e711021f6c36c8189069a061c2db820711220b823f5d22d23ba48b428480a315ba0774b4087eb2ca229e4117848f2a2d1faeb28876f14f20afc1378755036e0ecc8ee8309091e08bcad5885511021f9cb18435fa45a028c56e965100b20774b4087eb15ae29e454586970ede4ac41af8ad1275a0f4438187f510f214c4393435f80b2028c9168add03ba5a043f58ad72562594453c8a8b06be477429a8f408fd75a4c53c435f85de2a0a0eed22d0a12470402c82d7049e0774100c7550eba1d3c1c895ff2d1a3a04931958a83bb028c916965115ba077456b823b0a12016431182d70eaa1d741c895d9057a578405882210b9a516c2df835b06de562a0eeca8b0eaa576410081dd154908063aa95d91516471c0eec38d077e4bda051c7eb245a594456e80a30a1201648e081dd06be502c1c3876f05da2e2c521810304011fae18280a283bb48b4b2880a315ba0c140ee8c928827152c96d434f8ec643da0eec2ed220e2e2a051d22d2ca2470456e80590a120afc137864f0ede07741af968114f2104cb2a8a47150e1fdc3f983cf0fce22043ed869b14e60d3c54c8a4315021b642a4820700da17a42db82a301463f7a209d22d0a1201648e081dd06be5a24b288a792d022b743b791dd0a9229ca1afc75907220b5cb1d96790c46190415e80130042336c54f8e8083bb48b4b288add15160d7c53c967503ba47721afd22d045a2b743b783912cf22d641af8a47150e2a941c6923d0fd6104a1afd22d15ba5a241c6922d072259e456e875906bd104e0d687050c9e1d6499d933906120b6c0cb83772cae057c2b486bb24050d7e8e3870516b208b43b7923d0fee1fcc3fa87ad0fd221e499d83090e4a0ddc348815f26c60d7a0eec2ef1e82153451b418b880a139a0bec6a506c10166a6e805882030f3c1dc8a3a80b3221c32d8413017a48b428487550316037406a81010476) (q (ReplayFast.packedGroup 6 0x616b448a46830708cc44340a38d2a14f4977405980b214240518183030a18fc1a7820115d22ca433587630cda18f499b8ec30a4a0aac1a588d10d2a1fac1e2872b11321fec118968527dd0aae32d87f701de15ac31f8ae90ec619ac32c86570eaa193c16b8471055616bc57187eb057a1c142748021096a562c189825f1d4a1a44391888f0fb6218c1708b2084030d3c0c180a3030a142431f865b0cae0bb499b8ec30a4a112c1af86b104020d3434a8f41192a325cad78c99086246721a6cca1197a3314668848708621a6c8ce42018306028c0c293370a4a3b0c1a782ed0a1218fc32d922d297a08041a6968b199e23441838cac86bf060c0c280a3266e149476185090c7a19b41a782ed0c7e08ec32d86590cae0164916875505ae11c41af838d0e8200942d5899f1312261415e941b090e1a54914913a8e830e343b7847105ae18fc11d86590cae1d543ae85af15c654f4af080210162435c2748d13044204e425a806d02be0624aa083130f5e3a9444286912772329c1df8cca86bf0bb4a5e8201069a5a2c66785af060e2b8c656434f8306028c0c285090c7e196c916834f144a28c44558a27266e3b0c2928a29060e2344511434f8306028c0c285090c7e08ec32d8059245a0d3c99b8ec30a4a0d7c3a081b711a207b400c802902b11d063a08f4115222a3c549830715191d063b7822d153630ec2748acc86bf060c0c280a30cb6195c761844b266e1494284863d069e0e3431f823b00b248b43aa82d708e20d7c947941b004a231c46d88c5119654f434a8431245244ca1afc2d7071a1dbc31f823b0cae1d543ae8ae3057a578405890d709d2088409c815f1c5a0e4418987ab0f5e0d6c43c88850d221b5c9dc87410e462b321a7c18301460614284863f0cb648b4a5e8201069a2ad499b8ec30a4a2b4c18388d1154d0c1e3b483bf26424b749f241858a12060c051865b0cb2195c31f863d030a0d3c57487f701de2ca43b1866b0eaa193c176823111ce2c94ad68b1d0b5e15042018851103a11bc2178431060e2c8a1a7c18504561424051863d0c7e060c32d86590cae0164916875505da56b41a78ce327da511443a876f071a16bc1af8c9b11a2290a1afccb715c60b5c65491e1077e45447cb929d08be1fd443c93e4869f061428480a30cb60bb4ad6863f069e228c51d967111a2267c1e8897c869f061428480a30cb60bb4ad6822b0c7a18fc33681830cb2195c02c922d0eaa1d6416b8471069e0e341af434fa97a0804b4585af0a822b8c65695b1252d061628480a30c7a18fc0c1865b0cb2195c9168755030a28945188a2b1156287c5178a27115215043b18235090616bc2018851103a4d249a5842f14520c1ea5284ab09f5061628480a30c7e196c91683072d02230c0c28adb152a2c0c558418590ba48b4051865b0a120c1c31f968111861dbc1168185069e234446a8a3f27de1a5c53187f50e8253a2468c509014618f40c186590cae01643aa81b7076611c418d85ae90bb48b4051865b0a12060c183863f2d02230c116863d00b21d5451b81b7076611c4a2b831b2b564a3c42e88db2b9222fa183c509014618f431f81830cb6196432b8059245a1d5416b847123c20c1c9d5838d148a2b6c55888d115c62a8c1df8391223211647bf4a45871a47843aa8185069e16bc57195e1147e4844292852b0a821484557434f918e120c46243078a1201640c1847105ae08b4051863d0c7e48b4137834f060e0e345224307845a196c3aa8adb157a234418383bf15c62a8a522c22d0c7a19b432c86570eb20d7ead588550f5a0d7ca9e80251a2616bc0368c4727750d3e28484710646196c32c86570eaa193ca5e8ce304020d345448ab50b5e1d9c078854115c63af42018aa707f621441df87db069d15e69a593070af11b4634b86d12759290e34b82ed275a0f4465487f50e0a53a251dc22b2b5621743fd838d1539228e051865b245a228a51bd68128ae1dbc59f48d5952a2a6c5488a8d151e0efca9748c399c64b544d848a399c65a3c10089b12b9a5a2a0c1c509030618fc0514887818633f23f3c2ed121d1b66176897c86970bb458c418386961f9c0c18b2905da2ba43b1888716322c741eb86d90d2e20962a695668db35a14aa446d1a8fe1b62219d47f2a69060e3f3834b0306028c32d86590cae0164284864f0eb218f45748b290ec61fdc2b580ef110e089433584330fd60f5c38281ad072258ec5ff85af111e2094afe87250da2057c901443388e210ca443c2ed15c920963f995488fef0bb458f47eb85da2c6a3f3c34b245a28bc51887630146196c51388a9143e22ac50c81830a1236fc1eb863d144a15343f38a2308662884b408e3927dd1f9e1eb87630eb206b49f28897111e2264a1387e90ff6057c99d83df06120df41bb47a1818633ca1a5d22d06961e843f38b8d071a0bb45bf47e79492292c51c96812cd64eb43b787a78fee573c3fa47a18696060c05180590a121e9c336863d05da243448787a08f4f142491680590146060c1a5866d115a22bc31e87a18cae0b5c219953d0026008466d45f1a4863e1c0818f28869717c488387a1069617c41c682ed0ede32849d2835d0fee1fe43d687b51486040ca9247a1869617c40c180a300b214243d387a08fbb223c39447a78446196c1c682ed07ae48f43f987e70fba261c3368d130f4e) (ReplayFast.packedGroup 6 0x5b41d14ca5857612ea650c61519371df433846e78b7e167431286e70c3532665ae82ef16d1325e1df8b60992752a4a19856090bb0fb442e4315817250f418a802a98ff35cc6bd853917892c8e6128c2f0a722d9a56cc53f15b128fe5918a3e9077149c41d4a8383d62a0a62ec70f18fd3166366961298ab00cc71747df8d8e1f7a571c71515c5311e38795c698171b34aab4b858bca3c620b9c173267d22861f788a0904f15ac4134b3fa46e52fa59ec73706c52b5618082ef17c921762ee85ae8fd72b541c58b3c838b1fac04a8c47038a21743a78737259213ec21086a5181619043aa8759170a0b5c2389237236a139c1f88b3f19ee47842904b85981618fc3f5808b00fe02540e2810d021e034c06d8b8506b248fc5144c47838a302c1b1835b0252094431f87eb011602540aa9249247e4f4a605c7eb038a142442ec42b10b9301623384611f0d2cf61c48b3c838b071431f83950a112f9e6328c6b091231b25f1cd19077a2eba5b9c9fb0946281250fca1f16e52e862df8646971b0b9c65c4b1b96362d425c2c0452c3d290e02e8aa4910b116c7d7450f8b7a0104a1f41c58fd6069c287808b0842290c120874f25d616142a78737110a01fc55287592b062e1407b847b2c3e071405b836106ce38c25c2d5592c4a46d494f82d696af3d9c22a8f6496a346c4262903a95c32b847af4b1b8986133c58d827520652a1658d8a851fad2c6e26184cf1fa1290e3f581a70eb22c6c52186a916a1290e58d850f236a48dc1be88850eaa1d3c3ac958306f60d44a1987390a4a2d5c5214b1b8fd601fc4428aa48b1b4c7c58d848f0b192dfe1738cc08a1f1fac087810d0086069c3a7850f0b0a4bac2a787372c3e07141b083672209143e1ca88850fd60434087807f08422a940d3966f0eb22d443aa874f06f60c4c287873896ab0e2c5aa4b7baafe52cc010925925592dde120923296cb10c4251902296af2c8c173830124222e2c1de8caa96470b9c1808cd28a1f1d645918b2509f6143cb414b5186a62c8a59fd26d2d060d62579cafd05de2bca595c30f25212ca637e9206964b4efc27d4b23ab3e13ea590c5b700aa28aa58fcaf1071a2f7258dcc110912302a220c0a708812c0e9939462946f005c51b4aeb874e4f32574d05f20a2130c82c4ae1a0fa11748404adf899212f47a24adb9e363c542678f008fd71fac08a4ad98a4e2d92568c5c72c492b0e8558fd3098e42ba3f5cac30c7e1faa561c7eb290e47dc32d85090c264e3c277842d15a256da549c2d915252a660b4929294db29b47908f0c8fd72214b14864115321aa49c796370fd52a66b148a9906c60d6c09480db01b2188c0aa95711586177c3304aa78b7242c254cd38f153109561428254953358a43208885154e48fc54c8ad90cbe1aa490c87ea95b32b0cb144aa78bbe2a9c37e861a95ab2be41c68c1495a73fd480084c31ff92b463ae8e45275d2a76a31932724ad1fae31194fb153a08f43f54ac986c6221c1ad4ac3a47e4e3c561823d15392b0e06d80d301b21d6451b91d706f60c4c188968d26261774a944ac186c60d941b04aa78bbe5672552c5df04d92a8e13a804128592a7e13a942c953b47dca438e31247e2a663118c5b0cc24f14740963e95270a046e44a919522133c262913e952344b4263912695132a247838f0909863c2a544ca89099e13147a24a899e7a131c79c4a85898a42b2517c273145d2a0e02495c495030054a4b4a6394c63cdc78982751e39298e531908905024102531c273051a42fa523ca47149342447e484c7212d291e22a8fcd099e4282522c2e317cd290e51f921114860bbc5ae83bd17c5290e60283bd16d128fe61582ef17d128ee51d830105ce265a51dc94905de24ca51bc02704a22b220e2c75d2c3e0d841b195f9061e0d9c0e24a318cba4854abb4a2f80a628ae01991ff04b528a61289686944f1a34b414a23a13e11ac8534885910a48b250fc3bd07a63152287c75d02f2143c9df48d58eba04bc25a48d1802e008c07348c3a062130c80b48a388ba222e2de8c3e910b1864442488782520552442c74f0eb20e7c4124875849a0a923fbc7f7173e0eec5bb485d8e9e1d64412c6a90dfd1fde1e983bd18b91fae21687af86be13ea3a0c3912c762d5a395c3912c7605e4aab95fd16a107160e282208c174a44b2c925c886710cc2308457228910ce8aa845522910f0e11a822d044e2baa1aec35d077e0f5c5cf435d9a460ef45e343078a6a0c1a1a7c705035a4c1439442ab812e0a7a0c2c1bd2621016602c84f5030a19b46228058837f0f44412835c830b48b456e8ad7037e0614155940b2cbe0e0c1a742aba45a01643ac83972c764704afd8e810c15080622e9130830b188c02c8759270609a433083972c763974986816d037e48b456e8ad7238214247958185040229e4545968d0d06026415587550eba1d3c11b92610e72052c44581e1243d06169168059037e3cac3ac938304d20e5cb1d8add15ae1db48e086230a1257ecb4685af15161714b3e8235030a2d649c2435f8bba55ba1a7c2332d2d06fe91680592382188c3ae8759072e4e0c0b6930d1cba0c6cb1d826906323a0433082a9011a00ac0df80f926ad0d3621993ee86971d7431682bd2bc202c411042e1860a324a155c185078606b4aa74201a45a2b5c56e8f2b0e0a29e41e282350145)))) (q (q (ReplayFast.packedGroup 6 0x205c40583fd1d2211f497591bd09d213cc6b286951ac511f607293af08fa3b3627484169d7715ac2b385690c8e192c97580e527ba13a42a78d4d284a196c23e4eb58b3a191a753c82b102d3a162b5856502123f348fa4819803a0552028c5c7031e014440c4c678ad61594334950f020e3f3240cc8191ced1f1e2b585650cd20a1c16687c7093920667078345103236342df8ea30b620a1c1668257105f1f0c3c383fd08423a4240cc1090b7e3a8c7078c550f9620bc2b585651d4d1f1e3e38256894f15a42b28c66855b129c1fe4051831e014415685971032118c2308e231b96130c76b8e2d27ee390e2678df89c5b010475a83fd2a46204ca398e4e9033389c3ff878707fa2062713d2570992388a40cc8191c5a384a40cc5b10ad6159440c8877100220ac80b484f8692315240cc4210992366a156c051031e165c2d882ad1032118c01d84c307ee1ffc3c3880907fa213c70f8e131c2e142c26e84b29033063c261818f00a20ab46d485970b2a16c42b585671c3e507470b84551c4e384c1fe880d0f0e20643ff843f00060fda713d3f7099e375a181c3fd099e130c71342ad80a2063c2cb859509860c0c7168455055a0d141a48e431bc739f4a0e8e84855b0ab432082bf1c5a115426185970b2a15ac2b294630f861f2c2678787105e0ff47138e5103d615842c18de31d7303fc753c6690939378e024856301c251d405480ab25420552156ce2d08aa130c2ca8ea70c920ab46f180e503d6133c7284de38986165c2ca8dc71b8240dc285802109710ab633184c30b2e15ac2b280ff093a20a441887870f9a0ff42678e270b6201041568323068a50ec6f14ea79c5a115402085b10ad6159475380ff0cd20a1c24e8831105e1f3443687fd0d3617e2753c4c30b2e3a9c6e08ec101ca3c242a984b89d4f130c2cb85951d4e371c285926d099e3692753d41d242a47540724e2d8cd238b2746c5670aca154c9758d3a8607118c0838302909f15ac2b38fd080a3063c02885bf109d390e6e38e431b4939466f7941d1be9390ea4a8dc09c4f371c6d293f71b79213e6cf884f0b62130c76d859705fa49b42678dfc85fb15ac2b385650a163b2422a88770ffe2004404882b087e126424b80a5014e03fc3318dcf1ca20b5407285530c9101460c78e270986390c1818e2d0b7e389c92b87ff0f0e201c3e6856b0ad20bf46fe8e8d00a2017c1ff8eb89d1b130c76d92570ffe2024746884f89923b8a17ec2fd109d3a362cd85990b2e15ac2b38045025649b4015850b013a10fc7644e4388c2390a713c5bf1c4d390e23184550b2a16fc6e78ee31d92507476d4e29815e00aa700c1e72b89374e0958fea9b43067c541418f9c86063c7008da11d4e118c23084551ba63b9c7668627283a131476f4da1884a109c6d08eeb08323a3475d88130b8e01543ce92bd009638a46e9828d005f04140174e538c4e40da721ce531c863f247754e539c863bac414878707fa3aec72984191d4d390e7f48da10ad61594721880d105a405e08484989c873fa46d08e531d4e15ac2b48e429fd3394c7538fe908523baa7f4cfe910521e1c7298ea707fa107475d43fd8ad615a41fe4fe99f9210ac7754fc98aca15ac7e44e539ca6495c7144e538ad615a42b287ff10021e1c41584970cd23bac20f842b1ca53f7e1fb88011fa720ac7e44439851610e27e8c0a5087d390e20d8e429f9319a424b4e8d8ad2109c20c8da127f63aea731c12b0055394e6d08e439d7601541ff48738f9a47d20c7c18f28423a9a0c7c56b0ad238a42de818f1b4221cc75d805507fe1e1c3ff887708c6118422a8dd31dce3b3402481eb015e0a147e448739c52063c6d0887302120c0a439ce29031e36844398e4300d20fb412680410b7a118c23084551ba63b9c766804903d602bca1292cf0056142c15f82d502523b7c7468e5315d6398a181c56b0aca0c0a0c7ce290ad615940c78dd308c6041c181d257100612620c7ce290b7a15ac2b2818f24ae38b4400882b09320bf41818c3e831f01142b1846108aa3b9c76681eb284a189c057921b0a26038407b810f031e58727e6c49d0f8f20b43e34e2d8ad6159471648738b7a09cc0298109145e22444398323057e0b3c2308dd328763b9a017c02f00e53f2601980e701c20afc07f92009f5f1dc42014f458b264bd279bc2352a753cae35086a719ed3c86361875e9e3b18dc98a4f1b8c52192a78cc0b92961181e30385fb0b5d3c5636086fe9e1b046c8e94f09802a523a783c0170046038a780cf0106920ccc7f44f019f920cd48324ebd8d121a143af4e5d8d8a1d7c34484e69c7312fc8484e2f898642aa716d2571006125a24fc49f100720b44014dc98cfe19f43af4dbf8e220eda6bdc7030a621c8a691cd6b077e3482689c6bf0d7a16ba67ec6392af5338e30c839f055133763be92af0d7a1a8437f4cdb87364bea66ac7810ce11c363bc870d0ebe1c3c90a4beb8cb61de411c92f294bb03dc978927e80f312c4291407780f2000403b4a4f949e2fac1768a5c99a717843af4a79a81629e2527c30505de293a668cb51230254da667c271050642da665c16d035133162e294790c89330e34084b296a32d448c44cc18a621a5493a4cbf8422085c06d94332c2e05449e94cad87a21da4a6393ac9957107c23f4ca98bfa18240744aafa5d62b3c2478aae994f) (q (ReplayFast.packedGroup 6 0xf2428583fd0856109423e842f0ad615a422380051d36365c75885b9006a01541ff88130f0e1f343ff83f708c6371ca918de31c9a212c70f4005831e000c1e4850b08fa111c02883fd08561094288802d07de159c2b185690cea126424b8813101e1e743c784a90986131c002800d023a048c6c68de71cb20424038807302f609f43008eef0b0213ea13ec26f04a210ac6c685af0c36127437e8e3504fa39a224ec61b04da13e4189944e8933130c74844978ad615a41ff8055098636321fecedb07fa109c2618ea287fb11f41fe842c88fb106420f8ea309863b6a1e4c02d0006063c2b585670ac615a42b28d311a9a357c2c184f309ea358c5a386950d36359467f92eb177204fc1e48d6109262b1407b81c508fe108420f8b771bfa0494b0743c9805a15a42b3818f0aca357c2798d630d2a359434c8d310a4a10bc001805108fa106420f8ea30c7e509423183c888fb15a42b3856b1a9a47cc05984518c4e1142222cacd0d2a2b2a18bc3ef0ad6158c2b48d2513aa34e45d484470d2a1a7469b8ceb1a2613dc59b813f062e33dc3af431783fe15a43478309062e1fb468a402d831e189c016844b08a202cc2b3856509d213bc20291f30ab234ec2ab8d7508fe35cc34d8493155e0714682443f816e11420b7c74703fe082439f91e6805f1d6423984e6805b13a40168449031e01440018627005e144c288850b099e130c6fa816f1db510f607b924882df0fbc2b18565087a371c23189db055a47bc32187351d1a3bbc3af85af08e605cc273820f02de4e340ab81c52472365a21ec1eb0092158407080f709e210140ab81c508fd0fe602c9206805b063c313802f0a16486c0168463088900be274802e8607004c61e402f8a16063c181802f07f200b2017c303031e0144001850b07fa189c1f78449005d0ff696184251db6131c6fe402f880a13bc0018051031e15ac2b385691d463a6c748842b0cea131c6c68de700aa0ffc409880f0f3a1e3c25481231cb2094415684e70436193423f80492c6e36e4137802e87f3189c1f7800300a215ac2b2844f243627ac6ab801309260fe455e8ea30856107c156950709cd0c0e28886270606142c20293be8607000c028844f00260fe475183ef0ad6158c2b289eb23de0ab62eb86c50b5d00b62b585651a52153c2758d2f0d2a34b2001c02d0005095e67b847908fe02bc07d802a814f189c2d7402d80a2063c95e938f28424fc40168419055a095c26384cd014d0ab66d28d7d1b7a36a4156884e814f106402892bd00264fc49c7856b0aca029c6338d851c2604141fe8499105a203212bc5691b02375c6f5828d020a547a053cc671b52387c71184591ca6385a001c0a7031e0c0c21e846308c210fc26785b30006095c05784c30c4e0afc23e941d1bc6394470f804903d60d1407080ff0f8d11f671186691d0a38b42108d9a887f000c12b86271b96111428590370026008405980b70ac612d426784e11b4a08840cd8e00887b063c00182570c4e10f4020803b0ad615946d48669092e20ac4008e270986507470f443d831e16cc2b585651fbd000e2d9856b0aca11547ef84550ad6159c2b28003087e3f4c40b42578b6610f46e084630076095c40183f6887b132415f80bd1c2e19a474284c3099e11f2181c18f0b6601442b1830308c6118422a83c9087a3b1424e85a50c4a188c26184a71d82133c39a8def0ebe137c92f44a78b4a130c76084cf1bde07ac541925f09da158224ec5630c8e192c3bc8e7d093a129c75e84c31d81129ea9184a71c951276323856b093a196c32c95232c060b0c725449d8c96191c3bc85e90ce110f62b183ef0c4e486c323864b0cb61de431080170092130c386843d283a3af471185af0bc238b221ec4cf1be90f262b18dc11b96189c323864b0ef21cbc6da843d079212743af8c611b5e129e1618160893b1a14222443d8ef2158c32c875f0bc21b2421e847f016640dc222c4c31b8d10f62b585690aca112c2a78d4e87930fbc93b85af1b5e008c12890371b5236c46e38041058e2baa181c051031e15ac2b48565094e0f242228499092e03fc33186472c4a18742d28627087a039418180c1174e4e245d4443d8ace15949758c471a750c0e2b585671b8210f440b880b060511162d9856b0ace20a44158787101220041fe83f710ee133c016800300761324261843f088a191c23e849d0c434b3c057921b17d6038a24ecdbd084235f223ecdc11d8a3b046c98da11bdd11162d286271d823aac9fb8dee8793063c028856b0ace159432586490c3a16943138663092e20a43c3880907fa10f42678eab1bde130c9fb8ec084af15ac2b28669020e1272053c0a71b72319c70740a7831e16cc05382bf1c1e39dc1a28669050e3a1412b882f1b19029e2f48051031e11f41e486470c961de405390f90ad6159c2b2921b188e3552053c6630ad6159407280ff093a20a441888090f9a548c72380a71d2a4b3c02180491b1a383c4278de6814f15ac2b380a70c4211121e4c56b0ace159430e86250c4e18a474a8e47014e111440b880b10560ff474883c91d7203921e4cd1d188e0f2268ec56b0ace15a42b28d5f080a35521e4c56b0aca39dc9d18ebb080a31d46ad83c91a393aee2b485651a4231f41e48d6a88fb01440c7856b0ace15a475d861d0b3a189431186270c523a5472380a7088a) (ReplayFast.packedGroup 6 0x1cfc35586a90d4635ac67b82fd0d86482469084a7111e22643f487fb075648f4184837d0712307c790837504d204aa253c7270a8e34ca17ec5690aca35ac4fb89f90ace357c69183d518fa0bf4a61449d8ad215944fb89f90ace357c2b1870f1e563c82175c02f05d6000a24ccc5127bd0bf61598d1324110bae27a85670ad213cc6b18b4b261e34dc5df8549027e0bac2a785851bf208349ae815c85d715a45df8b4b0d221d0c10281ff0e7e35c4037c3d708e900be175802f09d2159c2b284ef1ae900be2b2873f041207fc2b38747000600bc07c80fb05d613a420282fd01ee2b3c27880030e8e159c0ff82090e7e15945a786cf0d224efc3408a270d66065c1be83912ab601bc61242fd9402280c34885c90b8210b4278806d169e556c1c3837d071e341461286cd01224f0a175c02f05d60bf426f82eb005e0bf436087530ac6000c6e482172836147a17ec21b0ac61d7c20284e70a2e11e2175c4ef0eb200bc10d847709ce12b4001868107e203ec07c80f709d2196c32e865f00061d1c0ff82090e7e15949cd82fd09e20baa17ec65b0aca063c67b8a0b09262332175c69113b62ce42d7802b0b921704216806d0122556c1c78c10805f000c348874703fe082439f856505fa0bac274802f09e213bc202847b08fe0fbc22384490eb2276c59c8d43277e1a042d785c90b8210b4036955b06fa0e3c1c38c1119de0244aa5402f89de126427482eb05fa000c2b2840508f647cc23f802f0b3616b450586b309260714466402f800612740178681014d12763878003042a138439b851e8933000c277840523e6516a24bc20f03d911f62cd85ad0d5911d62a58c51082510462e086ac85fb197c208847e85d7159c2b284e909de10148f9847f199a35cc17580591849029e1f785c5014d063e2e2800280e306f40154005842e11d429140038ad6159c2b48565000a01c40018d5f1aaa33340c784dd08f2196c1778d72831f0014038856b0ace15940018d550ad2357c68e816f88f211ec3ac80518436139a001c0050006063c0b7805108fa11e423d8755042e148a028c16f000a0bf423c800502de0bf4abb83f100e201442b2865b092e12ac67b8a0b119a124c4ed44978ad2159424b8d6685fb000c0c7841f083210847518d9f0b72132417e8ee2892f15a42b29577158e124c69944458e1e148a174c47908f61d5459942578a3614743aa8d0c82df01c40c7856b0ad215946a7816f1ab61a542778d5883ab070c98d416f80e2000c00285650ad6311c5da85691a9e13c42b485650ad6353c5a1813f09de0ba46ac407189e613a4001818f0ace15a427a80711ac62d1c34a8d6525d62ee409f82e880e313a4002818f0ad205bc038825682df1dec0ea4071800a01c40b783fd07ff3a542308ec487fb115422b8e9e82df0014001805107fd01c627a84e9000a000c028818f00e2153c0b783fd07ff46e42128dcf08b23b221fec00500060144751841f08f209f632d85cc84af34dc34a8d3883ab153c94d8c5c82df1184261846308aa133c7628dc11bde2a0c760412b8e261c5c2d7411d8cb61f4a002c11d09d20012026d5911a8d00160028003031e04ac771804d09923a8a026c005000604ac7718051031e4af4266804d1bf904ae212805107de04740958005031e05bc12b827d0ad6159469485671a7611244ed811d000a0fbc028818f0ac613742568519095633dc0ea84c908fe37e46e5821101ee48e49c68d9a84af15ac2b28d290ace34ec4ed827d09ba12b4255825703aa13240248df884fb130c2648ed682df063c02883ef000a0474095856b0aca34a42b38d3b088e3a7c2b289db055a159c69d85631cee1c846a2870f23de35042b282ef196d04ae08e8005031e158c2b2812b08c211940b780af084a5094a59827d09ba137c28b91ef114203dc56b427d897e3a6a0b7c4251b7104ae2128005031e3a7c2318dcb0986063c002811d00a23b5c09580491c8504ae313921b284a0fbc2b284dd095a12ac12b9523049a264472782d91c7d047600283ef000601440c785670ad215941fe811d1a66357c4fb844708920ffc0b78425088a09f46fc8e9f1dae118c25b85190256372ca91804900564dd47278e5f0ad215943218dbf1a420e9c74444458aca15a423084650a92151c25f8db9177635ac74d952326b612dc7238e771a420e9c72c416f80060144771846108ca3a8c95f8dce823b0014001818f0ad213cc27a811d1a6e2cdc1c683ff02dd047627a84f3000a0ff40018051031e159c2b4811d0f021dec1ff8497088a358a24bc5690d2a0ba45a64445888e190a08ec0050b0a08ec96484f509e6000c0c7856907fe11145658bbf092615246b68ee30c2e0472222c5670ad21a541748b4707922d321ffc4cd03aa109477143fd800a063c2b585670ad215946a68d4f062e354434a8d530ef60f263878738862f15a42b2856b09e6353a174c38d02dd09f626184251d3d075626784cd1d3d05be3a381ff04121cfc619402d81ee11fa002c02d000601440c783c900e2001428583fd0c2e184c23e807124fe15a42b2816f198e2b1c1748c1e82df142c28885250ad2160427a854f0aa2111418b811d0d2a308c5a6806f071e05ba08ec20503fe08242b48bbf1696308409f80c303aa01bc97440718ad615a42b28d4f09e6153c6a886951aa500160c780510006))) (q (ReplayFast.packedGroup 6 0x974a0480c68c4316fc321861d8b3a165430d45e18b42166430d45b38b46166c30d45638b52166c32145198b4e1664321451782e255a41f2c6c306ed04861888372819b1dbc0b191e51e2100de9af81ec801f00dc0e580cc8003389400784bb0b6e217c00086691da5047e2478c74801f047c2128ea08003003c08f8ea128623b1c09082490be621a443787870f9a09648fa80011b3a107475b885b08d63b4a08fc00f023e0f94769411f823e36742de8121050a30fa1f2c56f0ae6115428b411f8b7a010400781210ade15cc08f885f04b21f2c40283f72446546208fc4231d6e16f402081211da60f9407f85191d8e115423583f7187e201c400826f050609c43e6882b1ce63904a31849b0bb6198c1b29219023d1466a18800e87cb15cc007856f07ca145e9118ec687cb3b4c2118eb7001e010c2de80410242115423583f7187e1ffc403826f0f0e1f3420094631c82017404d82831ce606741b285171bf5003e6e685191b3a003c2b18ea0823f3ba41998e60801f14646ce800f0852217a007c5b30a3236742f08ea1001e16ec9f98ee8801f373405285191b3a1784750841d1d6e0f9401c8121048a09643e5861d023e003c02b813b085212ea30ec4290f11178628c8d9d0ac637322d9d4cb1d8d158e2b18ee929b23b64262842b0f11158e26784c32a0237ea28ccdcd00720484142810329963b1c05285190ac6032228cc5190f31158e22c8ed28a3315c42b9805300aa349a28bc3311cc104861668e8a823f048408f8e6129ce3b62289c7371f3514462478fae89ef1da41c187a7247913ae3b394c489c3171ca0744a9837a04da24ec5b7051a47d49a194a087ff2bf45b4813d17f90eae0dc823b0aa207c218bc531110508269ce81b7249a07c402494e0840b08e406d81f283ff3bcc77f83331de1063e9478670805f08a496b40038ad6000c0178567031e15a42748d4c80df32fc924400384120c5c0c7802f000601bc975930f03720eac3a585210d5a165490d92b080df08240c7802f000601bc3bd870f0b0a083428f868109d22dea037c18f005e000c34887430ad608140ff873f0ad201ba18bc18f005e13ac18b4209831e00bc00186910e8615ac10281ff0e7e15a42a8854f00df13a427a8d53176601bc5a0418f8aca15ac017818f176a08240014071838201c21fec0431c5108262b485650ad6353c348874703fe082439f84ef09e235642548b42831f15ac2b2802f0ace35541fe85531ab614940c785691a9e000c34887470e861cfc2778d5918321c8c44a88810dae0df40cb43fd87fa063c8dc800307fa4aec0fa43fd800600bc2b585670aca35541d581b9031e27b44f585691a9e158c1fe8d29088e1b240f98239157a124c6ab84ef251e09f4a5686ac87fb000c017856b0ace15946aa83ab0372063c2b58565005e27b44f585671aaa000c69483fd088e167490d83fe888f04ac053852084fb1df43bc86ac805f000c01786ed04fa111c3bc9418888f000c01786ed088e1274399878284af095c27d449d893a00bc0018d110b8a1cc4a074447893a00bc00187810ef6160468884472c191276270802f093a159c2b285691abe0df43a7874d080a01445138196893b1274017874f00061a443a3856703fe082439f85690aca13846af840509e211fc5a780f72ab6042456744e1893a00bc3bd86cf04fa5064001449d805e12742b385690aca357c3bf8d62893b13a401780030ace15943768d7484fb00bc3a7874d00061a44341868104fa12743bf877b04ae1d343a3856703fe1cfc2b48d651ac61384a49837d261a1442270c5670ad20f5c1df8bb9239a347a253c72726624a7224ec56504fa159c017874d0e9e000c340856904ae357a13ec4a7093a00bc3a5874f00061a0413e93d51d66147c106821708fe07fc39f85690aca1cc420292df1ad62eec6908ac70a921e82253c49d005e1d2c3a780030d0209f428f821708fe15a42b284051a651276017874b0e9e000c340849d0b2e1e043bd940e84fb00bc00187330e8607fc39f85690aca09f42708561094e1bb43c144a79ad61a443be8d690d622b8c69184a711321fec94e838d0fbe2d22270c581005d127623c80050fa50bf66b784931a7109f601780030d021d3c3a68257880a0146028847e805f159c2b4802f04ae1274975827d17720bf42a792c91482124c5de865b09ed09f6017827d04ae000c34884f70eaa13842c2820d047e144c940851f0d024964013818f19ed144e3a3856703fe082439f85690a2259145a345118ace15a41c68b4689ef00bc12b856909c21614964821108fe107c338965689c3127439b8002895304fc1c695b2893b000c13e86cf031e1ab433e867f0ac6127432d875e893b516c00142fd8ad22ea212bc27d0d9e000c12b82fc875719fc3408eb285fb158ca2d865b1b92506212bc02f00061cdc2b385650ad2357c38789f713f2158c12b84471a660bf45dd85491d1212749ea83aa893b3a242b385650ad2357c38784b70a320ecc1d5c3bd1a410bf638785c503724754340935d0b5e33dc0f8821119a611fa12bd57f0d02095a175c1c30e360eca13ec2eb0aca00bc2b4827d169213e46dd427d805e0bac6dd85650ad2000c13e849d1ad509f638f82eb005e000c6dd82fd031e1ad413e85631b910bf62b4856513ee27e42b38d5f0d221d0c2b1820503fe) (q (ReplayFast.packedGroup 6 0x352c2d580290b32006426184c509ea13a44fe84a3140e34e476186ad02aa40ba6a5c5ab004a0fac00c83f1142636ec4f18d4b142e4bac4938dbf11ae038424980c31f6e3e8ca0d8dc189863ef26dfcd4b142e34e450389e314260fb41f783f12aee27c42428431232e36f625184e913f936ee50980250032278c28c877b1a724bac9648a07124e038446b852f0186124c7dc4db987de0fc49f34db5845e549a6cdc05908f1163e1e9858e9ae30fb41f78d7091ef1db447b48ab9b3622aa6d8c2ef11d135661f683f10d7635626d7c30f06b136a61c5958e9a670fb41f886bb1a6536964c982f1119d36862b4856713e934de1f783f11a6d367e1e592a49b3b0fb41f893bf13cd34c61f683f11a61366e6a788f29b2f4d2c4cd4d9383aa27426c6c3ed07e24efc4c54d8587da0fc49df893e9b030fb41f886bb1a4d19ae33588aa9afb4efc4fa4d758a5615044ec4d639ac627726b9c7750ed2284233dc99305de2832091c67b024535c607b84809adf351c3214d6d87ae4f5c9b24d6b85e2224c2488d4713c135a6014801f004a006438b4d678862478a3ebc227035e075a1d3c37d251a0c3443d43758b7a5552186c6c306e9048e09183a7061a1f5c9204d65836e0eba6b1ca110a6a280a6b0c49104664cf24d3c9a712f931760ea855e98a3317462849a781da03c445f8d4f134d1e9e187837506e61d4c3d34d5f8b7a09626adc653130924ee2a880e08ba7494449d444389fe110a123c5d3048d35669df89fe82ff16ac2cc85a70b420fb41f8815f02fe139c47a4d55847200a401285a700324d6c9d482b902da036c0ac90ca9aa714a440f4d51804a169c9ad81b7040a0ae26a7c3ed07de55da222c3ef07e211122bcc52f0af135361f684789a971c7c28c4d4787da0fbc6664d258a4a33ca68fcd1f1a4a24aa6a1c097085934e62a78d229097212c4244d3791f207544764d33a77e27e2698d3bf119134be6978a0f0ee2284a697c76b0eda2832696c3ef13e6282450893cf13c934966928a109a4f4efc48d4d258a5a2822691c3ef07e252da690c491090e27b268fcd1f0a7215145014d1f923e14ac48e4d1d8a9614f448f4d159f82040c7a34d11a66e0382686c30f06b515462a88cc68bc30fac1f6842d09f2178267fc3eb07e244a489e84c32285339e10a820f03e122ce45982ff05ce22ea459c8b305da24ca66dc6130859333e1f683ef0cb61202666c65b08f11f9e99b93dd0fce22ba663c1b925012dd62a3852f141122de5ba88b705c622ea5bac2f916e932fe975851898fb1d542404c67a4ba1c441aa873898c308dc0a681f098bf0c3c1f248458e064a0c3b18695108621120d9c1b3029207c2252c6bb071a4f2c25286d69827304c6084c5d87ae203a628c80f2916339a61fc3bf014530f689d90a9066e4582619d097225a0cf480d4b2396460d144244b2396463f5c1978fc296470cb41a3906e95b32b645914c218e6a1cbc3af4ba9975229525f4ca5b05da2fa260fc1ed036e51a2609cb632b1e305a5dfc30f07452ef60d38a82977745f481784c5234d2b161df93e495072a0caa38ac497732bac56a845d15a72ee41388ad297733dd41438f588cff3c0433f4bb597fa0bbc5f04bb38c4618943af4ba985da2f925c6d58f146522c645882ed12612dee87895f696ef29441768be096d3164ca2e4a9796d22a5a5a4c30116912d0e2e286810d692a5e5a18a9696d30c041828a5096a71a0413e4aedab322bb40a18b30945b28b457e4b4fa6be08e4110811701a2475a5a6cbd916b6563c5ef4b4b850e38ca2cac595288d16261c08588945b0bfc5164b4994360c1457e4b478d421a9c2d74b459a16124454b4b4385fe2ff25a0cc5f15652cde231803b07ed2cd6a8e93432a1d0676022819c96671b0c1bd419d833a0562581c77d031d06160c2855c814b02940644aeb95d6410c13d909495d70a1c13890c895ab2b54143827121a12b5684f827b20892b4e13d8f6a950f0c041738a86959f0bfc1738a7c950f0bfc5434acd81ee03cc22740078b6a001a565d13908c63e32563cf5d08c641d2562ca83207e09ec83c4aaf8a12192c3bc8670954f2f4417f8a6895070a1c6674a4182920382500c0d5060527de3a687590ce10bde287925705ee2c0a4f5c7372c19275632d95b691e303dc08e48ef8d9a567a33fc67f212d142e2858a26919b101401648a1a68a543a42fd4610f95213e28584b890970ccc1a283491fcd21264248331068643fa424d00f06563fc2418d169099e4522417c71b2bad20b63618cda905306b41e581d883f314e40fc41dd83ba065a411c5950b4a1ad240bc28d2ab9203ea4593fc901b15c49a6480b8a92592a283c5970c8511be2e2864683fb10c438381b12642141c42481fd104611ba401c23903e11fb60228e628fbf123c9de47c78f8e2d4c59c848516851f1e5a28b348f4f08541d947a18a5210c428347998d8e0de41bd83130745141e20193710a0d060e24881828ecb1d949f2478f9bb21644715477f8b2651223a3c50d09651d0e5488ad28e7f579c6a54721944e4efa38bc8f111de00aa389c71324764272389c45908c64232386c75914860de2362c5a90b36192a100c2011f023e1c22a8f848403080489284592245080623182008d832b545c68c1288fb11f41ad467f9e02440c198901a8cbb16d455340c78072) (ReplayFast.packedGroup 6 0x1a5424c4183835a1db41148183270a236a051c41313ba279411480a282ff104c0bf8d230a4a081c1d687b7071e0be23dbc0bd044e0ef41c5936c875b081c17c817f1a46149422281ab1a72104c3db80bd0ede0ef401783ad128d1ede17c817f071f48dc222420785f205fc6918525088a085c1f891d51a72104c48f8917071e081c48383ad812e47da1c7c3ed07de120c23d8918840f1db42bb885511021db46c081ab0ca2237c11783ad071e081c36b95270d22131c4fe4651842e4be21d6c3ed07e2482c69342f9875a0fc40bf91d5115e0be4182892285f30be431f890a875b0eb446282f9060a257c31f89e08a230fb41f7848b08f6274a1d6c17f088a085c69c83ed07de0eb423d83c79a42233c24188c6875b104c3b7817f1a46149422281ab1a7216ac2cc85a70b42089c1de83ad0272487446782f9060a580431f8a0c875b0ef4012817f00320fc48ea80e11a46149422281ab1a7216ac1d683c7119e48441be941b06c50f1e1f583f1018649ea1d6c4130b56166435983ad135a060c45f43ad87065224b0c88ce85bb13a44eb423f87d60fbc1f8917322fe10c425189e683fb0fac1f783f122e6467c262902482ff0f1c0fe877b07da0fbc975817f0b0a4b24108823f08f60b741d68919115e14bc218848723310eb61de8537082616ac2cc85a70b42249c0eb88f51b7223ca0ebc76f03ad0b76209876f0052007c0128019122e1c5c29983bd03af0e343f1417f83fa4bac1e384130a4a05fc48b898507da0fc41de82dd105105fe288852503fa4bac1e3817f132e243c6a38989264221343db945f0c7e254a0bfc5110a4a07f497583c7082605fc4918d811a8e246432a876f0e9105fe288852503fa0f1c0d8856708261dbc11383bd0ca2351c49382dd13ce4c8432a80f1109a1d243de87b70ff61ae40eb929d09ea05fa16ec76f03621c1c2b386bb110621343f887ef10ce0b741d6492787da0fc49df46518ede0fb41f791c12aee27bc32a87490d7613a44fd451188261dac29281fd25d60f1c383856707da0fbc1f88511122e360432888670e921fc448c888302de246a328c3ed07de193c3288479123121667d18dc11f6d14a63b583ed07e2356c43385138d7620a2288c6632382144433191be8a230fb41f795770a4a0f1c28880bd0faa1ec4421932111063672288c1fd0482104c3b583c70ada0fbc1f695770cc614942d385a105de46d459f8c2113121ae43288748878f27c40fe863f12d6351c4f483ed07de4bac48e83c713b258842a480c50a263eb41f583f11f22130c7cc41fd8a5207f4288863f12d51d96172898e8a230b8c4c741fd8a5207f429392a710a2210c3b293211a8e14423b2c41307da0fc449345118a22104a0fec52913ba104c3b78d4713da07f432a89928ca70fac1f68d428a53104c1f683f10eca266c20983ed07e214a45068a0510764efc4fd4529940e369438385671a5e104c294848f0aee216450788670ca620ec6c64a0f8d7636341788d30940f263c17888ca939f120c6a947659a9e1d944e78a070ca219544cb4a079a5e07f44f8ca0505de263a4f1c3ed07e21aec6be49cf88260fb41f8899b93ba2764493c83b10534efc4eb41fd905214a424181fc9053104c699937c8ecb104c4f689e90a2320ec6ce441387de104c50789e30a7652f428888291426123c7ea885110a6210c43c89f1139e266c3b2892693e320a428c83f107de07545038413141e278c4148a13091e14ec7ea8851103a1444a5e8d670ae635c407b81c51aa9266e2098a0f13c620a4509848f0a763f5442888430a2252f41f783bf124f285c6238a072642353c4f848298a2252f42098a0f13c614ec1f683ef07e249fc4f884831052281c0ea91d5139e285c3b395a510a621e456248298826283c4f183ed297a49fc4f884830a764a9c428881d1b2d1446a5e89e30826283c1f683ef1a961564503851124fe4f3c4f84511924e352c50381af133620a42098a0f045252f44f1853b142634bc2478511112621440a1881d136207146b88d679b2e27c26a5c99b1052249c2098a0f13c614ec1f783f103aa11140d58d4b1a5e49e40174d4b939e266c2098a0f124e08a4a5e89e30a760fb493f89f1090649e4994499b93c620a42d385990b56168449380c52c0a18fc50982ef133520a62098a0f124e08a4a5e89e30a760fb41f783f1142e1584ac3851910a2214c93f88430f6627c46b38a0703aa4a044e7820d042e20a405e811696cb0fbc1f885232952146a4fec3eb07e245dc26791a6927740bc26190128827104c4f148d787da0fbc1f89023205211ac80e44139a96351c4f885ab0b320fbc1f888d727ba24ec27489fd082615449758a070d5a10c425191972342118c47fc4cf1f6207ac81144139a9613a44fe84f511fe351c4f8802900320fbc1f8892702aa04fc2098d3916ca281a209cd4b09ea23fc493822311ae4f741f783f1142e157c0ea89cf079606b4209493b87de0fc449d8a0703aa34e42a889cf142e249c1e581ad044e104a3ddc4ed02a9104e6a58d4713e2266c078856b09ea13a447f89fd0f76104a49dcd4b1a8e27c41f583ef07e210c46de917091af352c6a389f111ae121c012801907de0fc46df8dbb232e10c422e8a0712763eda6dfcd4b1a8e27c446b8487004a0fac00c83ef22de10c45038551124e03840618fa29b77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c2ab40c388261db42bb88570f4a232c3b2896b01de08cc05189c5040e16ac2cc802507d60064122891d01c2030c0858fa70c7e01b426186ad1a2909164f181b718c20912327c0a3138a104c2d585990c9e187c356855714121a548d5464f8826278c1f583ed0ab2247404a842d22f217a4261928a8c3f1c444f195d9048b09144d545ed88620fb41f8841313c61db42bb88551102140c10383eb0c3e232c04a91a5085a15642f486170bda1b6a30fc43105da263a281c3ed07e22c921d6ca03086227b2103c0a307de0fc410389cd03aa0eb44938b72875b104c10380a3139a0fc41f781d5140a14bc1d685030c3e0fac327917f29c6460a327c413040e028c4e683ad0c3e06dc2d585990aea1accac286ac8c3f1a5434d8a15135e1c44aec457587de0fc48d08455234d140e65f83ad840e0fc41f780a3139a0754502852f0826248c0d783ad141a15d44f7843109d22dcc4fd8503108e20f427a93cb11f915d610383f107de028c4e681d51a9e248c01283eb00320fbc1f880e111a6030c2ba8b731f4a3ec422a8fb68aeb0fb41f783f102dd0eb610383f107de028c4e681d5140a248c0d7852f082600941f580190aea1db4942855910a220744cb937f13de353c07088d3075a030c7d384c51ad517b6209837d07060e2c43d893502da59fa2f5c45d22f911d61f583f110b10e3e1c7854708ea24aa280c5990b562cac35943ad87d60fbc1f8919f22fe11747df431789ea0552103c413040e1aec1778d8c840f0fbc1f8820703aa0c5a122c38310fd081e209876b040e1464051867b091e12642bb885511020bbc42885650e3e0f841f783f1048a1b5436b85ed0cca17ac1ee8863075a458c8aa85010cf2187c4538708875b16ac1f783f1283645648b28501131d091620982070a320bbc34d82450ab20eb40db958512f90916209876b040e146417d867b091e12642bb82ef0aca193c1ee8245075a35448e0464f87d60fc428ad1490986458a122c4130d321a44180830510a21dac1f583f10e8a33fc33285eb10c609140bd81a1034e3ceca148ac2848b104c34986990d3600a41f083eb00320fc40aa81fd0c3e496c122943889db1d4c39c44998a7614bc50143ad81462602103c519040e0c5e05182ef1301081e103831726b60b549cb431785de0c141d688bb062e04521d6c20705aa493c012801901c247dc18bc0971475081e2cc85a70c8d060e5629227112d05fe2a084552cc65692051c2070306151c20986950b5616640bf86ad00520fac00c83f1062e028c663927502aa13d41d640a389da0c5c1f683f1277e081c0c1854708261d8c38280a30a2a154448d85690932218c32783ed07de11e448c8655121d145618b83ed07e24efc10381830a8e104c34a876302fe00a42b08b6509f605b40c6886113f2225444093b906fa0e2c9a78947013259fa276c3170306104c0518d810aa206346994317840e060c2a384130d2a1d8c382817f062e1aec4f181b10a2a13b497045158b32169c2188d6f1b390c5e1f683f1277e060c209820702fe14646d085470ec61c146a3831713d212644318655131d12663b1888f10c10c5e2a386950ec60c5c4f387490caa262a18bc5470e0a0c5a103c41303061d8c38283ed07e2081c24c855113b21a5429893bf13ae0c5e18b84ed9086223c39144998146245a1d6c0a30826060c0c6891e840f104c0c189dd031b1c1411a8c3e830705fc4f2817f07da0fc49df89ff014624ac20984750306282441d888309462844423883d27960eb20c1c17f014624ac23a83ed07e24efc4ff85690306104c6ac8551031a28444f9876d040d11d62928cc716e9081e241857710a2218c32a899e831b05fc051892b07de0fc4a5287551a99060e1f783f10e021c1ca528a088147071c2d5859902fe1ab4209802907d600641f8838f040e157c0c18705079606344ec80a3198221140aa84ed13ad06360c183cb0e0a05fc0e382070abe0e3c2d585990d5a104c3b183eb07de0fc434a91a3235e461c393845d098a063444b418382fe071c103855f071e104c6ac89e514121c1c23a8a110eda23dc77288510c9e210c99089f31ae2060a23aca09038e00a400c83f109ea0554481813f1b5a0be627489fe840f0be43828207077a05fc1c7841303ae0eb627a8902871f15242a589e485f3081c0bf841307de0fc41d682f90ea61d64291851b0a4a0e3c23a9236875b0fbc1f8874b0b02146a17cc20707de0fc417c92810a461d541c7852502fe104c1d68475817a35c43b782270faa33cc3da8d5913e6267c2b5865510cd0eb628c939302290e3e0e385ab0b3205fc3568413004a0fac00c83ed07de03841c785191a8e0eb446d88c70d2a3eb48b6845d08c646721d6c17f0a32351c0618525035a16ac2cc817f0d5a104c1de93df0f6a225c1f783eb07da0fc453789f3090e3eb47db84c31f450e3e0d6817f082600a400f802500322794462876307961a54112847509ea1c5a17cc207041a161417c856f0a2a1d7c02c88b285f30fb41f8821509ce085c103856f02fe104c2cc85a70c864f7443285250a2a02f43af864f05f21dbc11387d5278e1ed46ac89ff0ad2219a17cc17f082627944eb87630d2a15a49664207838e05fc2b08b6525021d4c380818307da08541f884e70ca213ea0c1c3bd035a05fc20980a30306284446785490ec6) (ReplayFast.packedGroup 6 0x25407f841309e2275c35d810b02de27740ec85270eda0fc41f780a3137607541f583ed122e156447b919122fe3d0c42a805507c622042dc85b50da905be274816e82ff04fc3dc416f818a030c975810b02de274c27a80c3122e00a400f802500321c5c0aa813f11ad05be06281d901864bac48b81af0216275c69c8da1082600a400f802500320fb41f7957708f62314075822509ea1c5c0b188408217030c0bf40c5818627940ec84130d2a1d8c0b7856b021616ac2cc86ad01860fb41f887031af60314104888f08da144c431420987da463a103d2a912720c3c1d341d98186028c1f783f1137607544ec416f81860fb41f783f103b205bc4e941d98186104c0ec810b0b56166435680c307e2469c0bfc17f239d042e10382450186104c0ec8207021616ac2cc86ad062e0b741f88209235d0b7605183ef07e2347c68e8d928413042c10382090b56166435682dd08d6028c01483eb00320fbc1f884bd24ea055421a89bf03aa0be221ac3ed07d60fc493a819f07de351c23c80590bc10c5e2d585990d5a00a41f5801907e210d421b84bd062e49d221bc02900320fc48d784cb062e40d221ac02900320fc426484c3099e0c5c81842dd87da0fc416e84c90986464216ec3ed07e21112103c10b041216ac2cc86ad07da0fbc1f882dd040e10d411d85850e9e11e421b846b088b464c25e9194886f030c4e944358186277406182dd13ca081c66382090b56166435683ed07de0fc429e9195235e11ac17c8d472aee05bc5b9838f892a231217ccd9d094627a216ec17f041216ac2cc86ad0186104c1f683f113ca155c4ec86950e060b74251882885bb000c061841307da0fbc1f8919308d6274c6a3816f09ea27844eb8d690a5220fc9e5410b8186028c1f783f10216030c20981d90b56166435680c307d60fb41f783f122da460c16e84a313a605bc4eb42dd81862762122c0c301460fbc1f88c5d137508262d585990d5a030c20983eb07de08240ec91748413030c05183ef07e2042c2d585990d5a0fc41f782072342030c10489d909460b72104c5ab0b321ab41f7820707e2468425e85570489081e061841303b31a544f2417f8186028c1f783f1021707544dd40c38146104c2d580290b320fac00c83ed07de0fc410380c31a8e042c356817f03b207542a889d1137e1a548b684550aea13d42628155204d076610380c30b56166408586ad071e05fc104841307de0fc42af81d905f2118c21a91a1088a3ed221ac3ef07e2130c47f42f987d60fbc1f8917122ea1a5450484a305f107660858207018616ac2cc86ad071e05fc104855f1a8e028c20985a707d60fb41f783f108aa11640ec86951f5245b432581eb13d20afc06d82d5148e452c80d8437086a231c87782ff07a2527c9f04209804a0fac00c83ef248a09149ee933708aa03847d3417f82160e3c2d585990d5a081c0618d470146104c1f583ef07e211a40ea85571a5a091434a8455230d042e10380c31a8e028c1f783f10216082423481d502fe1562234c9c9090626fa11fc46308e9082608580c30b560fbc1f88209047e118c2348fb1283611d62618fb488d34bac234423f87de0fac10483f122e24bac08585ab00520064a0d9175098e0c5c808420981864bac69c810b040e351c2d5802907d600641f683f108aa11642808f9f1f4a506c2358fa913d2131c2518f4f0f76279a085c10b0186081c01283eb00320fbc922820925d64f740708fb308aa3e9a104cd2301860fac1f792450216081c3bc8d47014634842bb8483137e27a4463847508aa3e9c11f84f10c7e58840db82390412319c40144759a46081c0618d470aee120c4f480a3137e042c014859900320fbc1f8919f03fa0914251939908ea279a2bbc2071a8e348c08580a30052166400c89c9140627b41d68db903fa09144fc939908eb13c49ce81548217149429d852f0216348c5014445898a07ac813424587d60fbc1f89173233e130c8d140c3818616ac2cc83eb07de0fc48b79197048a12f48ce9451233109161f583ef07e245bc2619196818b0fbc8ce40c38146104c2d580290b320fac00c83ef07e2030c06281d51a72154435689d10d2a45f48d384c5062e40ba062c0c3040e351c20985ab0b32031435681d90d2a09140128019088a4f74688444587d60fc42af81eb177509161f585eb08e90766504843113e5031605182070186351c12285ab03b2155428084450c7e506c218891d018a25aa280c55508d3081c01280190c7e039a222c2071a8e155448c85ab0c7e506c4b180c5818a11d2122c9c5086226fa0ecc2070e221e0439c82070c7e00942d382b90a01042e10385250a921f9a061c0c30a4a1264691838e8187028c20983ef07e2030c0ea89c90eda15dc42987b3021647542228915035608a4122845d26e6076444988ed098a133c27889c107ba4f02122c3f101464754209876d0aee214c40d82070c7e0fc41f781d5122a256c06284688217104c05183f107de030c0ea89c90eda15dc429887916ca274438086950e45030e1038d470a06081c05183ad018626fc4f4810b0ab2155c0bfd35b004a169c31f82b88217104c3b685ab0b320fac08586ad13e61a54381817f230d042e05189bf040e16ac2cc87110ef2042c3598738821718fc4b1858f123206dc63040c3814610c44e28503082617b432780c30ab2)) (q (ReplayFast.packedGroup 6 0xa40ad8a111d06247a012c5ab0646166435a80c3291654248b0869d1421007e191800f0b5600a42cc85a70b42006400f84f309f20564085802513f223d44fa8527028240aa085c0a302160e3c4ee410b8146124c24788ce804b00640148323001e13e40ac84f30146030c01284a3140623e43b880ee804b0fac1f89177234a132c814401f801e13e41f683230186003c01483eb00320fc40ac801f085a1bc437e8742803f0fb41f79577001e13cc00c80290646056405183eb07e201b404b842b02de496c00f849903fa0eb424782872351007e0518029003e009400c89dd0e2e274c24480be81e3007c00c8029004a1c5c47c8d3701e2237c114880a81e3028c33183f123aa1462077c163028236d205fc0a30ee2030c0a093588147028c00780bf00da1bf4b4a40bf801e028c37a800f01460e6400c80ef017e49ac6a7839507da0fc49df85ab00520fbc37e815901e2042c19081d502ca05be00c802902b2238449f8935127a250c0a084a311ad042e05f80f1003203bc014800f01460e541cc81590dfa49ac2798d4f07d60fb41f8816f126a24f44a38e370cfe56542418fdd1266042c171888a82df03bc00780a3003203c4014839502b21bf40b241678772426a0b2c3eb07e23f74575827b163503c600780a307324aa205fc00f01460e5407786f500520fac00c83f102b22a22051c3ed07e24efc05189fb01de23f40b181651292030c00784f3141a1dd417f92b911a6248c6a789ef017e510c0368957265502fe007821b017d028e0b280a3116502fe95480be8147003c3be816501de030c1f683ef07e249fc0b38613255219c405f875502be085410d852315062384497893d1266250c116924901e2028c483416782ca003c30992a915060b8c4994165801e059c8e0800f0d86030c00f802507d605940b781d909e6351c89293ed01fa0f1c28888c482df025c0b741d9801e03b430a826f0b5616642798d47194218fc3aa86b516ca0c8c2ab8d2d03b235d46b141d98186003c36783ed225e41dc9d3914082df003c30a969482cb003c30a82a9012e22da061c0c302ca076404b80ef02de36c447e41d9801e13e4061866a82cb030c07788e105ce23a2077c4f9001d030e00784f3018605941c0897d05de05bc4d740ed8efa185437f40c381da05940b7800f1a9e030c0bd83f101de18640ec9253045a0e244a48d851272251c24487e5218e250c8ea890683b303bc007861903b103be0b2816f001e0df436180ef0a3107666b98389018605ec2e98939128e253c0bfc53b030505be00783eb07da336a0b2c0ed018605ec1be800f07120e042798d4f012e494c49c8947126a1b0c3ba81651292184c077894f0a7a060a0b2c775045a12242bf885310f210ac3ba800f01de253c1df853d27c9042e00786cf07de091c3e887e1102221a420093f9144503be3bb882481db03b4061837d07120e0400780ef19c622ca077c00f0b5600a4190893507ca186455040ed801e22dc0bd837d24d610ac1ee86c3001e13cc11691c127da1df46a38ca10dfe1d5431f869116ca155c6968d7509d50316404844081870e041c480c5018624d445f8167001d030e062800f0d86030c1f883ef03aa0df41f68c5f061e472c0af8215043603bc0768d732cf21204463816513d227b4375891881df003c1be83890186031407784f3001e0fc41f781d50216232c0b3c6190ca5042e007830f061a097c62f82150d86472c08588db1176233c2958655254e21443ed9699075d042e00786c3239635cc1878c5f042a057c1f883ef03aa0fb49df8da1045a042c508870302ca247c68f81af07ae1e443ee416587e20fbc0ea80250b4e0ebc15c85570409042e00786c3239635cc116810b2ca64b04241852b13c9042e007830f18be057c11688550f5a36bc1ad86f102722c1c15440ef874a081a062c0c507020df436c80ef05da3632077c00f061e1b0c8e583f107de07540768d7327d2310c42a883505da263c4cf852b1b5e0d6c09c86910946134a076c4f3001d03161c0837d0db2003c1f683ef18be086c0b382ed1311030e1c08389045a0df400786c3018a030c8e589a6818b03ac1f683ef01da03bc4be81671311030e00783f1040603ac1f781d506fa03140618ccf021605940b780f1127a1854329416f931e363429592a710a2210c2824165801e0594499897d2cf232820b2c0eb199e003c07884f313d9042e45d80f1118d030e075837d07da0fbc0618165117622fc0858167acf212020b2c00f1a9e042c2798992821703c417789ee818b267c4db88db01e2042c4f940c386fa031406189af132e03c44f7810bacf235c2062c00f0d8603ac1f683ef117622fc07888c718fa3f92061c3f107de0754177898f130a0f743ef40bf8d860de2007c00f02f605bc28140a38ace05fa007c16f0186028c2098029003e00941f083eb00320fbc1f889bb114a27740ec871703aa149c27889d702161aec10488c5046615ec42a883d106a031426c89170ab203840b2816722fe3efc01d80c1017e1e343c2879f0ffe458c1fb800f0b72134a104c01f0032030c01480250e2e13c408589d702de27740ec85270412031442a92a6818b030c05189bb036e031420986bb02de27740ec85270eda16ac2cc83f1106a2204ac286b3134a1a6c8b286d70672134a104c01f0032030c01480250e2e) (q (ReplayFast.packedGroup 6 0x9341278400818716b4013859b002e0e4406189b507c624a41e781f9037e1abc1d08153120204f421a41bf8362093412783ee81870e4406182e9037e0f4410441bf88e2030c06d81c70ed20e441be81bf03f20fc4382872511321fec91e839704610fc6201847083f30fb40d8824d049e10da0dfc1b105da22f2061c76907220df423880bd08260fc411381f9037e26a406189a1278e268a0dfc3ed049e06c412681bf086f0ccc200d04f05b241020dfd3eb0fea21e43b481bf08021c9221ac1b1049a093c7f182d91fb50fc61c88413073224440d885ad0b36093412786af07e22492209c3d107ae2442201c1b105d2036c17688c0846308c411688a901b62372200c251049e1c0438283b113710fc634b83efa1820b6487543ed83620944126824f21b20b6485a43c783620f1c8fd43e388e206c406d82ed11b10f1e1e383e183620b9c458847101b624121e3c3c707c20f8c1d681b10ed2089c1738471126e251405e922a87c706c41f191fa87d7107c01643e387c20f1c2b181b107c60b9c49b43e383621da411382e7116211c49ee80bd1a490f861f081b0878f06c41e383e185ce25321e3c251049e0ebc0db81b1078e0b9c1eb8904878f0eb41e38251049e0ebc0db80c3128224143b4822703f10f1e17381b0875b47ec0d840df81be0be21d3c251049a057c1c88372874b23041de88ac871f0efc4ac4317862e24241de8958862f0eec1e98912841326d41df89a083a71c1429a843125f906c610481d312a206c417cc24f04660b767af82c5209d08ce16082cf1ef106c60e9859b0b5206c4323420983a625441dd83d512fe08244ce41b183a6094401185a9046624344c186c51e0e182c90b8beb12fe26444c3844f0eea08d42418c47131a06c438387a08467074c0e388d083a7093c119890d044e074c4ce876907ae0b5c0fc80bd131a260c06193c712fd074e31f81d283f3093c16b80bd03f10916210927e8467074c1198525048a4cdc4c842458466074c4c185410c7e2672119c2e912fe074c13a88b9046208cc4c8877513061244201885310f218fc562899c846708c499b8555133a1da41df870509ea13cc4738999071a1a5425341d383a60914486420da2d2421c19990fc83a70834104897f05ba26543b98251044e06b411983bd06c20d6c09c837d07be1fe43da81d284670834104897f12f60f3c11389950ee60e941ef87f90f6a202c4c1420d85ba2674119890d044e0f5c18b897b05f21fe43f987b50fd20e3c4c680c312fe4cec1d38139066a08321c7c22705f21fd443c83d7049a06bc29c8703249635b41c74317933a08cc48683d7044e0b74128831726a61fe43da836102720e9c4bf80c3131a14e43eb43a787ae089c0d681d383a602f4238431785ba0944a3b423385ba094418b837d04660e96126838107060e3e473882d13310c5e4ce8995071e25ec12783a5062e4fba1d2c2e912fe1c141df87730fea21e434e8724871f0ba44bf8705077e0b744ca877304a20d840a688e7045a48f43fa88790e52151c4c14317846222e406d82d685bb0b742b142f987a20944126923d275a0df494688e685d309441278d6485bb265416e8245121a0944127929112fe06b44ca82e90ee60c1445c82d70e6e1cc405e8983062e239c17c848f2592264218bc227027e074c3d987f507be0e041c6897b0d52266217cc24d01260a7c1be839d12f613d4a448990848b09144ca42e984a2093c948897f077a091448642dd860224c2122c24504eb036c2384245860a22e2119c35b12f5089619a9062841b0944424908a8187070c061420984a2093c9484087801e08f40a5932f27a60344089407b801e08f4104807b010e4c4c9c04209801e045495a80f52625081e18c83b68407003c97180d726bd07f60078093153101be007806e83b316f451741cd87660ebc31894fe82df1b84376875e82cf17442db82750be90596108821703e1056e1e88bb0821714cc2a5853f1aed03c67cb915d039a4022061c251049e1c6c1db40bfac8611c2051ca87149d00a6291851d0e1e1582012cb49145900662df8642801f0064051800f05de25f2007c0a30cc64704051800f0cc628ec00fc619073e58ca00cc323001e00a400c8927003e149427984f902b203c405f89f9004a05040ad40bf81e20064007801f017e13e4014832302b213cc1f883ef03aa030c1f583ed02c6042c4e481650e861bf4216806d0146030c3b9816682cb16ac2cc940082b7030c00783eb07e240a47fd86f51275042e078800f124e007c27c85250146009408592b71fa903c60078927003e02fc27c84f309fa149405188fb004a3f5442987b301e1042e00c800f124e007c27c80290646056429280c307d60fb401293bb02164da205fc00f09e6249c19180a30186003c014801907e202fc4fc8a0309f2056447d814109463ff481486fd0cd240ca05fc01f0a4a249c19180a30186003c2d580290b32169c1f585a100320fb41f884f902b20094085842d00da02fc18288f511f222ac25188d7226a1bd44fe410b8186003c37886fd27c500960518489092a22ac01289e71a9e2322012c0a30ee2030c117816302823b2a00fc927003e0fc41f7851b0e964a0410685851a46331c1f682e903aa0c8c05185ab0052166400c815b0d6a0094085848912323a0c4f9410b8b560c8c2cc86b50032) (ReplayFast.packedGroup 6 0x14f42938d3e8a5714b45d8852b175514b629685451a7d164677083491c410cc61988e031bb20ccc6ef43318b2239941988e2a8c1f17b42b785e10c0f14fc2938baa8bf316942cb864689ff17b42b6856f1a762eb427f81cf1d0d17b6a6585ed08ae116c74c94cb0bda117c22b938f1b8917b62f68ebf08ca4e3c6e145f78b8e191a2fac05300aa092a2f6ce9708c23afa2f5c6750cee3a74a738e5a8bc315b42b79395175a14bc5e045dd8d7e1af425345d3870e1b422dcc54f259116be1df92108b5b010c9c345aba56657ac13645a98c321df4338860f0b45169e35586a3071d168e65086152c120f822d0cca706f5166e128824d251a238a29cd1f50f861f849bc41af8a7206ba2ccc7011959163e0338e7a8aff070c417457b83861c6c9ea84b707650ae605c8633057115e611b927303d915de12f92630bb63292112c225211515d607d802a8ad7034406b8168835f06bc93e8d0327d5159e14385b700660154084925528e11596057804b01c6444c2e386270c962fac323455581562c322a8c7590e9e1bfa043c145010d091e90282468a6b17e42c385f68a53177466944a5902a52ea251c4a309490d361c1834c8a3b0264671400f801e2c0a18ac00f062914660078b4e8a27003c5a34511801e1fb2223c00f088d0ff600783fc8a0b003c67e412b801e04aa156c00f055901c60078070806f003c01b418f801e063a281c00f26bd14060078cdc89fb003c68944d9801e4c72269c00f195112e60078606894f003c78e4499801e2a6223ec00f145111d6007874088e3003c395446d801e4d9a234c00f19051116007948c836b003c0da4439801e33da21bc00f157510d60078ea48863003c7f64413801e3a02201c00f27a51006007932e87e3003c99943ef801e4e321f6c00f26250f8e00792ae87c3003c94743df801e22721e3c00f24690ea6007889a83ef003c0fb40e9801e03a21d3c00f23ad05a60078168874b003c32643a1801e1ada015c00f00550e3e00785ae869f0d3c1608f7a869f415c1628f66862f058cab542f98eaa19c20c1c769030508a6128824d1665082e114820a837f16b40df40c38b5a030a103c1bb040d0ba60208d5e85571a243a342758b7a19720dec5b7087104860b8812080f306f403c40038006386a118c3cb069d082e3b3938483f328c401641bf8d8e52420d8c65f2c21037e1c08a7281871b1c91240bf851a2c82017c0fb2c71009eab895a280471bcc357401783620b8c0138017018606c40118beb078e030c31f80268047009c061863f0186005c2d48023089e311c01781b1049a093c4ae896112d210c487182d92175009e013801704ea0b7a017c01704a2093c0619291005e02fc97581bf0776037c5f589c7137a120c4dc41bf837e257400b80c3017e4bac0df896d005e123c241897117d6258205fc0bf05de06c205fc1bf002e094412780c325224bac05f82df03f20eec11a89c683f302fc00b80c325d600bc128824f252206c401185a917d6113c62383bb138e26f44dc8579138502fe0df802f002e094412780c3252206c401185a912b225c490b8beb12da2584227895d188e354c05f41bf805e09d400b415381ee1f4a06fc9cb1372123c4e3402f841600ba05fc23112d100be01780c3004e0eec31f88b4805f094412780c32522082c460402783620bb4b32401781be06c400b82310555005e06f80bf018600bc3bd8251049e4a449648737002e054c174835a802f030c017877b25921cdc0138017037e07e427a8155146e10d409f88ea85d309441b081a1146d083e2d184f3240d037e1058251049e030c9488023002e083c45a83a501bd083e0178251049e030c94881b10b5a009c2cd80230b52005c468820f12b2257418b95ef12c2113c16f93dd257a14942a7896909721cdc218881f228a08fc8a942df8b3616a4323420f81862344128824f25220c5c17c42098b0a083c1bd4153877a0f3c4d0402f8362054c1558251049e030c948802f02a606c41de82e882a708c4104402f841206c4017823105bd00be017820902a60e3c1d483ec805f0824061863f074208241d3877508e202f401743a7855606c21d0c209018618fc0d882ab0362150c17789de846318fc061420982a608c416182c1041108c60d88251049e030c948824d121225b40b0820b116a47ec18b82ef12e208c40498397053d08c62d6859b0b52168c471823119425812118c97312b9082e17681b082a7054c0d891fb018618fc23880bd02a60e84118820b077a0f82118ca3f02a708c406181b102a625b431f82df85de282a0a9c3a10186054c238863f017a06c410583bd05570bbc490420b8eea06c4177892113be06b42a1802e82a708c41d083e30aca094412780c3252206c41268909062e08d43ba81ad2166436482782df02a6082c3fc83df06fa0aaa0a9c251004e093400b815f074e25541988373086a0e5c0a943e3836202fc1e3c2ed11690e861188251049e030c9488959071f094412780c3252206c431f82e985de272a061c0c3057e1b12118c2e30361030e128824f018625dc118838f07ae0ebc0db8908846308c41e38391078e030c11883990b5a166c4aa86af03f206fa118c0c3078e06c4a6082310c2a0bbc4b8423181860944174847d12a9030e1e380c304625302174c5ad04a2166c191966c8463185c2b142098362)))) (q (q (ReplayFast.packedGroup 6 0x12ec652857d0d9e09241a6421f804653dc00040759b0e00c41be821f043a084c2b98075027206040d4852d08324e3ca768e151b56044c70c94ef1c3901d615d8dd904be01d425d86f1084a38ac2618e10857700c41be8023000208742b6856f057612ec196825f24ce109470884c31c561cdca01967f0ab50cb6018837d1c090aee018837d043a15b42b88213057601d62f481390f1215dc6d54031866201d47088425006236ac196878880eb00c41988dab00ea0f0437e86f508761e221e0c33100ea54441ec8dd8866300c403a802300020f04198951129f10cc6019824b0d9e1bf4198432d82720cb21e0c031004600041e0813929f10f060188d7f00ea360c3c481a10dfa499a018c03104ab4e3c6c785771b06133c2628da329b23662018c07504aa0f0425d8249271e092c2b685710b2215dc018857d0b920a3427d86cf28591726708856d0ae213ec37a843a8b2312ec2fa8075049605ec0d080310afa14b4146942b18a914b670883d9898a3884a6c843a87834e3c74c86fd2a220bde6f984c51da253642678ed484ab50c49c7824b05ee365474b8e190b7a095425d82490bea0a3462a850f14561f14249944084ab0bdca188d951c32092c20f8ead00aa042412a82cd1cfd0bde9c7875d0ea215b42b8857305ee19c421692ab14da0a8c2c642f7a71e107c17b8d8f1c223a4c02a824b0212546c12a42f7883e092c22a83c11b0e36442de804108d60fdc28782f5900e20043e6882b28c60bdc17a849a87834b140848455083e15cc1e08aab1c290f0622a824b050a143a19ac7c50f1651aa12fce2129be3762082c24b2a0a3aa42de83e280eb097c6c58e0b020a39ac03a81051cd604e412984cf1ce901d609c84bb00ea0982082c24b084a10649c784bb1cda39bc6d98105017d097e7058d8b006615b42b88de1066a13ec0bd83d91cd60f0473a825f083e39b42968285289914b612587970f8a0a141ba43e380664f6212fc24b0976329412f8c5487b310949c787891b650f06a6f84c31ce10cd66f094df1ce21b3c19a86f1084a39d42618e6a866b00cc125833189760924146942c857706a427d42819b4636642618d8e80eb0aeca6c8075098a366203ac03f042608740d482490ada15c42fa828109f61b3c923886d0f3601d40c084c51ce10cb601194f9000109ce135802a84bf47f4139424b866a092c12f83c1065a51542be432d84960cc412f832d06460d0c74386f50a5a17242628e788783092c198825f065a382471083c10dea3b742e484c51c210cd6125825f065a1bcc2e083351dba382219ac24b0b82097c379832d064614b476e834328aa377a125c24b1c563a3c1a1832d1cca380c094825f0646008c00081a1280a499c6ea86fd0f11092e12f856d0ae2092c70683491bca0cd437e938a84e700cc029827300e90cd670683491bca097c191802300021e246db81eb19c9092e0118001068a0d1c6ec824b0f1236ac0f5859084970d141a3825f07b215b42b8824b0dfa13ea198c4a129b2537c198425f87b2097c73a8e67068a382a12fc21d0eb60cd412f8ca4866b094c2e083d9065a0f8c72a432d86460cd4196832b07b20cbc7158e0b004600041e086f328050f0601180010ada15bc2be87891b1236aa19ac3d906460f0419a8e671d1e008ca2580008bc30504b2843c186120f022c8c3d90646092c0ab43c18b220f0470645919bca0f64a2a8e668aef008ca0f80008a5b1acc3418e5687c71bc49cc43d987c60f6227fc045013254521f1c3e306fa08743ad8ca50b821bc44b2825287c70df43ad821d04bf097c1bc43d987b238ac19d8e0c87b30cfc19b8e8e806300c401f80351b0500c66f480311b1d0f061e08e8f065639921e0c333068a395a198c56f0ae20cc4a6885911bed0d3601e8a9e84a7087410986f124ce10ac0d44219846a1aec1a64205834207be37e83a2818314f42938c848047183c2928213043207c43ab87510a5a1ce401181f305aa493ca4e92bb0ae24d74060856f03de17b4a2a86552a4219420f7c5e10ada17b465b80230a4a086410282ed1561008e0f7856d0bda008c67780c18a4a0864296860f18c218c2011c56d0bda07bc635861f0a4a084c10c82530182183c1ec8d170782008c34081f12842194a011c3230ada276c01143d98eae08641d940238b8a1d5c10e87510eb60ddc1bd825f0aee32941f180228183094c2b685ed03de31ac3ab821909fe52743198bad07b203041da95231b6d18ce2928213043214b49ad952303e513fe2b7857129a21494109821903e215bc2b994c90ada17b40f78c6b175a0f646f284ff1cfd094e319852c8497193c6ec40c1843e15b410980bd0182045c55841ef8c1e14b40f785250eae1d4410982190e7207c4326926683df05ec30f86630bda149410c856f0c1e318432a825304de026430b84bb03de092433a85b70be621b43cd880524ae363c019944d00ea014c12542538ade17b432a82530cd619d632885710ade537ca738cc30f1d19ae307852503dd094e2938c6904a6303a32ec1390f1107be1098219271e50840f746558a4e33b2329ce79097a3a1a327c1a11c1514b62f6856d0ade14b469d85311a89187e2f6864f0c3d194671084bd1c21193e2f6856f0a4e34f417d8c688c9b04e43788ddc8c671494a6746318a4a535a30fc56d1a8215b417d8c6a8a5b) (q (ReplayFast.packedGroup 6 0x41fc84184eb88d629121f7c57d0426031405682b50683548c08a42b5859e0afc15c80972a1610844788a452a463e547c9846b1f2d09de1a0908a815b15c42a282bf018a02b42b88629056e4e8405a857d21121594aa9858f21aa1b4c84585c5155d02b62b880ad0a8a0aa2056c571010a024406282bf04ee02b42bb82b484ef15c404c8c4b057e031416782b90afa084c2b28f950702109c7cb82771f21051e83f927f09d6514c84040c5857e051c28080970552186428483ef0afa3c4c07f904f058a3d7c1099083083e41fc016805528a6420423580c50adb109483e40c5806a01cc3ca8455018914060a385010a8b185ca9c450187de15f482782c51ebe051c10982bf21120aa402195452102109c210907d20fe420c275c4550b6a51c423580c510d10fbe2be82c1028e084c1f786170c3254e404b8f25057e14241198b87083e109486f85bd01fe00b4870945300aa55cc87143ef828e0aa404b8099189615f41098565170e0b0415f823300865514871838104ee109c86f427788aa143a0a3c5450afa413c2b8950b04ee0b147af8213028e159213bc57d21120b147af950b0cc6084c00b82bf04ee1b3c3be84f30a6a3c34338818f2bca21a432d86590aa21a0440484f928a614043489085271e411c8408bef20fa08bc1f784ea8a8b15f41098565046615142b8950b028f005c3098bed0856521c171838d0706411c5f092f9252a051c02484028a8b0b042be90e92a16005c15f82770efa3c3433886590cae140432542778ae2542c2be82130aca0afc2848bed0ada19c436982770ef21e045f795e50a8a08d427545918536038a2c7cca10237005c3aa811b0e7a0f822bec3dd0ac9092e00b85ff0b7e19bc125838e8aef005c01581bb063207322b8c2bf2b4d15962b282cd05860b4482695231eb915b62b685708ae7140c03a4571802e2fb411c857101ae03441d383730ae6046403f832c8ae70434201812919960e3482345718472005c8da8115246e045c1b9807f011607b4079856f825200aa2b6c239057e542c95985930b3a176c557417586f2086c0ba9487236a010c196427785c62d72109c565050609dc147829120823c4c10990888acb41c416082cf21b6548c7bf455b8ab628840a18a188ab704fc0a08a388a5b589c627452b89fa071410f4529880602ee05d802a83f70cf41a090a8814b0b3c083803903f600e405245198692402228bc3450656443a268c12b0a4112ee12f93ae82e305c409b41138806044a226c2112645110e01081c123da148a112c84b044a3f1a21dc06500c201d208fc485023d108e010815884c309840ef807487df116c22143e387c60fbc81a84c920290fbe25e84bf20350f8e46190388387070c1da83b323c2581c0ea40018002163a1efc001270d0f6600085ac878f0004294416f800205ba1e0c00116f50dd60008bb286630004610432d8002146217bc0010dc90bd600094aa8577000428b42af8002397214dc00121e10a260008ebc850300046e4427f80021b9a13dc0011e4109860008fee84bf0004722425b80023bba12ac0010d0d04be000812e84a700041f7424b80024d1a124c00124c5088600083de843f00041e3421d80021b7a09dc00123dd0496000920c820b000409240af80021d7a03ac001044100fe0578565296500c69da852a8047167c342837b2bc64bd2000c03f000201d43c44001807e04141f98031049600046d394df0f82375463980750d9e12ec6528249154636aa000c03f043a0414018824b2862000421185771be237b422a846b0046143c17a9256804700fc6ec4001807e008c000856d0ade36242be403f80ea12ec01f827b027612ea01fc105007e087401180010ada15bc10f8075097616d464f8b3708aa536c267855728621cdc767421f80ea20043c5821d020a12ec12485b528d90876082821d1da25364a6f8ed5099e37ca10ec21d0d9e00c421584bb08423abc082824b043e3b542688ca51cde09fc9d38e1c843f130c082421d820a00c463982f68427017414d92ec820b04142138030820b041401884211d263a64a658e9708d615b42b9821d0426355a10ece990062108474994cb1d2e11ac082821d0ae612442478abf012e10ac60d84bb050e384210ec573006234ac109c669085612ea082c0310eba1d449c94075885600c6082821f00ea00c41418105043a363c10980750496143c22e8281089a365210ec253020a00c41be938f24ce35fc212865d24e1084e10e821284a7094c326821284a70414018837d0ea21d6c6d186ff084a363c12994df099e360a129c1050501087e12a8d7e820b087c018837d020a1094a108260820b087c0188075051200cc1be824b04a60dd43e5879b04b6097c0bd944d0209097e3a8856d0eb615cc93386ff0c32184c2c68ed484b7092c018807505120dd43e488710b7a15bc2b680230002155c38f821f06fa1d443ad85730986133c12d817b24ce1b3c37f86190c261a7c2c6867324ca3b4212dc24b06ea1f2c3cd85bd00660f8ca268e0729be0abc6f642538ade15b401180010aae1c7c10f803100ea0a24019824b0ae23aa42f585bb04b61f2c3e4879b10e21a7c36786d309f612ec0bd841f289a3a4a10ec13900620df40118001043a15b42b8856f1bba1cdc378855b0d6259fc27d421384260874018837d035201d4125825324ce) (ReplayFast.packedGroup 6 0x3f3a071cab50d2a2ada062c5c5039102b689083491fe5014e219805280c30c7c1c740578a324582029d15d08b64542025c4fd043d00363988280800f046c0258053290e045400386090bfa184c30b800d002e548c5c38061015a23c407180c505863c3c81e905504f211ac829841b00ae11541718be4818b046c02980070c2e005c30985fd0c12012c08a948700c202b447880e32a462e1c0068f13209e410413c82d917ca420422a907d0836092a056d4530c4e55c43cc838e80c3046c029804b022a548c5c380070c2e4bb45c280610569014e006950b000e1844062952300a60b0c5c380ad084a4142056d523057e484c82a845505f6419a029c00d0236001c30880c52a460afc056829904de03fc0258f132082413c16c90830ada014c01a80730f2a1e743f0880704c6161c43b845524264202062c0c50465046e00382bf2b4e185caa9404b8856001e0ec938f056e012c15182c1028e0b0c00391f703b2548c00680ad057e10b41cc839106ca14240e686710ef2046c955931704720f4c407411b89ba1ac4574404b85820764a91800d028e0b0c82e82b71e1e2e1c3348007002e0afc16285ab207a012c08d42c58b2616742cf800f155d0b060ec9523170e00340a382c320ba19a400382b7015a0afca8582a30c92419c08d952307e61154230842d20aa0b0482d414783b2548c5c382b7000e003405682bf058a0b7416890891e260a4ca91904f028e0e641c883970a1219c43bc8781059e420422a873f0d62422a16ec2c5001a422415b8f1303b2548c5c3800705a20a4ca91904f01fe2a4c0a38b8520810b160ec9523170e00348448669056e001c05682bf2a160a8c3249067058a0b469c7907c858b0fcc22a8461085a420484382c1a8a6189ca12941d0e6a0e641cb836d08e616e412b42b783b2548c0038097021a10845c382b5aa460034a8591f328a6038c12582c320a611ac82a424ba10211ac83f41d9800e076408a423385ba0b0c1688f5a83b3025c210800d057e542c93f80e303b20b0c1688f5b1ece3d8c15c846b1ec9076600682bf21063d7c83f82c508d6413c15c908081c70bcc5224057a0fa0b0c828404b80a6174414980350b6a0762003c2bf2b4e554c02582d10586003405680070546015ca9180e302374e3c82840e38586548c82b8f0f02120afcad382a32aa60e641cb836d0a1219c43c0824b08aa118482a905b28a6189ca0e825680af3d6c9d08629016a046c15b4007857e569c02582c3001a02b4048829700ae548caa2905d20ae40f482a8007084e4142003c2bf2aa6198cad3826f08aa001c172824a80af0afcad380ad052e554c331826f00960b44161800d1ed63d6c7b38f5905723d940718f61083a3d8c02b951310261e4c1718e3a81c73d942e88f670b6a17cc43487872a2610847b1404b857e554c33195a7001a08cca91904f211202b484182b51e260a8c08482c120fa012caa280e501c6092c8408457210e07a41b5829a8583003484182bf015a42241199523209e569caa98663056a3c4c1f9842d07320e5c28486710f020b0484082cfa8a60b3620284fa8583042422a824a856b09bc02182972a8a410484082d9056a41f420e907f094a544a15ac455000d08cea9c82bf001a3d7c162904f0c520adc9d080b5016208ca125c2e314f908ce15f95a70cc60034162904f0572422405680172106041c1258233054617941f894b8846709bc14b841d208241f42e8823284970034841908120fe11ec23582e314fd08ce2da89b3166d07663e785f305ca4952006c0ad001a08cc21581d904de0a6430b953901fe548c16082cd057e2e1c79290b30066014c03987950f3a1e1c403824b21be484c20d90e32a264382125d25708aa484c87141d9815a0034119842b057e569ca85861317da548c2fe861301fe0b0416682bf170e3c9401982850b5642cc02980730f2a1e1c0ec90df083649fc87094532a26438a0ecc2850066014c039879d100e076492b83230d361184875940321cd08ce16682bf04664e8431480b5056e0ad408a95a70496554a15ac2cd059e0afc11983411ede09c414e82b52b4d003628083ef09d6159407f82a304de0b0416680ad057e548c5c390e91e4a16dc019839907220db41b2850921b215143fe87bf14561f0c2c5800d28f51516199854521d6159e3968731015d15961f7850109d60a8c16082cd015a0df415f95532a462e1c792810907320e441cb83650a12435462590d90ce21de43c08545152a4bdc54d454586661ac487544eb85820b3415f95a72a1603fc3319523170e43a479282870b6e00cc2b390e1170a42cc02985d128dd0fbe28082c1059a02b415f804309d609bc04b82972aa6198ca919545170e43a485990e30b6e17442f9886910da1e1c402951321c210741f790de89d70b0416682bf2b4e542c210927f2a46514c5c390e921c2438c14384ea8a030b3c16680ad057e08cc7cb8f9d274218a405a82b70a020454ad395530546046e08d86710e9652e2280c2cd059e0afc11982b91f2a16dc1438669056a569c14b8f6f0ba217cc434886d0f0e2014a898f93083a3e441f7c45524ad092e336824a8683176c00b93a10c5216fc05a82b7071e0c6c38a83b28427064c0d18074818b0afca5a40ad842603141a080ac84270afc06282b90afa0fbc84080ad0426025ca85842111e2))) (q (ReplayFast.packedGroup 6 0xeb65828b1716220f4438b417f8e920e8c092800717be0be41be817f0f02163a0bfcbd92b1e05fcaec8b5a87371c246264245a0d2428c84e90570246420a0bdc53526860ba2092c26f048a08f437286f7024a05ec2ed8ccb07361404971439b847a1ab20bdc6e5024a091437b817b000e166c11e95b525f218c4a4383b7053601242b783728497176c3a84125800e058437291f70dee17f4122823d076e009c27a95b504de0e4c1cd92ff000e19bca919453075a1bac092863b0bda18cc1ba86cd06d2105c102824b2b2a2392125c4bb18c6212c12546f78dee09bc5c286e5048a59dcada439b873617ec3a2824504de1d4611e92b287371b94724839b04891d1630986f794da1b9604a82448d5b10ec1364245848a09bc37281150dee19642d58741048a1b94a4386ad0def1de433885fd002e18ea372c26f048a1b940e28a4308561d0413783a315051bae1738c388dcb09143bc939288a70e8c3864245848a114c08a94870cb21d0413785ab0d5b196432b875904de0dec3cc825114da18241c74453848a196c32b87550eb21d041378a4300fe022c22993dd048213a42158a830d5a1af41d146ad811601fc086921b0d5a2a042af87d92722503235ed1b5022e0dec0798251062200aa356c0170dc9114e215824504de290c32d8657002e114c32545b1a77e05545a98ac08883110414286ea84f3034406b802a84e309e478f82711e2d091600387410716091430485b1022a47dc137866f0c961f6431383750c4a1b3421286f727ba1af43568a81281a157a356c6cd261e07ac25986ad0e851bde1228609048a19bc32583750d9a1d0427d46f1845e223214ad0e522a242f48419161052a40222d8c42b048912eea328c4c848b0914137811523ee521c5368dff097609b2122cdff048914a637882870881091600b826f25ea09bc122874115060e8c185808b00fe27dc66a800708a614a4087810d28a61b9421385b08a5346d491b879909360dec1c786f70622189c29444538e820c2c03f89f7000e171c229810f021a514c37285b195aa2bac22a874518d5114e2e385b10e8209bc54183a30616001c4fb866301fe46d491b837b06a250cc5698aeb0e8a114a3a4c77d0ce21d1e00381608e8b0b9c1378bef188236a45b647418efa001c309871982c219c238bc7170e323cda39ec281280d1caead08ba28e532e142164727877a51f2392c3d716dd1c8e63c848318dd1c66584848316151c5e58b854116111c560a4815100551c4e241854118f51c2e1e883cf16f91c26629958f16dd0e2e1c58389162906a60d4856b2a0d05fe5ec8bd1179e1d9c0bf47078cae19642d385508e0745e49228fa68d5b0e8c1b486ad06c11106827908320fe110484046f1a29e43a48af844122ad1bae7978f331e62110479246e7a10e3cd4146916685973da4165905a85a70b4c1638f7c87ab0f341ea8b9a8407005c10181f087770eec1e98b9c8dcb034406b86d88dc72d7c5f98af513621594b1a8bfa8d6f150435b46d58dc61b5236fd1171e4e41c405f911e8db70eec1e98b908593439c7cd82c9210d1b661d3802b00ea04c41bd4079805652cc03c443f80e210fa34ec7130d3a3d8236bc77d13ee003c2e286fe8dab0dd42d345b9a5c648cc2dc445788ca115c2308fa08b5b12ec32d85ac8da3181c69d85331759181e29d86068d931b2429b8c108d9314fc29d8b628d8b10b41e393608a6f309429b8b668d7f006c20b46bd85021ab235bc54d16cd1ad65f98bf117ea2fec5f089cf17f119e607b841686ff0dfc33c469f983a4f3c613469d8e262d5a34ccc05226e118c7c544b18962057223ec47d005604bc21a4697800215c224fc5271785126e1bc8bbf06f5114e59b8463093d02de05b807108a51106235849b1d4e110232ec3d30cb91a4e00b802a8d0f0e3c25282552ccd1a1657a838315fd19ee6008b01070e30c233cc38b136119deb3f80e68ceb05e4366830f06f519ae11e8469252519761dd83d51749195698b88f104724b3a329c28104aa0d8231dc6350c7603a42bb45f586ee193c3a6875923a507ee08785f48237046c0fd833f205d194612a84b88c9f12941bb464d894a4c32319c5bf0c9518c6215844c8c3f12941bd4279850a09e4824460f84b648621dbc07f26110496284812506d20eda2fac10d020a0e822f9d41515ca050c58c45ed8b820a043574469829e11a22aac3750c8d14060248554824b02bc092850081db0e7c07645eb88aa3eca2e4c71b2a85039e14d80e68b73000420b45b5851249622d6d38f0ae1163e3388f0d2bb5162e3bc81c50ce10be63a582f88b0f00c463f457d80622e2465b854d19ad15de25280ae8ae310b427795b68adb2a04b20456596d62c046188c2f12e6305a2a2c4cb07c514661f184cf24e9142631285018e2a0e3a275c80d0d920e3a272c719071d129636586c7071d106e09580710a410fbe27192aa863f488418f43418c5e02ba18fc4912a7d0bce314838e83ff041c08481fe85cb1ba437d80ae85c702c407e42dd846e07b216cc64b0e160e3a168c4fd0dfd0b3e0c8819b00e90b1688a911908aa446a161cc0b09f50b062f380e8856f139421642b5a5c650ca131c42d09ba13ea119cf97020e040c79941d984aa0dc41ba838e80a710cc0299146839b0e9c03a41c98ea61d2c37f414783d2078c03a411b83f6) (q (ReplayFast.packedGroup 6 0x19bc12a91b5094e176c1bc42bd84a2009c15e8313094e0c440e9863d0c6e12948da806f031e0de42f281150116009c31e85b109f512e688d9071223e2cd47bf42bd83a6009c31e82510c6e129403e91b5022a0de402e82d7011611b497a82bd0b3e54b21cac55d09460e542b286e30fd60eb434295930d3d110e1c48b54875b30b41c68afa87372b1c83943958786159460984d30dc5074e013863d04a218dc25283ad03a612e4345813a83a70eb41ca836506ce0df4013863d04a218fc03e9237001e045417c868d06361a0c18e807f01160b5ca3493f11fd6324c0e991e108860e6c1f886d1026918ee5e383cf1a1d0e6e609839b0a7604d21d6c02704a218ec336866f04aa0eb231dc36506ce009c31e82510c6e129403e8799094e0f842f386338842045203ec027260203640698017074e036c319839107324a6430b809723ee27dc03e837b04d2099c25383ed0bff12bc0ab817080fb009c31e8637094a034c06c836500fa0a8c2ff866d0cde0954253407d821e043403e86d8822351a407981108c6b497c2914633804e18dc31e930101b2034c0df8017094e129413484d88c6358ec26c413182620fb22f5c12900f5174e34c858908ca3e02030c01700c20ed22d7c13100e916b6aee835c897712ec25145aba2f240ac26791aa8b1f0abc2534031806214da1e2c2f9078913de00b840289d71df437f44d38d6e484427b8c2c897713ac26944a38976128a2c5d1e105ad162634c91288a9b1df400b87070ce114d600b87068a33146468383cf19c114666838b9e89d70b9c1eb83bd195d134e1738b81077e2e3a25dc3d7077a3022251cc9716d50fc61858ad508aa2baa10cc21927d6089c2a6936e878b47dc1da43ad8bfa129a159c2b316710e6e6178afb12f22d9a159cd4512f22eb2156c30328d108665c482e716cd018615980610765074e00b823903e6024c2ab416185ce2e0c65d8da9197902d605a82bc826b49d428c92a307c5049629d853d0a7e2ec2073c703248a17aa049c88900f1009e0b08135047a009c0498ccb02da25bc95a811501e603d402480e6804f001c09280270e822f741c18bcd02c205b44968161047a04d4ada8095076e4a5414d8468804f009c30b81d3024a1d040038bdd004e0ab40b041d382c2049400384f503a5009e0b08135004e024c15440e78802039a013c1610946049400380270f02074e5ec8125000e2f7c3a08bdd026a24b40b0823d012a13c497c83b7290e2f54079844d043219ac2008708804f19c432b8161004e192a0b0c1d30c2e0494003892d03a605842fe83c484972bbc4b38b1483a705840bac0070ef21c620b0c17502c2109412085e903a604d409280070c12185c274842b076e2bc45ee92ed17aa521c1c68373019a12dc60c8a9082eb05842f481d3026a049400385fd0c2e24b45788bdf17ba2f445ec8541071a16bc77685d3179e1ae45e683f11fc9058609a963302c205d408a8dff0b5505d60b08dff25e9058609a963d13ee074c09a8125000e24b45788bdd071a058466a81751699074e30981d3049a04d43ec86d6840f09343be82f913ee1b5c12486ff0d06599a0e9c135024a001c30981d3026a049400384f32c7a2bc45ef8bcd0b122f620e9c77d0ce21c1ca60892c82ff13ac057413582fe0e5c09a817f049604d40bf8751094637fa0bfc13503a6001c0bf8779040e0a6438c4207826a074c0bf824d09a6081c2c541d384821e0427483b703a60a5c14c9317022a4e3ca8641d3a5664bb417c824882ff04d41be817f09a60a5c14c811505f20e641b2952307620eb41cd800703a50e6e003865500921f641cd937b18c608921d6c00704724c5c0e9c3ad03a63134116853483a7074c11794372a56484425d871309ee31c20e9cc910e46074a269c13507461df430986710cb2290c2d5811482ff0e441be8125000e2d3411c81351bfe4aca09ac13502fe128c30b817f026a128c2fe8125000e24b41e2c1610789128e04a823d076e56d4251877905f24e3c36244a391e257b497f8beb25a10ab6092800717a217a431a85bf125a13d4ab884d317b22f4c09d823509060ab44468bd483a726c49698c6e826b04d430b817f03a60e4c092800717be2f740038125179a13d45ec821909e22f5209ac17f026a024c1514135894605fc0928007179a04940038bdf05f256d404a84f5017a548c09a91f717b208d41da858e89470e4c0bf41d389f205fe0bf861703a50f163bc863a83df1c9462941d383a607bc0bf41d382fe074c30b8007024a24b4103c1c50ef217f431d41d3824a001c1c88bdf072a2f743b18af103a61e042748bd50d2a441c2518b5b261e2f5a0e9c007024a0e44578822d17be0e545ee817f0bd20df45ec8b4d047229745e98bd10906323c44683bf17aa19d45e7417f82fe074c2c582a30ef204548fb94870ce216b41d141d382fe0a8c0e982070e920e8a103c125000e0e541c88bdd15e22f7c8838b5a83a705fc31882a3024a001c5ef8bcd026b0494003823925fe2f4c4968115290e0be44fb811901ae548ca29837b08062f441848207026a2f3ca5283c517ae074c5cc920e8c6305fc0928007072224b411c8115290e27dc08c80d706f60c44201459b8796082a2c7cbdf17b22d6c5e78769245514d66448535191505fe3a4817f0b16025c1d1453587a213da0bfc09702fd) (ReplayFast.packedGroup 6 0xa1ca16443799d633bc18b8b2c8863005c31886c70d96129a052c459014900de00b803687e30f445b843d9879a1c2a1e8c3cd0db5008e3468022819b0e3406643ad8d9a11c21c5c091010a1a4a1c1c2232c8908fe22a823e84ff188c13f434d84a211b21a1c0170861003e007805e82db001c553405f804e569a02dd0c5218611647b8401d800e05b2007c027030a005c31b863d001e010c16a80e1013600749ba805d089e016c367877d0c2619c417c93a3271e13cc27783830dea017c97384b5086a046c02983f1069a3fac35a925b06860f8a1a6c32306a23f7492d8cd107c617441a6405f83d2017a1c1c2f90efa19c431e8637004e005c27e863f09d614d45418b4329e2529435a91c302f7295c5f4405f83c60f6202dc0270856003c021809b00ba016c02f89f70f32014631e8017094e0f842f3400f804e003c08d403185ce56e2007c0270706005c3be86130ce218f4007863705f2061432d939f084e014437a84f314861b3c31f82bf0cc60fc434e803124d22ddc0bd831b28d105ee7e5817b0cfd00c62cf946915c6070c2b08030841733d466f8cef04162e4a1c1c027023601441d1802708560be44fb84270c6e18fc0c2838b089e51a4aec830f076615fc10a855f09360e0c5218cd4871701441d180270842061432d847908a20c562bf9468840f15242a38bc680a3109c21589f70c7a005c02884eb001e081c341830c806300c415e4051804e014408dcacf17510146028802708560be44fb863f030a080418a83ad28d23f941bf96810cf612442a082bd0d6215840db83b306323fac08d8b76862b0144100869d004e10ac4fb863d0c7e061400b878119aa063c32c8a432cce2a0c26c8683062619ec02295e716ee30cc08d833d08c611547a8405180a20b5a0b0cacb22550146013818529664dd404d80450856196c66a842123e6084410b863f03da01443f5816080a3009c21581852966196c66a93750136011421091f30422085c31f863d03da0be4a1e83b3043611444fb837901360054210842b25ea0c6c2bf85cb0d5e13ec028884f071612e42c4812506290e2e1d6837f2d02049433d84912bce46aa0ddc343068a40020c2c01323e103f607e807482db0e2c58f406183760182098c0fd08f9024e08d93e280fb45848a384cf201101ee8928ffb099e44ea013c0270c7e01ec12084e9076e01f466a865b2b6e024cb3b81148127009c03d807d0c7a335432d82f904820edc9ee87810116024c06d80d30abe005c03c818e812701ec03e8cd5236a090432c80972566022c4fb83b709ea13cc35e845280fb01ec12083b727ba009c2fe860914ba10ac08a80db0abe009c03d811501b2521c1208017094e04ac049407b80f61b0c098807d02da061408a948706f62e14b3b418580f61df40b686710d8604c403e80272a62022c0c28a4301a6043c08680170db10c5631d83d107ae2e520e9c345065e41aa0c2c07b0d861df4098807d0ce246d4521837a82db184c03dc18502da009c18a813100fa005c03d801d0c6e18f4252837b170a4bb404a9676830b01f418a802701b2034c00b83a7026218dc31e84a506f62e140c296770262009c18a82d5030a47dc1d780d300fa036400b83a70c6e18f4252837b170a49fca59839506fa18fc06d80bd01fe198c21285610976074c0298440882b3cfc14290a483a7074c60943ad88860eb20e9c1d30ac9061618a810d021e009c06c80d3002e0e9c03a80db026201f407f86630c7e18dc31e82d5094a54c436c802b00e210fc9768b850376157c25d842700a614a40c243c5802e100416e4315862a04521cac64f049a0dca18ac315004e18f431b8131072a09340d3928c872b069c3264315990204c403e802700fe022c91b91b513ee18fc17c837706f609341d1806f049a0df421383150ac214841c1816182c206121c1c2bd0afa0b9c018431587460c5416b416182c20aca15ec0e723323ee422e917881cf115c073426b84d60e0c1bf8c1484d70dfc5f94219898215148c141d38d6e48445b38c03035a08620c2c7eb182504c612880270c6e074c06c80d3074e04c4478865b01ee509415e81850efa09ac33842bd886e4ad20c2c0270c7a094431b84a503a6034c06c83a700fa04c493f8b8506f21e641d184a7062210541f6413182620614013863704d6074c069825101b20e9c31e84a500fa081c1bc4185804e18dc098818504d71df4128866d0ca1061601381d301b604c41b2837d28a601f431e82510c6e18fc007859f0636111403f8a6d2a52304c2518561057904c601381d301a6094406c83a70c7a18dc252826b030a4bec09885eb25250616013826b03a6514c128863d0c6e01ec0c2801d0bfa11120c2c36506fa08f401381d301a6094406c807d01b618f431b84a50c7e01ec17c801d063a0c640c284450db20f842f3810d14da128c60982bd8832014a135c1d3004e094431e8637094a0af4188831307da129c1f0826b0bfa103c2f342bd804e074c069825101b20e9c31e8637094a01f41d18379057a19b433785db0d0d0af601381d301a6094406c83a70c7a18dc252807d07460de409891f705aa036c31f945305f20f14724894b0a460e52098c251021e043402e813100e9074e0e9863324fd074eada80270c7a094431b84a503a6134c15e84eb0d06003a269c0270c7a094431b84a50cda))))) (q (q (q (ReplayFast.packedGroup 6 0x10c15d86e90db1026e065836080bb016c001804300ba026c279810d021e09340b083ed084e0aec001804300ba026c087810d049a0fb406d86f5025e04141b58ab90ab200ea0b0c00300860174096809a80b705840b3805b00fe000c069810d021e010c1d1801707da0e9c06583730b620dda02dc16100b5061639084fa80b70e8c02d416782ce04b402d4167874605860b08017000617ac086810f00fe009c08283ed03b5058600185eb021a043c03f8161025a005c1f680cb06b105862f580030a52034c06d837d021a043c0138043017a01b400b83a700ea06ac25c86c102c21524963416195e60c041738b26826b120c63b412d804e076a08bc3a50842139a065c12d0b5d03260138648814311c4324409f88424efa045c12b015d016e001804301360174ad381850862028a01dc13507c6133410c403997e20e145fd402380462ed2012c5c506ea1cb43224003884e000a007c007001d008e1808166800710ac001400f8506222a001c0250c4e008c001837f06fa003c21080a3246e46d41a08acd089e112c432811709de008411c86c307ca4d3c25b851f13d61584005c7770dfd000e215808b004a008c00786270006002c1d186f502c22b3408b82390072423c8548ce5099e3f3a01cc00f0046022c21080250c4e000c00583a30dea058456681170472219403683a30dea1b3c2778ce5007200ec8bd916b22fa404c1a48440807700ec8d684cf205900ee1d186cf000e0a1c174805b0f8a56543c58365219a491a005d1250d3227ac89d84cf09863fec6e9913480071084003808b004a10bc011800f062a0e8c36786fb0dea058407f832d211e429c7b38003213209d401d85cf07ee1ffc40388010f0e1e8c3c580c901964fe42f7800b0142027c0e3830b0cce199442d82650c5e0f0c30e882725ca1c0426b932c865b1084045832d22f645ac7d185b7050e173c450432d800e222c54e830b050e566c1b283332215058627792690cf5022e213842b0046058419684210bd646d4045834102c2003c1c441618bd6141c04580250046003c03685d30a4a189c1cd8acd10ca045c11c81610cd20a1c57e8c2b07fe1dd40c443418e1a00b2196c4f306fd08a6a9b84cb0975022e213802500460e8c37486fb06821bd4283800f084213cc27784030bd646d403f808b159a00b4114832d0cbe290c672837b096e076c25c8a3f0a8604d42b08559089200ac18e85048807008c1d184f30a0e003c201448d98b60a021a0c62b06810a46148848c8c5f2194566862b0c5e0b9222fc6f5086f1654b0643859802166c5af432fa33a11747de43179f46117c8b74291a4422acc2458d2a807b33a4678848919dd00962158427004600f40078317004a46d4148837f06fa2ed419780931fd604a48e1432f8dda1b842e283750ca2190a148c2910506429a012c007004a2a5c93483850282404c7e78f531146408218bc023007a0dfc279800f0842028cabb8388807b109c01e4315800e449489c9075050e222a01ec03d0402141a01ec023001e0e8c374803d24d23fac0ab91b500fe04a43278632845f0cbc1a2906883130624117964882cf0b9c64e403d80460e8c27984ef0dea003c210806d0caa00f202dcbf717f60c5c57a403d87461b3c00384372b2a0d94185803d0d3a016c18a803902ce19fe2db94ae807b00f46088317181910de21b869d00720c54220916b1f5611748c54315a2f60c548cd467b804a2a5c0a09595127612dc814465580460e8c27986f5001e108405195770b1a0c0436086550caf342c2418cfa8cab2ee434e8365169519461be872d0e1a05ba327c6e906f62a9419883428c6718cc1bd463b904658321bfc37f0d0a0e344b3463396d24bd230eca4304f5087e00b821e8c1311ec23c821104360d2a2d5c61d174115fe36183748a6f33c4547849519dd008e213802289b319041684039808200e2265d5371c7a132c8d944458eee0b420e5c7770e7102ee28180ba80df45747dc81cb2055008e011800f002e17ac294806f01160b5c314844515910c5622e8fba8047003c00b83150a0e008c022835109e614a416b85eb246e01bcae285890052156415e853b0a92182429b44d38c7212942e544b989a60c0464c447d8a7616aa201ca3f0b1a0c042418b7e862b005c29485eb00de46d491b8023060651a4ac2847d0971008e00b85290bd646d491b808b09b213a443280f308060c4409b8023062a12ca26cc00f002e14a42f5806f011610ac210837d0a0e01b416b8629088a0d84560836906220c3c26c8403017228fc23d8bb90b1a32642a182bd0b96128c2bf9161099e451a304c301178917ae00780a28bb705fc27d405b80b63dcc22e90ce8ba345dc25f917c8b97071419844458b8a1114398872d094a071405745b18d964bd21c4c7c70712163201ecb3b06022be201cc039007a3d3a220c5cf088112365588d29091a35022c4cf1905d650f22bfca3f0eea4d64579456595ee0efc58045558dc21bb41ba960c8a8b07142e6454185ae18a400c45358dde1b52294c00f03b514865d78ba709122eb2283c00f0d81136603f808b236a00ac188837a89a732641738b8a89774624266918489730c3c1d98753093511f616b8629001e3d1432144718b8a1cc42aa446d8e3a092222bc8ef09f5114e2c98eb4888b1924b06862905ad110e2d285068883) (ReplayFast.packedGroup 6 0x2e12034c2d7099201a415180db0145049e15180a281fb06841d186e902b101a616b84c901b601a407e863b06ca1a6207ec0db01aa08840f281a101f901a616b84c901b6037406a80170d26049c21685e500d22e141b285050a0600ac1cc84af02e1049e16b84c901b61a4c06a822103ca03f6093842d170a0aec07e44c9899217441518a6d0d3e0e8c37a856119ca181a34fc1a10ac218ec303c6870c5616d22e8c2d70992181c31d85d118a2530c2ae868700925904a8a8127075d17461b284c90c7633940b385610ba11a660b38a788c0f13c45b4860728460e5c13645ff80b215da29cc731091a1aca264c53905ae1a6406c80d3002e0afc2ff82a307461bd437483a706f6339426445ff99ca1a7c216801700d20d942f291f707da0e642ff85048d3f0e8c37a836502ce008a29cc1a105ae005c34c80d301b205a431c8641057e13e434f84a506f63b74264c4c90a711a7e27886990c0f55c4a8645d18ba216d22d8c6070b611a6631c864105ae1a4c6648017085a29e405182a306ca17940b3851300b201fa349c3970145197e27d865f08ad0ee61dc8b608b0f32dc1778d408afb15f4177858688770b9427d40fb88f611e407d8aa485270a1c1498ada863f497ca69859f09a10b361cc84fa857710b41cc82cc81fb10ec1b580fc85230a4418f82ba8d170e5c1cc84568d0f3144342c5c9007515d628280e90d1d040628c8b97091e04020f6c217042207b229bc0b3296505662118159074e04a41bd449585de32f222ec45d212d0aee15d8abd090a54fa1e5c0f90ae9082e1e5820a820314dc28c8b97092a040233dc45108f1199e6e882648ccb11fc07c845089db1d3427644c5a2c6403426291488ca3092428243458b8a23bc9df86812822141431c85df00fd08fe2b094a905b90586117869d0ca205841a2823e8ca3118c22a865085bb068416e422f845e574228bc1e703c201d223bc72f06620f1c33042fd84560bf40b191f927b50aae15586410c72153c2bb847711a90bf67a082fc847f0cac28b823f22050cce11795d50bd62b8419990fa8847004c21145399fba135c544853901cd197e26493be89a71904269425d8b76504c12e465586a223ba22ec45d1ed9194611f8fb08c9f138c26e840b0d1e1412322c25b240d18ce07487388583005c32082c08c3b0e9c1bd45eb8e7e17aa160c7390eaa0b0228dc70f255a057428d83a700e200bca5945eba116222c8a5446d88da09b225ec5eb097a1872317c28924bd18ae315854b0a92305a315cb6b0a8e2d8a30ece39212d17be2a385490a5e2f0a2f5d0af1c5e424a28ac51522d1174e8438a9d229112fe56f8f39097e3cf2293c5270a7a34222e4d4c3144e17222e8c5d10a7614fc5c945d1972a152467745c987620ebc344955e8b6b20c480645b18da214bc2a48bc08b5f46948d584c322f1166e5e38531178115e600888188433099410c85d08993289ca61894a841b074c10644bd899212f485643cb99ea2e4c1e58cde8a9b0f1c2824123a1da44048b7812322ed117622e90a08a8709fc00c422f845e44320e9c1d3215e0cac88843178ea61d640bf42bd862e14da02bc2bd00ad0c5e18b8b44857b0af485483471f9d100620092608a5326c41c68b2e8a4707942c841e383d2078c1e0450797e20ef45af44d796a2460481984c3203113360958522840308042bc44cba24a130c89a44598c7e017a00ec459003a27dc97d44bba8ea3d2225cc0b1059d08ce119810702123bda22cc01d08b2005c97d86c70bae129a24bc4a525f5116614f805e8403037406a816924c107568049147098a456a0bbc5c90572075200ec17709e6007431e8497054e08040bb8781002e27dc0c7960b06fd00760bb84f3092e0a9c00e4389802a16d200ec01d0403125c22c81770f020e2410086710cb2196c9cf84e90d7e10b21c4c49702ee1e0401386710cb2196c274842d082e508c11d8389266d116622c84978c2e05dc2df866d0f02009c2fe95a70c6e005c34344679402119c0ab81e50b090c3600388368587001cadf4177802e0b0c3be8177092e18f431f863705a2153418686832905125e0bb8496877f29841df8a5282ef184c161406b82ee01aa24fc6170039125e153805e8927296c5198a610b36294a245c61700bd100e201946a88cf07ac9854459854e1102225ca5b171a2982035c0fb00d51106013811a886329d41c68a1c885f31ac632848b14d11046a11826c880721cc437429b81ba035431840e1853603821ffc28108210fde0a48220806300c408d43e583d603921f1c0170ad50f0e77a8f8d051a3d721d2c47f01f64bb21cdc4a506f10e260f18000870b170430d4349868a446a1a0c43902a50cb621d92ec815b02b483840cb81960c8218bc493091e2a5218ac43908f10c2e085853d093d0ba668d83bd17610b9e17584b4857b0d146bc405780ae420a15dc4932649039e5428a4880bb039c15e805d062d022e2c0808b0abd09d61ba801884cb45e454e90a4844b123c2428cf884332a7485184c3215106be7a68459200d06ae8d290f32332048c884414382860504573415b82b62e4c1eb8cf482fb2e5468281af1a1d059e591822482b70f3c0ad4161a28a451c22c8f90825f0c4c0be407f8e621cb42bb405d88ce221202dc215092d000e2f58003002e01fc02e812d07da034c02d810d021e)) (q (ReplayFast.packedGroup 6 0x1cb439885da80c300bc0fc81a70006018404b801705ae4784148808501220a5c31c864100da0afc059805d09da179c0b0841b0ec206c402b81f50722199a0d8c02f034e01b41be813915ae4d64b2840b3802e0df4397873502fe0812030c0850122025c00b86390c8211e423f8061087e084405983cb28ea50948ea85530a2207c2030c29705ae06c438882b10716018436585e6841f005ca3a83fc841b017478c82d68417069c0014097812e0254001420595ba594456b93b72cad07e6210802e83a31dec96441cf97c60ef41778ca283332ebc074c2ef1705032e1708a8a80d318e432084a500fe0582017c2bf00d216fc07486fd005e03fc00c940f0c4218a41378299022a47dca2d80db2682073c6288ce50bd60a540e8845507ea42ec84088911e6100be03480e9005e07e411d86fd003213d431082990c521894221801727460b5c06a80dd039e0e9c0cc85850e9a05641bd81f1042e032a0ccc6fd28b607ac0cc8204839f1bf40e742058b0209d20fcc6fd28b6188427a86fd072207ca0e8d07d22963cb485c85bb02122242074c069005e03a4107877b03a2090427a84f30b0a134c1d141d1814603a603485bf0c0a005c074802f0ef618e430c85fe82232ad40668aac820304240838ef8805f00bc5b48069165201a42df802f02020444a07801700322da406d82d50c321e0c1c8859506ea0da48ef8c5123ee158426880530afa08341054111822201a401786fd072e1882088c069005e006408886f90afd0446034802f06fa1e0c13a86cd083e04420e7c3910c4106661b486988287316427d4111802e16fc2f48443281e0c540a1410180d200bc2a04079839e07447a9404f9e461172017c02f009e036c08a404f80f200bc07f80690b7e0afc02781010dfa47ac90396370bb247dc0169453259616c4088872d0e62183a088c2710b1a48bc86941018e6a1cbc03c80690dfa191203cc02f00f2013c16a91f7249d01e6017807901b6044203cc069053200bc31c82bf0c32181402780170a0a01e420f91f7290e55941f68173096207e4330800d09f616c41ce81a10b6a00ec5cb85190d1a059c080803d04c90406112847c80f301a4302804f002e14142df80e9053200bc06c80d30c32107ca43956507da05cc2ac84fb2ae201e2027c115005f01a4027802f0e224e8c16a81010dfa16fc8f592072c6e175c198924d03ea47440cc849a820300bc00b806905320402017c02f014504be37e820506ae04ba0d8c2d728d250f4118402f809e01a42df82990c3206c416a80d501ba107c1c8865f034206940ca802f052214e402b8a78805f005c017850303e2154c2288d9a82870a440a1406b80d613ea0d8c0690c72013c00b86050a0a186414c85e906fa0b5ca1e841f0c120a4405a82dd18b2050e56b8add2cae1bc4b28404f814601a414c804f002e040631c85bf0c0a1414252831b2b01013e051839705820c8c0278cc900d2186414c85bf0202050c76e845682870c8c0b3894b0075040600b86390b7e129430c87370662059c02b8291036213ea027c2c100d20b5c1cb82430646005c3028505053218e42df8157009e0b9417e8101287a02d426884330b62050c80642fd8646055c00b82bb00ae16c4340851a85cb0b5c00b86390b7e129439b833102ce0d9c1a542c1872229e2118c0b10901088e54d82230a8e2a3a111ca2114722a6c546855b04461d8c11842ab85562fea15dd02b0206156a155ca5118021a5429e8d1482073ee40818f3e82c30cc4160406980d213d4155806902c22da412083b7085a13a433c811882c3028c0b082a283e7055c53c81f30bc221ac56e41f3979229e20b0c161055617220b0c72900d2058412084e9262e54320b0c069057605841be84f309d20d9421683fb14f22b74b28965702ce1a6c35d816309b6119c41c876110f9058603482e504760aec15582d7256218a40f985250b02110c78c837d09e613a4216836506da12cc1fd8a7915ba59442f08059045e0bf4057869b02c2166455b42e585760d940ab869883e707cc92680b485570b9403482ab09e60e8a155c01705ca01a43bd842d05561cb42a642ab885a005c274877b05564b2405142ab8c721904252877b0b061cbc198847705560f1c42e83130ae90b9603484f3002e1dec32082a304d20db40748059015d05c615d82a280d301a416a811502e10b362e58735062d05c60b88399014504be1a8812e82e3028c02c842d059a01a416a8171287a02e478c91e10e36101420482e50af60d7c27d4171859a01a431482d5057e58340518399085a09bc151817106ca0e5c27d840505220ccc53c435fa9520f142b042cd80d218a421683af01460d7c1cb82cc875f01a412780a3085a19041518ddb0bca0b94282800d06ca0e5c32784fa825f0d840d08456824f145c2bc406980d20b5c097812701b612bc1518a6d075e1584315840f0b931bd4a2d440f8076103c2da43af81b629b415180d906ae0d440d085612b8a47dc1d78515894618ac28a440f8b92128a0aec2190bde16ba097c069002e190431c8127038a01fc16b8069024e05742168361002e04bc1888505081e0fb20aec069024e071416b80db01b212bc53682a3002e06841ab95c523ee134c0ae942502a6163436485ae8a9b1a942a64127895e049a264c72d0e621a9432844af80d20aee21681718722) (q (ReplayFast.packedGroup 6 0xd440c782f90ce21a3c32d8571003615e4227810481fb080413280170efa184c27c800301f619c4216865b0ae22e1400880fc83cf080413284f9000613cc2b094a903ce0a463be86130ce210b432d869684cb00bc07d42218442343c2a38cee844314ec29e8cf484030e6407dc01705ca080407d8326840308041b1801705ca099410080a306460afc00b86190a3a338c0e4855109de13cc1508253054a0d6c0488129096e221c11080611d660b5ca79805d05220862100c30f002e0b94100430f861e005c17280a2861f508427c84f309de18642a881c904ca005c172842302ae110c92f8eb308a23acc1548253010a024423c82510522418418785ae84cb005c13282e58c7a18dc30984fd09d50996279826506c60802132c5612952155c5b48443002e099419b85bf09de0b9219bc1c909de497ca5242658ac207ac05182d7017209940948588865744248ae832b21490826104845686671d8c2b283bf0456061c34a96610f55012e31c804a864f072409181ca8643421c87e832722390c7e2168b8500390c5e104868a817707d48e2814901750c562aa945a861f149c68785311a090c2e8c68f3f214a12748d442458a7614bc2a38d7683072a6c0c18a8c824718e439a84d880f3091403c8a9d0245083ea11820e849b093426442fd804e1512179c3cd18c50bc631695f084a309442b7424f849e0bca172c12b0c69080e11c8202839b09340e641d984a207620e1c71b03850986024826085a7171422342cb802e1412164c30b0b350af62df8605071d0416082859724bd0ac6056951520c10a56302842d0bca0a8a049c09305960b2213bc4a30466124a138cf551f82131c7df42538842061203cd1470a1e420a037c07900dd07ce08481071df9061620f82a8806f08ec01b40e38776287a065c6290c164cd205ac77b0a9e0f22049c2d3059100aeaa9802f0196024cb3e80a3012600ac11d80cb002e0d8c07182d70c520d6c187831328d209c405a80b1003201d41b782a082c3167c36396668057028c065835b0056005c189827081c70fdc06a8161053d01ae265913a8057028c0358093019607cc01582d70c5200641ad942102920afc1378265054202c41b78517030a0a4402e827716820c140714185830a4b9c3aa87d2830b06141ad402ba84205240a8801707ee079406a81df04a600ac14f80010c4210b2035c0cb06b607cc049940f0c4e16fc03582d7061e50f2035d1c90292054400b83f703ca035490d82a107be01ac0154277a1523ef48ce88a322f907ce1b180cb805e07cc53c80cb27922b72132c38b052908060568a788377435c60f40ad815a066e0cd81bb04ee3f1a0ddc33b06723f5a056c0ad037641ec1a38fc483e700bc0f94133846e080486b8133011e020c01542118e9a0c5a0f9c21101264bac148801703e6028c04c8201029605141548059083e01820f9c09304224bac15e90610522190431c8017014613ec20281f3063607720c2c4fb080a0612108ca79029f053c61e833b067e420a0fcc0031c91024e04980a2829f30f41a49074812700bc0a782b10126055c10881f883e712941c784390c0a09a420385e6812713c404c82b1002e00bc04982d50c520a548308265053e0a9425b850500b20dc418d833128d202d425c803a8127026415881f3005e053c172844d00b20aa4655809285cb12ec16b42e18a120ed2158c14f14f1024e1488092854b109421382a883370cf419b833f201d06461ee807c829f00bc15882a5005e0d8c0cf814f0322066c070829485bb12fc79d42c19df23bec2618efe856300bc00b95ff04e314143028270855f129423a41f383e6028a102c15b0bd507ce27a82af040a07ca157c02f09ea0814152c3631592012402282958a820aa2138c26905410816017820506c6190431c8017094a472c27a8303261651a2132c605048709a41524205805e13d40ab820504235a041088add070e5942118c1632c3508464d8821105e20e3458c4211871a2cc2102ca7903f32b742f0962283e32d6455483bd149505ce64a82ef19e105560b9815523a20aba0dcc36906e906c69d18b12833b4e3c16b40fb8c32028a017c021084a00ba078cb8501f502968438f9b22d245542dd80a480f301e4078402f805e028a023c19d234a131c815402f8042171c95e804705460e441b2802f0d31067681791a7098246aa082d4d303720c7a05bc425004100bea108021805e008414e820a80d316043c14021805e069c017800307320084034802e8167085c23f80b6804302cc0104061879611fa010c02f034e000c14b802105ae04140ce836700c2110c0d8937b0122021404b801703f2197c0f9850304760eac06a867b078100860ce802f034e01842218003020a024404282d5069a0c8401094688363024404284ff0252540c1c5834d01aa0b5a082c061088606749bd802f020a059c04b8a78820b067401781a70006024414b8097002e07e408282d7199203541d395e30cbe1d342334105834e000c0428297012e162423c82e3034e339422b823b0209067601781a70722000a038c07109990416082819c82c30244520838a80c30184059c02f034e0e64001406180c200bc0d3806980b2000a030c061005e005c3bd81f9034e000c14b806880c300bc0d38003052e07e403082d50722197a030c02f034e005c31c864100c2) (ReplayFast.packedGroup 6 0xb5406a938f08a210b45c28a6d0076318410b811d02f601e40ea8245035500be17c89f70aae52a4a52801526ea196c2248257078a0bd40ca80dd09520f2a002c00106a60df401782eb29361574228805105f20ec41d982d5042e001408e844b00621052028c10b059100be1c9802e809f50d4216403b8dea115a017c56100020d4c1be85c5002e1bd427d804f28220d1420c84c503e2128c1ae85ad0922105200ad21b0b15000601780010c7e00aa000c01501fa000427a8003005e10ac02e400181fa005400086370c7a00bc01d8003075a13ea01dc19f034e0d8a00ac001007603f400b80150bfa19bc3368653094d0056000803b06c203f431e8017002a1e04189818e802b000401d836301fa00bc00b839306c218dc31e84fb04222b04189801500a1013e09282070565011e95e8013271e51a201dc01701fa00ec2fe84a70cda19bc30b942100020c8c31b863d057e011c02784f506064c2c14484a50aee022c095820d04320b7425e8a9d02020a1452a404f81fa00ec336866f0bfa5084000863d009e0684031404f802e03f401d85fd094e19b43379421000218f401784fb04aa01ac031836b08ad011e00b80fd007617f4253866d083e19bc30b85e9284204e400083230c6e18f401782bf038e05340a8814915c6018402384e9266e08ec761852503d60784a6994c900c60df41a884a50aee51a41968701013a0dec0af806505fe013c0888a24809f1a7402785bb018e0a14160406580ca08cc2b2822b030e1ea44218067066630a461188831811019e6138c31183a30541838c0680cb296450d80cd14bd018e1ad81d90039011e0a8814d09f6011c1fb812f0039011e16b815523c252a42ab84ab099900ee07e9421007613d42748cd5085a27542bc806300ce049c99b403b8076011ca3a930b015602a4167960e808f00ec2b09421000200bc023806501060684686408385ae508427d95a106a2162408d4065808e158415684f103420d6c72484b70a29011e0b882a8807703f431e8637002e00bc000814d09f6084401d83f70caa0a6a01dc01701fa18f40008151029200bc0a684fb0076576433a961504e6142201dc2d7005e00040a684fb02f200eca109469287a02c428b811a807703f4000802f029a13ec31e8637075900de1d395e3063a129c1348050802b102c253400583e6040a000c0a501fa00dc27a863d005e13c4000938f28424af42138419084a0044009801506be07d4002804702ce088407d803b0dce12d42bd8c50808f27dc1b28a6d00a20c6c13b403b83ea088407d804704e202cc3734005815a392407d4001806e13c405280fd09ea18dc31e802f002e0004215819f011e069c04182f9000a0b540998561017200ea002c19f034e02b41108193034601b400b82d7017a03849d1850300ca084c0758005017312dc3264005815a08843a180e704d60a0c6b08bfa8003005c07e863d0c6e02e401b84a5034213d400085fd0276129c09586890aae00ea000c01701fa18f431b80a5017200bc01b81a5094a06540d084f109ea0be4216800105aa08fc01d8229096e0a4c0b380fa80030b5c5c285a1096e00042b0803a800300eca548557028e000400281e2817303f401b80a50c6e18f400b831f0bfa19bc33684a704aa1932059c1072cd5029601b80fd0c2e311202dc0990c2e06841544037806e00bc02d83a280d717f420f866d0b1d01960c18a9480b703f430b8037005e27dc02d82970842014402e814280b703f430b8017006e18f4151805b09d233541b2826713aa10d4216938f257a0b5c009801505ce54f202dc017005e03f401b863d09f6016c9c79421257a106400982d701fa185c15182f904de00dc1be801706ca09a49df8167094e51a42c484a1044212ac1d98557036e0aec0be80a52cd612440ad405b8c2e0a8c17c89f7052a10b425384dd06ca1a3a01bc0fd005e00dc1bf80030c6e005c035801d00b61e0418f85fd0cda129c12a80b300ca17d2059d2ed0039016e001805b09f501ae9c79421084a17c40568e4914a1016e31e8637002e084402d813b0bfa107c28481dc80b7392421684dd080a05ec035403781fa185c137863d005e0afc15482a501220be401b82d500b6055c66c82050562083c05480ab136204741da822318a20b14294848700f9016e30b82f9055202440428253002e03549d1805b0f02335411d93030261016e0ee84fa806f03f430b802f002e00dc02d805d80b2335202dc61705520244152826f057e081416b82f9010a094c31b84fb0ac2016402e820d016602e428f84ad071500de16b80fd0c2e27dc1548091010a0a84129802f002e00dc27d810503ea016c2ab84e7095609a42534037802e140c3c0803726060b8c11d84230399041621193f5022d03f6017802a81f70aac4d8402f81fa03ec31f802e81fb1b3c15f80170402099431e86370c261df427c84f3000603f49c79421257a106416b80110026063c338859f0cb62a94a9e8a6d038605ec2ab830b03ea2b6207ec20104ca18dc31e80170efa184c27c800309fa13bc07e81050ce210b432d8571170a019c0f3411b80ba046a0f3c37b096e00ea082c2650c6e18f400b877d0c2613cc2b094a90aae080427c8003031e19c4148859f0cb615c40f481c3003651a207ec20104ca18dc31e80170efa184c27c800309fa13bc07d81e701fa)))) (q (q (ReplayFast.packedGroup 6 0x207dc027000102ae055802081e704b4ad340eb804e109400240e18002037606d80be81ab025c00040cf8eb211c444f40cd84de07e2063c6f51db9020e51a80270105030e313846e817f00749808003022902e60108648816f32e465b8489196102ce043813f010502c604b92fe8157009c01d40a397060bb451e409d80ae04b2047c01d09f5015e08a8057003a009c02480170722023c14c80ab0ada19240f584ed02b1023e1c88057003a009c047856d0a02192411c81eb03a2521c1518e3106ca028c1178090811f0e4402b801d01b6055a02bc08f013a02ac1c880270e8e0fac02b409d811e009c0558ba10c921dec1c881b9013902ae01380b68153001cab08c86814b090497f409f8c8e189c1a0408f822a023c1c8809e8147001c023409f8546009c1b2809d82ce0242041c007010502560138084810f001c00e80272af1021600380cf18d9019600382ef16da0ef461a40298662156426f8028803b021c013801d09f202742d9401d803a025403295b501b6034406b823d0ad610040428498813b007404a80652b6a036c06880d7047a005c2b5840103fa021633b80f504c1007600e8065013e56d200ec1a109f213d4043809500ca56d406d823d004e0e748fb93171006015c042801c80af001c02b4087812a019411e8087029a052c0a2811507c613dc1304087813a019406d80870259027e06d812c810f019411e839710ea027c0a58145010e044c0b5825f01b6140204fc065047a06a204ec2b500c90246003852c810b501c399848c80cb024404295b501b2025400b80d3093208f404f8091010a56d406c8095002e034c24c8169013a08f41f48064813f0edc234409d89f213d404a8085057e08f4013931701124be41db91f7290e03cc048896f089a19ac8ed83e9054a027430886050a6e00a42ac80c30d661414830803d02b90276121936080c301540304091812a021408a808f804e008416a819c81171cdc0914085812a04b408a823d072e25bc08c948701e603d4226866b2931020eb178b7880af011c02b852c80f346a479f918d017e4292038c01705c1019eaba8bc480c70f6403181ee80cb0dcc1bb85e3256500963a9874b004901862dd954c807b00f41128656808f2f9c08f8135190d00ee0009553000b00c4002829d00021d1c338877900ce00c4002829d00021d1c3388779052e00ec66a8ca1000e27dc26a8091013209bc00b8071020a027c0bc88ef00ba0c3403580610d36019402381410842407c1238fe080cb34048be80650a160cba038c391006101ae00395f2807700dc018803b000a0a74000874880cf17143ec827c807700c40028297000200ec03385c5198a1cc439b8edd07221acc33e831680cf00ac01dc031000a026414e803a80cb03940f48590808f011c584404f8b8a013a031c3d307a9001600280378002554a002c00509de00c43be93030c2e00dc95582a2806f00c430b842c800b00c402c8031000a1de498c400580021f64018861706fa018c3c0842d00ce4dec151800500d613741b2800700ba0c3403082dd0b5e074c0324005806200043a5842d00ce0a8c3ec937b0aae158403582b7080a13741b294a702ee514c29b8329000e0174002803680d70e5c27d406782e200c2032c109242229c2031c0010fb200c430b80171e1a063a030d5a90a8e322a02ec00728cd014607280490a45013e2fc86b2808f2c442488a1c806f299c5388a77031a29d2018c0012b4d004e19a8258800b07fcaca4001802e0004002801300621cc439686390b8a193424b86830ca100c600983970061004e00080050e621cb431c863f002e004c01b85130c02092415080a2806f005c0008005002600c439886390e6e171401b82bd0d06013a01bc5c50c72011c398873705521acc3408683013e00da023c639049a1a9415e82a08027000437a8005000218fc01085c5002e011c028938f257a067476e853900261624a34925d042e106423d40518c72171412686a5257a0af404882a2808f001431f8021000218e42e28017094a0e8c2e2824d2b06011a027c197006f0e5462484fa80630014017c63f0145007627c86b0800b001418a8000800b000400286130cde19b41ff401588560072002c0050c6e00042e280170062013c35881f709f2005495d842300ba0e2c0488421006d005600085c50c6e013c358948300621df49818683000a005c279877f16860afc15482a5002a021404880710aae06fc017949b00a2314419080530ba50176358877d260613bca8682a6809f00c40028637000217141548099002e168c1d6803b80ba13ea018c005000200c4a41868302c100c60028001002e00ec018804f033e0c7a027c0170002001401d80310b8a13e460c835880771714a1083590d061b5c60c40318006001418f402f810a00bc0fa400580021bd4002402f99ce140c06a813707150016002800107221ac2002c001000a0d5ca404005800a520400040058002005c00285fd0cde19b414084a6800b082c00083530c6e171400b80050f0233544fb818f0cb61a043518015005e08ec7618ae321ae06ec01880dd0c3900be17c8781005e0bac1f3402f89ea335432c8781002e063c4fb802f0abe0824018cb85009e11b2017c017099a08540e08799082251a2002c00505f200041a983230c6e171415f80170dea504401781f51d66) (q (ReplayFast.packedGroup 6 0x46e42e181228103036c00f80b125d6009c054814726b6043407a8081002e034407680ef0e6e080a077c007293a07ac38a852d0a760caa076c0db025a001c058810d01ea009c040801701a2035c02b80ed04a21c54192852c81db036c09680b1021a015c040819100f502c611c80970231020611c80b125d602fc06d808081d3005c07480ed0d421cb40ac40ed81f603a42e2877d0dc20dd432540e9a71e03a40138c9b00761542074c66d05ee005c2fd85bf01f6041a06fc5c105020e3a06ec027017102de00b80010225026e144862f24da137c28680ae811b104c17b4081800e011a01fd42103e9005600b808d010200fa007c41f084a003c00a405980b24c62042c235251100ce62a803310bd013609e8004809719743938082807f08dc2b9401f824a007c01f8085009a04c400e876f016e0e34116804b01da1aec0b18c3b02e603740cc81490706036406986911592015c00b81fb021a043c04d83a0809700fc042804b01c20662025c04b007e049400f80590d9a037c29f85330b0e1dec057870f01d1012e025803f092a352206fc1c7003e00fc02680b70ede04940eb80df0146574c0b940ed9a6a0bbc65940e99a7a0bbc65a40b7807e04c400e94a2809700fc098808501ba012c07480b6809700fc098801f009a007402582ef220e2cea025c01d220e2c7200fc01f007f009c07d830c803f021409880dd0262007400f82ef167600fc6788baf027a0f3c0ab8004807f049400f82ed05de005c01f804b0b5202de09880dd175d012e00f82ed05de012c05b8131003a2cea05bc02709f22892025c01f05da00fc0928017073e012ca17877d0c2a177407682a106ea09a42d3404b803e0bbc09282ed007e009c02583d7044e0e7c361813f0a9603bc68c8d9f016e1ec2077c39f02cd02de3f481ad26724cec38282db06122ffc0cb85691a69012e00f82ef05da0494025942f0c7e2ada025c017004e35243bb839f0d52071431c86410096180c168401f824a0414098801d163a001c61b801f192a13cc05b838101dd02de2798cb90ee6007458e80b7087a13bc5c18231196503be09281050262007c64a801d163a32dc3ba80ee824b110436040ef89de03bc6594105800e03ec61b400384de29b45de800280430ae4092400f8cb60e92002c00f000a056a007c13720060014000802700423fcc0078fc680ab051c0ce403f800e02545344005800a000404b8115000a000407f80971e0a00fc7e3800707e616f40a58105112201547ed9005018b094c5c24005829a4024002900708aa00fe9c79002800b0534313803f20061184806941d018a402c2618004829b1d1c7a69009029a118c2329003201a046c004842502d327dc198414b8076025c782814b200a015407f90031f8e16f4082414b829600ec01380210129052e01d80270042025c801864902d2401c22d814b013905a60138649003a402423184611e9a4034a2994250a9e1cbc20284730875059e00b86c30f4e34347f282690d561a8c27240ed8bba03b20b0c4130aa1057e39b831482bb1b4c00240fd81fa03ca0adc095061905662e283e102dd055600380828167009c059414d835e4022093c61b0042114a023c047004e049a03fc5c500fd052e39b900c8293051c16b406780ce123c2418bb6828f548c05f414597962bd20a1c2a3074505060a080730c2e02120a0c07301e504ee37e85aa80e718fc0398021026f4e3c081c0bf000101ce0008073020618e404b896f057a04d605f80d901a606fa081c001012e0aa4039c63f0d81017e300852a8083005c3208639000258cc00e82fd01b6036415e800d159100262e39484800b40bc039903b000a017c00480212002406c7eb80410b7a001c08182590f8a1e2c3349471203e066c1b1825317f901ce02f901b1fae01042de8007020609643e5879b08563c2c817810900e6015420f901e801340bc00481031fae001c02f901b000a04d44454009801240ec09b8103000e00141548bdb0cd240ba081cfd7050a0a1c0814137800a076c09b809700ad04de01d805f884a017c2138f0a80bf04ec81d80070832407c40b8fd6800b001407d805e800b185c81d8007026e3c2c01386631fae0aa4080901f0832001209dc109205d04de01380010011004e02085b7000e0a1c00941039e1610ac81d4009828609bc0a088690f0e10ac81d813b2036107480f85cf205e025c7eb8b3502063d5c004846b026d050e0a0886f0f9a21a43c3842b207604ec80d841d203e40bc04b8fd7000e0a1ca7e8a4d0012121c0b64141885640ec09d901b083a407c2e7902f2a3a3f5a09dc097085640ec7eb83f3008200ec800828b084240bc80f85cf020504de81380438086551209ac4552426409a099c19703b2302a098d42f060a2d02097d38f007504ae2ce85930002009c3214127885e049c538848314d5049e243849118e9049623c82f108f5048e02b82a8823f009c62d8576813f009c04f411d85f6357208dc6270bed038e09f814116bd028e051811b05d2038c31f81ce8147028c01380e917c5046e1eb95de82271cdc06287d91bfe188c089941a822f0d8c1ad804907ca07ac00e888682271714083816e82231994a64410b87124af2083c62505b1041600382852a9901de14681bd030247f403b4103800e19fca8e41018b6e0a34201400b8d86002a07ec003003a) (ReplayFast.packedGroup 6 0x9c2b382b1004606fc15e40418b7e025c013807d0016071404080e10c72005c02a80870ace0d8c1ad8129008247ac04595070735022e00e960e808301040a44087802e1d342eb80df09d9020603e81c50b7e020430082f70ea6087a040c0270b56020403e800b03a20074043874d2cde01f404b801d06ee0c4400a81152c1e0d8a043c605010201f400585bf002e18ca040c07d001607440e285bf003a009c398872d0c8a02c427d407d804e192400e8027017e036406d8315159101de29281d10b62530c051853b0a92009c29281d127a101d6029801e80df103413c406d8532184430f4065aa12012202fd3a305e5016e04380ba801f185c00740558c1a017a024c0072b7901160248001008901269ff803a80670d8c0198ac8808b0114079955318ae01b430b87610ef21df43c080ef000e56f403581390176012404180812b520622024c38d26a901160799553007b1d1c98c4035804e032a019c0330092040a019c033006a068401e8ce5008a0e640794045817601740358015000e2c3c410830c807b00cc1c880f2806b00cc0798045003a015c1ab8157002a1ac43798974806703cc02282a90c2e554c0228049022900b63618630805707d403781548053034401380bf271e02e2005c02b012e007400b87350e5e002c31c8641005a022c27d8055056e05fc108802904c6062c08f885c805b00ac00586410c7200740138015002e1cdc20f802909f6186402f8157015a008a014c1470e5e00ac0d886410c72005c16681dc801700ac00e80270e6a1cbc00585bf04b601d417b805a801700ac04b8027002a005c39a855908a6002c9c785c702362b4497184cd0052042a005c097022a025c21680270bf2051c397802b0362007400a80170e6a1cdc64680ad00163c54271809f0b9600f407483d100f9002e00e802b0e6e002c27d402b812e0074015801501fe1cdc27980b509d2090401685930b2e16fc2e38641096610b42dc8c8d022e02b44d88a8909ae039c03b815c805b1cd439b872f005a18e400a801d004e02fc64680ad022e0242016c4f3012e009c00b864701360154216825b240e04d41c7402b8e6a1cbc016802b0066051c04b803500ca026e1208097078e0294021c3b71d9900d60168035005618e43208017011600cc00e80e109f60b340ab804315da0bbc2f94065833a10b2019c0010057005403280bd1efe00b47c680350e6e00ac2e3942127fe1064a5a80431dea3d740568b3d07863e0c7bb82c72b2e00ca015c73700ca02f47c78f810056130c7c4402b817a01947c08035005a1cd439b809b01c600aa04dcf8f0aa2026c267804281c71cd400e80070e8e03ac04d8b3c817b039400e8a812c1e038a04fc097013e1014ae14065802a1cdc01a8735005a019478a802b017a038e0598042817b00740ab86cd0b95019639b802d001602f401a8737005600d400a8453005a1cdc07f801d028e13ec04b858325c616e4927842d284202b459e83f10dbd00d631f874702d200b6016861708b100b639b80350056107c071802d028e10ac21287350e5e096c01a9207002a02fc8fb9453249e050416280ed00ca2e5a076c015003a2cf40208c8c80cb02fc0a08425083e038c0169453058a051c21591f7249e005400e87350e5e096c01a92070e6e0194165808905122b240ab874281c71cd4397825b07f200d630c86cf002e1cbc39b82f7084a13cc21584f902c219cc0768035000201d201ac7370e3e051c0e2803502ae010c576801f0602123c0718afa81db16fc0709624806b44ec892807b1e52055c01a81eb069e053c12e907481d71b740ab804281d3055c36e824b0085035e000800881ab4e3c21381148197005432440c7800a298c0a240c58002039205dc0072cb5010e7fd80431fea109402180c71fe9010e0038fc50b7a010c781810901762244ab18fd9018a3fda021c0431fea10a4063404381aa03cc1378007012e3f144458ffb08c611547a580431ff1031e06384271e05031e0038fff1ff619a420c8ff702023f1205dc285051e3f12058cc0b04d204ca057c0fb010302040138007086201ac1c682c28103005404085a50b2e03ec3254081802e0df436b861301f6127a007c0eb001d01fe02b829e80eb1d3c3ac83751741019e28383cf077101461a9801d018e1704353809706ca050a027c0670a4100fe9c7803e805f005c1f04015805e005402780d7016202040288747001901462e2955301d21aca00ac04f002a035c39b808125d64e3c0288ce700761cc42e286a9002e0abc2ce862300b704cc27d4051809e035c97580150d5201440f281df2cde01d2028c04f01ae1cdc0588081043601440b2404f802e035c39b85c503ea474402d804f26b6527403f835702a20e541b9862704ce02ea03fc67d0eb21714396873104f61aca02dc0d70e5a1cc40588747015d013e06b873723a207d42e280b10102005c31493b3046e013c34183550252093c03f84a529ca177c01d8378809f02c4065401589f2035c39b81b5016203b400a805b009d00569378ce702ca0052077c1a101dd03d610e873c81df067c15440d781ae0204015802f0c2e18fc0ba40ed810204ba06bc02f01c21ddc3a3931901020384aa940d1a84200ea017c02f0102569a017c081005d02c60408000815307240e54081817e035c040883301b604b404080b1021a))) (q (ReplayFast.packedGroup 5 0x6404b80270006002c2e3800505522da40a3801d28424af49c782b5015a0d8c00892e304da01c462880c68007001404b80190006009c0058b69003a10b40118033082e4aac008801b005a13ea019c097085a0aa4206826d1815008e12080428007002c0018005012e009cabb84e10859000e00c80230016025c00282a9004e158c2048019000a00cc04b80f72492040ca438003014a036406983ed06e6094418c8121015a00e2019c005012e009c07884e10e51002e0118033002e0064005889f119a190431c8005088a006400581d1011d00ce04b80230c7201cc00e80e10032002c0028147020647dc9c7921b249e0aa4066803300ce014a011c0050032009c16f80230c92002c05440238046006400e8035000e03a2011c019004e19242fc800b03a2007427d8005013e00fc3e380230082007a011c0190016008a020c047009e1cec08e403f804e192400c800b03a2007427d8005000e025401180830a92457489b91a923561b4c3954023800a025c11c803f068606cc037842c8033018404b809d028e010400c80170e6e074400a85c5000a025c0a3802701fe1bd42298647019e17e40618153004610649c7937725c60c8c16985b100f2024c02340238032009c061873701e6051c028872d076200541c883f100e900660138649004e516c00c8017025614d200cc02708bd001600c85bf012e009c00b8023000a015c13f806900aa109409340698032009c04b800500ae150a002c42500320374011801906ae0d4c3798691002e17a40a381c50e62005439b872d0d4a4a442b381d104b6141435c806901660012034cba30fee01dc0424023802e009c00c80690de610dc0118051028e4a4439b8015012e521c03686390c4e0fc406a807480d3006404b8057004e04ec00c8061828e01060ce80aa8047006400e83a28033010400c8023001602fc0308069002a4e3c0a3801d02ae1a141f84069804e006405f92130046002c9c780530281018601380190046002c02087310e5a033c07a40238192006602085bf012e051c00e802701fe0afc011806900321d342eb807d240e17b4137808900fe040c8fb8643281e036c9a08153056231441f78061033a055c00f8005058a2bb4242852880c345348b08f3300c2420a03ec0690d860062034c0230b7e009c2e64019804e008c2df8019002e190c22182750c4a023403440198082008c0a3801d0032189c03e8081084a055c34380748103036c1a1407d8c4a169410e937a8033008c01380188047002c31c807d010e008a03ec0bf01a603640058639002e009c44f85d508260ea40df8384804702fc06980d90c72038400b8041003a) (q (ReplayFast.packedGroup 4 0x1de406b87d91bfe10b402280a7015a0052004c00d001e0034008865b08fe03e466680270cc6001400080210ce203cc3bc82a900120e2c78480450222530c00581ed009500360068027008a004c006842701fa185c0008027000a1d1c3a48059013202dc9b587790ac202bc03d401586c60172009c00d01fa185c21380010022001400e801b28a6026499b8019004e198c003804905f202bc00a92e70182004a00ec001004e039400dc00d0002009c022802a801b0034000848b085a00462108011000a061200cc005224a0f748a34013a0ee44bc0099140801b1094213800500020aa407940058002003400a800500363c6a002c0050b8e003400a80010fb200640138017002200bc9b58ca1000e37fc00e8107003e0df41cb805b00d6012402e805f00ca564c2488a76803b0e44008400d8002001400c8011001a109c53d400d803a00a400c8027018a004414b8391072e018c11980070106299450e800d14ed007600c80110ef200f200dc5c70009006600180368023000c018400d87b60132005d15f228e420c009914c8003000c00040058076000e06a8003000a025c00e8027085a057c0058017062a1cc4396863903a20f1c28285130f5e0032005c003004e0354002809702be10b42e2801d004a1924050962502de074427184fa8007) (ReplayFast.packedGroup 1 0x8003000e5544000874700020014004800701e64dac0234005800200440138017000a196c666800f0ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38687 : (runProg 6 (evenMask 217) (s38687,get4 s38687 0) p38687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h82 h87 h88 h91 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s38687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7117,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z5234,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),Z6167,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z175,Z3860,(R (R Z7240 u82 82) u94 94),Z175⟩,⟨Z980,(R Z4807 u87 87),Z980,Z980⟩,⟨Z2029,Z5408,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4118,(R Z7590 u104 104),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z4936,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2312,Z5574,Z2312,Z2312⟩,⟨Z3124,(R Z6731 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z579,(R Z4324 u87 87),Z7756,Z579⟩,⟨(R u32 Z1406 32),(R Z5090 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u108 Z2492 108),Z5959,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3298 127),Z6972,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R Z7145 u104 104),(R u65 Z28 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4737,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5301,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2719 49),(R Z6212 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3883,(R Z7271 u82 82),(R u1 Z199 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4843,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2083,(R Z5430 u87 87),Z2083,Z2083⟩,⟨Z2992,Z6556,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R Z7642 u94 94),(R u1 Z415 1)⟩,⟨Z1286,(R Z4960 u87 87),Z1286,Z1286⟩,⟨Z2345,Z5694,Z2345,Z2345⟩,⟨Z3196,Z6776,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z607 108),Z4374,Z7807,(R u108 Z607 108)⟩,⟨Z1440,Z5135,Z1440,Z1440⟩,⟨(R u113 Z2532 113),Z6027,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z6993,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R (R Z7177 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R u79 Z793 79),Z4762,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,(R Z5325 u87 87),Z1894,Z1894⟩,⟨(R u118 Z2797 118),Z6280,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z261,Z4002,(R Z7352 u94 94),Z261⟩,⟨(R u24 Z1077 24),Z4881,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u42 Z2143 42),(R Z5485 u87 87),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3050 127),Z6607,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4234,Z7682,(R u42 Z475 42)⟩,⟨Z1304,Z5030,Z1304,Z1304⟩,⟨Z2362,(R Z5811 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R Z6868 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4492,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,Z5183,Z1505,Z1505⟩,⟨(R u113 Z2569 113),Z6071,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7033,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7215 u82 82),(R u65 Z126 65)⟩,⟨(R Z939 u27 27),Z4783,(R Z939 u27 27),(R Z939 u27 27)⟩,⟨Z1935,Z5361,Z1935,Z1935⟩,⟨(R Z2855 u87 87),Z6436,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R Z295 u102 102),Z4056,(R Z7435 u94 94),(R Z295 u102 102)⟩,⟨(R Z1155 u31 31),Z4903,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2219 108),Z5528,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),Z6672,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4282,(R (R Z7717 u94 94) u104 104),(R u15 Z517 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5061,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5854,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3264,(R Z6907 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4612 u102 102),Z704,Z704⟩,⟨Z1659,(R Z5208 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6124,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z7067,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R (R Z7121 u94 94) u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z737 15),Z4708,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1798 100),Z5257,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2685 100),(R Z6184 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z179,Z3866,(R (R Z7245 u82 82) u94 94),Z179⟩,⟨Z984,(R Z4811 u87 87),Z984,Z984⟩,⟨Z2038,Z5413,Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R Z6519 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4126,(R Z7614 u104 104),(R u24 Z372 24)⟩,⟨Z1235,(R Z4943 u102 102),Z1235,Z1235⟩,⟨Z2321,Z5580,Z2321,Z2321⟩,⟨Z3149,Z6742,Z3149,Z3149⟩⟩,⟨⟨(R Z589 u44 44),(R Z4340 u87 87),Z7767,(R Z589 u44 44)⟩,⟨(R u32 Z1411 32),(R Z5098 u87 87),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2514 49),Z5968,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7152 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4746,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1860 100),Z5306,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6231 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3974,(R (R Z7277 u82 82) u104 104),(R u65 Z221 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4848,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2109,(R Z5450 u87 87),Z2109,Z2109⟩,⟨Z3004,Z6568,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z440 65),Z4186,Z7648,(R u65 Z440 65)⟩,⟨Z1292,(R Z4964 u87 87),Z1292,Z1292⟩,⟨Z2350,(R Z5792 u102 102),Z2350,Z2350⟩,⟨(R Z3201 u54 54),(R Z6822 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z612,Z4402,(R Z7827 u104 104),Z612⟩,⟨Z1464,(R Z5159 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2536 113),(R Z6035 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z7000,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R Z7184 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4766,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,Z5332,Z1912,Z1912⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6316,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z270,Z4028,Z7359,Z270⟩,⟨Z1082,Z4891,Z1082,Z1082⟩,⟨(R u42 Z2153 42),(R Z5496 u87 87),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,Z4244,(R Z7693 u94 94),Z491⟩,⟨Z1308,Z5043,Z1308,Z1308⟩,⟨(R u42 Z2366 42),(R Z5815 u102 102),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6884 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z677,Z4500,Z677,Z677⟩,⟨Z1509,Z5191,Z1509,Z1509⟩,⟨(R u113 Z2575 113),Z6080,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,(R Z7043 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R (R Z7220 u82 82) u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z952 91),(R Z4790 u102 102),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1950 u54 54),(R Z5385 u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u24 Z2878 24),Z6455,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4064 u87 87),(R Z7441 u94 94),(R Z299 u102 102)⟩,⟨(R u24 Z1188 24),Z4916,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5551 u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3107 108),Z6700,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4294,(R Z7729 u94 94),(R u79 Z539 79)⟩,⟨(R u91 Z1371 91),Z5070,(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5858,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6913 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z712,Z4632,Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5218 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6132,Z2647,Z2647⟩,⟨Z3589,Z7097,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7129,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4720,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5281 u102 102),Z1808,Z1808⟩,⟨(R u100 Z2689 100),(R Z6196 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3874,(R Z7251 u82 82),(R u100 Z183 100)⟩,⟨(R u24 Z988 24),Z4818,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2045,Z5417,Z2045,Z2045⟩,⟨Z2965,Z6535,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z4134,Z7629,(R Z400 u88 88)⟩,⟨(R u91 Z1264 91),Z4948,(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨Z2329,Z5584,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R Z6752 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4354 u87 87),Z7783,(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),Z5103,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z6982 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7159,(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4750,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1873,Z5312,Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3982,(R Z7291 u82 82),(R u65 Z232 65)⟩,⟨Z1057,(R Z4872 u102 102),Z1057,Z1057⟩,⟨Z2128,(R (R Z5473 u87 87) u102 102),Z2128,Z2128⟩,⟨(R Z3014 u106 106),Z6579,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4194 u87 87),(R Z7660 u104 104),(R u65 Z449 65)⟩,⟨Z1296,Z4976,Z1296,Z1296⟩,⟨(R u42 Z2354 42),(R Z5802 u102 102),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u118 Z3214 118),(R Z6831 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4414,Z7841,(R u15 Z634 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5164 u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2541,Z6051,Z2541,Z2541⟩,⟨Z3451,Z7010,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7192 u82 82),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z4770,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z5338,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6339,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z4038,Z7374,Z275⟩,⟨(R u24 Z1090 24),Z4895,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z5502 u87 87),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3075,(R Z6632 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z502,(R Z4254 u87 87),(R (R Z7705 u94 94) u104 104),Z502⟩,⟨Z1317,Z5050,Z1317,Z1317⟩,⟨Z2378,Z5826,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z6893,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,Z4512,Z691,Z691⟩,⟨(R u32 Z1513 32),(R Z5199 u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2598 49),Z6092,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7047 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R (R Z7227 u82 82) u94 94),(R Z163 u36 36)⟩,⟨(R u24 Z971 24),Z4795,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2002,(R Z5389 u102 102),Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u104 104),Z6472,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4088 u102 102),Z7464,(R u15 Z320 15)⟩,⟨(R u24 Z1192 24),Z4921,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5556 u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3111 108),(R Z6714 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4302,Z7742,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u91 Z1382 91),Z5076,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5862,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6922,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4644,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5223,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6140,Z2669,Z2669⟩,⟨Z3613,Z7106,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7134,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4733,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5288,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2693 100),(R Z6204 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3879,(R (R Z7258 u82 82) u104 104),(R u100 Z187 100)⟩,⟨Z1005,Z4824,Z1005,Z1005⟩,⟨(R Z2052 u36 36),(R Z5426 u87 87),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u42 Z2979 42),(R Z6544 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4160,(R Z7635 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨(R u91 Z1273 91),(R Z4952 u87 87),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨Z2339,(R Z5677 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6761 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z603,(R Z4362 u87 87),(R Z7799 u104 104),Z603⟩,⟨(R u91 Z1429 91),Z5113,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u113 Z2528 113),Z6008,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R Z6986 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,Z7169,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z4754,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5319 u87 87),Z1885,Z1885⟩,⟨(R u118 Z2788 118),Z6260,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3990 u87 87),(R Z7343 u94 94),(R u65 Z239 65)⟩,⟨(R Z1072 u87 87),Z4877,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2134 u106 106),(R (R Z5478 u87 87) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6591,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4208,(R Z7670 u104 104),Z459⟩,⟨Z1300,(R Z5025 u102 102),Z1300,Z1300⟩,⟨Z2358,(R Z5806 u102 102),Z2358,Z2358⟩,⟨(R Z3226 u94 94),Z6842,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4478 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1501 32),Z5178,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2549 49),Z6063,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7018 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7196 u82 82),(R u65 Z115 65)⟩,⟨Z887,Z4778,Z887,Z887⟩,⟨Z1928,Z5357,Z1928,Z1928⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z285,Z4046,(R Z7412 u94 94),Z285⟩,⟨(R u24 Z1130 24),Z4899,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2212 u44 44),(R Z5506 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),Z6660,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z509 u106 106),Z4266,(R Z7711 u94 94),(R Z509 u106 106)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5054,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5833,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),(R Z6901 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4604 u102 102),Z695,Z695⟩,⟨Z1517,Z5204,Z1517,Z1517⟩,⟨(R u113 Z2623 113),(R Z6104 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7056,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3847,(R Z7235 u82 82),(R Z167 u36 36)⟩,⟨(R u24 Z976 24),(R Z4799 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2024 u104 104),Z5395,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6496 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4104,Z7577,(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z4928 u102 102),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5562,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3115,Z6721,Z3115,Z3115⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4312,(R Z7750 u104 104),(R u91 (R u79 Z557 79) 91)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5085,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2476 u44 44),Z5869,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3292 127),(R Z6935 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4680,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5230,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2673 u36 36),Z6155,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3618,Z7110,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7118 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),Z5254,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2682,Z6168,Z2682,Z2682⟩⟩,⟨⟨(R u100 Z176 100),Z3861,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u100 Z176 100)⟩,⟨(R u24 Z981 24),(R Z4808 u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2032,Z5410,Z2032,Z2032⟩,⟨(R u113 Z2947 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4120,Z7596,(R u24 Z365 24)⟩,⟨(R u24 Z1201 24),(R Z4937 u87 87),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2317,Z5575,Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z6736,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R (R Z4334 u87 87) u102 102),Z7758,Z586⟩,⟨(R u32 Z1407 32),(R (R Z5093 u87 87) u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u108 Z2493 108),Z5960,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R Z3316 u96 96),Z6973,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7146,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4739,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),Z5302,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6219 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R (R Z7272 u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4845,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2084 42),(R (R Z5445 u87 87) u102 102),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2995,Z6559,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),Z4180,Z7644,(R u1 Z426 1)⟩,⟨Z1288,(R Z4961 u87 87),Z1288,Z1288⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨(R Z3198 u54 54),Z6778,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4386 u102 102),Z7814,(R u108 Z609 108)⟩,⟨(R Z1446 u96 96),Z5136,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u113 Z2533 113),Z6028,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R Z6994 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7178 u82 82),(R u65 Z62 65)⟩,⟨(R Z810 u96 96),Z4763,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1896,(R Z5326 u87 87),Z1896,Z1896⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6291,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z262,(R Z4014 u102 102),Z7354,Z262⟩,⟨(R u24 Z1078 24),Z4882,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u42 Z2144 42),(R Z5486 u87 87),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 (R u91 Z3051 91) 127),Z6608,(R u127 (R u91 Z3051 91) 127),(R u127 (R u91 Z3051 91) 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4236,Z7684,(R u42 Z478 42)⟩,⟨Z1305,Z5032,Z1305,Z1305⟩,⟨Z2363,(R Z5812 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3239 63),Z6870,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4494,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,Z5186,Z1506,Z1506⟩,⟨(R u113 Z2570 113),Z6072,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7040 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R (R Z7216 u82 82) u94 94),(R u65 Z127 65)⟩,⟨Z940,(R Z4784 u87 87),Z940,Z940⟩,⟨Z1937,Z5362,Z1937,Z1937⟩,⟨Z2859,Z6447,Z2859,Z2859⟩⟩,⟨⟨(R Z296 u102 102),Z4058,(R Z7436 u94 94),(R Z296 u102 102)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4905,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2223 108),Z5529,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,Z6691,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),Z4284,(R Z7719 u94 94),(R u15 Z519 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5064 u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R Z6908 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,(R Z4616 u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5210 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6127 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R Z7071 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R Z7122 u94 94),(R u1 Z8 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4710,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u100 Z1799 100),(R Z5277 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2686,(R Z6188 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u100 Z180 100),Z3868,(R (R Z7247 u82 82) u94 94),(R u100 Z180 100)⟩,⟨Z985,(R Z4812 u87 87),Z985,Z985⟩,⟨Z2039,Z5414,Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R Z6520 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4128,(R Z7615 u104 104),Z375⟩,⟨(R Z1259 u27 27),Z4944,(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2326,Z5581,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6747,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4348 u87 87),(R Z7769 u104 104),(R Z590 u44 44)⟩,⟨(R u32 Z1412 32),(R Z5099 u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2515 49),Z5984,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z6978,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7154 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4747,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5307,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2738 113),(R Z6232 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3976,(R Z7279 u82 82),(R u65 Z225 65)⟩,⟨Z1023,(R Z4868 u102 102),Z1023,Z1023⟩,⟨Z2121,(R Z5451 u87 87),Z2121,Z2121⟩,⟨Z3006,Z6571,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z441 65),Z4188,Z7649,(R u65 Z441 65)⟩,⟨Z1293,(R Z4965 u87 87),Z1293,Z1293⟩,⟨Z2351,(R Z5793 u102 102),Z2351,Z2351⟩,⟨(R Z3203 u54 54),Z6826,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z618,Z4404,(R Z7829 u104 104),Z618⟩,⟨(R Z1470 u31 31),(R Z5160 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2537 113),(R Z6036 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z7002 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7185 u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4767,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),Z5335,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6319,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z271,Z4032,Z7361,Z271⟩,⟨Z1084,Z4892,Z1084,Z1084⟩,⟨(R u42 Z2154 42),(R Z5498 u87 87),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 (R u91 Z3062 91) 127),Z6620,(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨Z496,Z4248,(R Z7696 u94 94),Z496⟩,⟨Z1311,Z5045,Z1311,Z1311⟩,⟨(R u42 Z2367 42),(R Z5816 u102 102),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3248 127),Z6889,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨Z1510,(R Z5193 u87 87),Z1510,Z1510⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨Z3495,(R Z7044 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7223 u82 82),Z139⟩,⟨(R u91 Z963 91),Z4791,(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z1978,(R Z5386 u102 102),Z1978,Z1978⟩,⟨(R Z2880 u54 54),Z6456,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z300,Z4066,(R Z7443 u94 94),Z300⟩,⟨(R u24 Z1189 24),Z4917,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2274 108),(R Z5553 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3108,Z6707,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z543 79),Z4296,(R Z7734 u104 104),(R u79 Z543 79)⟩,⟨(R u91 Z1375 91),Z5072,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5859,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6914 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,Z4634,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5219 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6135,Z2652,Z2652⟩,⟨Z3591,Z7098,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7130 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4724,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R Z5282 u102 102),Z1809,Z1809⟩,⟨(R u100 Z2690 100),(R Z6199 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z184,Z3875,(R Z7253 u82 82),Z184⟩,⟨(R u24 Z989 24),Z4821,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2046,(R Z5419 u87 87),Z2046,Z2046⟩,⟨(R u42 Z2968 42),Z6536,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z401 u104 104),Z4142,Z7631,(R Z401 u104 104)⟩,⟨(R u91 Z1265 91),Z4949,(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z2330,Z5586,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4356 u87 87),Z7786,(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),(R Z5106 u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u113 Z2525 113),Z5999,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z6983 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,Z7160,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4751,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1874,(R Z5313 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R Z6252 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3984,(R Z7296 u94 94),(R u65 Z233 65)⟩,⟨Z1058,(R Z4873 u102 102),Z1058,Z1058⟩,⟨(R Z2130 u106 106),(R (R Z5475 u87 87) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),Z6580,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4196 u87 87),Z7666,(R u65 Z450 65)⟩,⟨Z1297,Z4977,Z1297,Z1297⟩,⟨(R u42 Z2355 42),(R Z5803 u102 102),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3215,(R (R Z6832 u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4416,Z7850,(R u79 Z645 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5166,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2543 49),Z6056,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7012,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7193 u82 82),(R u1 Z91 1)⟩,⟨Z875,Z4772,Z875,Z875⟩,⟨Z1923,Z5339,Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6347,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z276,Z4040,(R Z7379 u104 104),Z276⟩,⟨Z1093,Z4896,Z1093,Z1093⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z5503 u87 87),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨Z3086,(R Z6640 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z506,(R Z4256 u87 87),(R Z7706 u94 94),Z506⟩,⟨Z1318,Z5051,Z1318,Z1318⟩,⟨Z2384,Z5827,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z6894 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4592 u102 102),Z692,Z692⟩,⟨(R u32 Z1514 32),Z5200,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2610 49),Z6099,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R Z7049 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3828,(R Z7228 u82 82),(R Z164 u36 36)⟩,⟨Z973,Z4796,Z973,Z973⟩,⟨Z2015,Z5392,Z2015,Z2015⟩,⟨Z2912,Z6480,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4092,(R Z7470 u104 104),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4922 u87 87),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5557 u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3112,Z6718,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4306,Z7744,(R u79 Z551 79)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5079 u102 102),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5863,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6925 u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4648,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1712,(R Z5226 u102 102),Z1712,Z1712⟩,⟨(R Z2670 u36 36),(R Z6144 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3614,(R Z7107 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7136,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4734,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1847 100),Z5289,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2695,(R (R Z6207 u82 82) u104 104),Z2695,Z2695⟩⟩,⟨⟨Z188,Z3880,(R Z7264 u82 82),Z188⟩,⟨Z1006,Z4825,Z1006,Z1006⟩,⟨(R Z2053 u36 36),(R Z5427 u87 87),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u42 Z2981 42),Z6547,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4168,(R (R Z7636 u94 94) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1274 91),(R Z4954 u87 87),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z2342,(R Z5679 u102 102),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6763 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4364 u87 87),(R Z7800 u104 104),(R u108 Z604 108)⟩,⟨(R u91 Z1430 91),Z5114,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u113 Z2529 113),Z6015,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z6988 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z7171,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4756,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1887,(R Z5321 u87 87),Z1887,Z1887⟩,⟨(R u118 Z2790 118),Z6264,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z244,(R Z3992 u87 87),(R Z7345 u94 94),Z244⟩,⟨Z1074,Z4878,Z1074,Z1074⟩,⟨Z2135,(R (R Z5479 u87 87) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6599,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4220 u102 102),(R Z7672 u104 104),(R u42 Z469 42)⟩,⟨Z1301,(R Z5026 u102 102),Z1301,Z1301⟩,⟨(R u42 Z2359 42),(R Z5807 u102 102),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3232 63),Z6844,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4480 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1502 32),Z5179,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2550 49),Z6064,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z7019 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7198 u82 82),(R u65 Z116 65)⟩,⟨Z888,Z4780,Z888,Z888⟩,⟨Z1929,Z5358,Z1929,Z1929⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z287,Z4048,(R Z7423 u94 94),Z287⟩,⟨(R u24 Z1132 24),Z4900,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2214 u44 44),(R Z5507 u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z6663,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z510 u106 106),Z4268,(R (R Z7712 u94 94) u104 104),(R Z510 u106 106)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5057,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2397 u106 106),Z5834,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3258 127),(R Z6902 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,(R Z4606 u102 102),Z696,Z696⟩,⟨Z1519,Z5205,Z1519,Z1519⟩,⟨(R u113 Z2624 113),Z6108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7057 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z172,Z3854,(R Z7237 u82 82),Z172⟩,⟨(R u24 Z977 24),(R Z4801 u87 87),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2025 u104 104),Z5396,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6500 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4108,(R (R Z7581 u94 94) u104 104),(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z4933,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5563,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3116 108),Z6725,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z565,(R Z4314 u87 87),(R Z7751 u104 104),Z565⟩,⟨(R (R u91 Z1393 91) u95 95),Z5086,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2477 u44 44),Z5870,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),(R Z6939 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4684,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z5231,Z1765,Z1765⟩,⟨Z2678,Z6156,Z2678,Z2678⟩,⟨Z3619,(R Z7111 u104 104),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7119 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4700,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),Z5255,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2683 100),(R Z6172 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3863,(R (R Z7242 u82 82) u94 94),(R u100 Z177 100)⟩,⟨(R u24 Z982 24),(R Z4809 u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2033,Z5411,Z2033,Z2033⟩,⟨(R u113 Z2952 113),(R Z6511 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z4122,Z7604,Z366⟩,⟨(R u32 (R u24 Z1202 24) 32),Z4938,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2318,Z5577,Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z6737 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4336 u87 87) u102 102),Z7763,(R Z587 u44 44)⟩,⟨Z1408,(R Z5094 u87 87),Z1408,Z1408⟩,⟨(R Z2504 u104 104),(R Z5963 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,Z6974,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z7148,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4742 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5303,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6220 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3938 u102 102),(R (R Z7274 u82 82) u104 104),(R u1 Z201 1)⟩,⟨(R Z1020 u82 82),Z4846,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u42 Z2086 42),(R Z5446 u87 87),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2998,Z6560,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z434 65),Z4182,(R Z7645 u104 104),(R u65 Z434 65)⟩,⟨Z1289,(R Z4962 u87 87),Z1289,Z1289⟩,⟨Z2348,(R Z5790 u102 102),Z2348,Z2348⟩,⟨(R Z3199 u54 54),(R Z6782 u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4388 u102 102),(R Z7819 u104 104),(R u108 Z610 108)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6031,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z6995,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7180 u82 82),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z5328,Z1897,Z1897⟩,⟨(R u118 Z2801 118),Z6292,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z267,(R Z4016 u102 102),(R Z7355 u104 104),Z267⟩,⟨(R u24 Z1079 24),Z4889,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 Z2145 42),(R Z5487 u87 87),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3056 127),Z6615,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z486,Z4238,(R Z7689 u94 94),Z486⟩,⟨Z1306,Z5033,Z1306,Z1306⟩,⟨Z2364,(R Z5813 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6873,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z4496,Z669,Z669⟩,⟨Z1507,Z5187,Z1507,Z1507⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6076 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3489,(R Z7041 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7217 u82 82),(R u65 Z128 65)⟩,⟨(R Z941 u27 27),Z4785,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1939,(R Z5382 u102 102),Z1939,Z1939⟩,⟨(R u24 Z2866 24),Z6448,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z297 u102 102),Z4060,(R (R Z7437 u94 94) u104 104),(R Z297 u102 102)⟩,⟨(R u24 Z1185 24),(R Z4906 u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2224 108),Z5530,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z6692,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4290,(R Z7722 u94 94),(R u15 Z525 15)⟩,⟨(R u91 Z1369 91),Z5068,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5856,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6909 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5213 u87 87) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6128 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,Z7074,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R Z7124 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4712,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),(R Z5279 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2687 100),(R (R Z6192 u82 82) u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z181,Z3869,(R Z7249 u82 82),Z181⟩,⟨Z986,Z4814,Z986,Z986⟩,⟨Z2040,Z5415,Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R Z6531 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,(R Z4130 u87 87),(R Z7617 u104 104),Z380⟩,⟨Z1260,Z4946,Z1260,Z1260⟩,⟨Z2327,Z5582,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z6748 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4350 u87 87),(R Z7778 u104 104),(R Z591 u44 44)⟩,⟨(R u32 Z1413 32),(R Z5100 u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2516 49),Z5991,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7155 u104 104),Z35⟩,⟨(R u32 (R u15 Z764 15) 32),Z4748,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5308,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2739 113),Z6236,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3978,(R Z7282 u82 82),(R u65 Z226 65)⟩,⟨Z1046,(R Z4870 u102 102),Z1046,Z1046⟩,⟨Z2122,(R Z5452 u87 87),Z2122,Z2122⟩,⟨(R Z3012 u106 106),Z6572,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4190,Z7651,(R u65 Z446 65)⟩,⟨Z1294,(R Z4970 u102 102),Z1294,Z1294⟩,⟨Z2352,(R Z5794 u102 102),Z2352,Z2352⟩,⟨(R u118 Z3208 118),(R Z6829 u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4408,(R Z7831 u104 104),(R u15 Z621 15)⟩,⟨(R Z1471 u31 31),(R Z5161 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2538 113),Z6040,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7008,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z7190 u82 82),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4768,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z5336,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6327,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z272,Z4034,(R Z7363 u104 104),Z272⟩,⟨(R u24 Z1087 24),Z4893,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2155 42),(R Z5499 u87 87),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 (R u91 Z3063 91) 127),Z6627,(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨Z497,Z4250,(R (R Z7698 u94 94) u104 104),Z497⟩,⟨Z1312,Z5046,Z1312,Z1312⟩,⟨Z2368,Z5823,Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R Z6890 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4504,Z689,Z689⟩,⟨(R u32 Z1511 32),Z5194,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2596 49),Z6088,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7045 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7224 u82 82),Z141⟩,⟨(R Z966 u87 87),Z4793,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1989,(R Z5387 u102 102),Z1989,Z1989⟩,⟨(R u118 Z2886 118),Z6460,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z308 15),Z4076,(R Z7446 u104 104),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z4918,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2275 108),(R Z5554 u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3109 108),Z6708,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4298,Z7740,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u91 Z1376 91),(R Z5073 u87 87),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5860,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6916 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4636,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5220 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,Z6136,Z2658,Z2658⟩,⟨Z3595,(R Z7100 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7131,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4728,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1810,(R Z5283 u102 102),Z1810,Z1810⟩,⟨Z2691,(R Z6200 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u100 Z185 100),Z3876,(R Z7254 u82 82),(R u100 Z185 100)⟩,⟨Z990,Z4822,Z990,Z990⟩,⟨Z2050,(R (R Z5422 u87 87) u102 102),Z2050,Z2050⟩,⟨(R u42 Z2977 42),Z6539,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4144,(R Z7633 u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨Z1267,Z4950,Z1267,Z1267⟩,⟨Z2331,(R Z5674 u102 102),Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R Z6754 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4358 u87 87),Z7793,(R u108 Z601 108)⟩,⟨(R u91 Z1424 91),Z5111,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u113 Z2526 113),Z6000,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z6984 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7162,(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4752,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1879,(R Z5315 u87 87),Z1879,Z1879⟩,⟨(R u118 Z2781 118),Z6255,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3986,(R Z7321 u94 94),(R u65 Z237 65)⟩,⟨(R Z1070 u87 87),(R Z4874 u102 102),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2131 u106 106),(R (R Z5476 u87 87) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),Z6587,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4200,(R Z7667 u104 104),(R u65 Z452 65)⟩,⟨Z1298,(R Z5021 u102 102),Z1298,Z1298⟩,⟨Z2356,(R Z5804 u102 102),Z2356,Z2356⟩,⟨(R u118 Z3217 118),(R Z6835 u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4418,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5168,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2544 49),(R Z6059 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7015,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7194 u82 82),(R u1 Z92 1)⟩,⟨Z885,(R Z4775 u102 102),Z885,Z885⟩,⟨Z1925,(R Z5354 u102 102),Z1925,Z1925⟩,⟨(R u63 Z2826 63),Z6404,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z281,Z4042,(R Z7380 u104 104),Z281⟩,⟨(R u118 Z1112 118),Z4897,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2189,(R Z5504 u87 87),Z2189,Z2189⟩,⟨(R Z3092 u44 44),(R Z6652 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z507 u106 106),Z4258,(R Z7708 u94 94),(R Z507 u106 106)⟩,⟨Z1324,Z5052,Z1324,Z1324⟩,⟨Z2390,Z5828,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6897,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z4598 u102 102),Z693,Z693⟩,⟨(R u32 Z1515 32),Z5202,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2621 113),Z6100,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z7050 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3829,(R (R Z7231 u82 82) u104 104),(R Z165 u36 36)⟩,⟨Z974,Z4797,Z974,Z974⟩,⟨Z2016,Z5393,Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6492,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4098,(R Z7567 u94 94),(R u79 Z331 79)⟩,⟨(R u24 Z1194 24),Z4923,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5558 u102 102),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3113 108),Z6719,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4308,Z7747,(R u91 (R u79 Z555 79) 91)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5082,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2454,Z5864,Z2454,Z2454⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6929,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4676,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u42 Z1729 42),Z5227,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2671 u36 36),Z6147,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3615,Z7108,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7139,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),Z4735,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z5290,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,(R (R Z6208 u82 82) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z194,Z3881,(R (R Z7265 u82 82) u104 104),Z194⟩,⟨Z1016,(R Z4840 u102 102),Z1016,Z1016⟩,⟨(R Z2055 u36 36),(R Z5428 u87 87),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u42 Z2984 42),Z6548,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z406,Z4172,(R Z7639 u94 94),Z406⟩,⟨(R u91 Z1277 91),(R (R Z4957 u87 87) u102 102),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨Z2343,Z5683,Z2343,Z2343⟩,⟨Z3175,(R Z6768 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z605,(R Z4366 u87 87),(R Z7802 u104 104),Z605⟩,⟨Z1434,(R Z5129 u102 102),Z1434,Z1434⟩,⟨(R u113 Z2530 113),Z6016,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z6989 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7173 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),(R Z4759 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1892,(R Z5323 u87 87),Z1892,Z1892⟩,⟨(R u118 Z2792 118),Z6272,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z247,Z3994,(R (R Z7346 u94 94) u104 104),Z247⟩,⟨(R Z1075 u87 87),Z4879,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2141 42),(R (R Z5480 u87 87) u102 102),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3045 127),Z6600,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,Z4224,Z7674,Z471⟩,⟨Z1302,(R Z5027 u102 102),Z1302,Z1302⟩,⟨(R u42 Z2360 42),(R Z5808 u102 102),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3233 63),Z6847,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1503 32),Z5180,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2551 49),Z6067,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z7021 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7199 u82 82),(R u65 Z117 65)⟩,⟨Z889,Z4781,Z889,Z889⟩,⟨Z1931,Z5359,Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z6416,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,Z4050,(R Z7427 u104 104),Z290⟩,⟨(R u24 Z1133 24),Z4901,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2217 108),(R Z5508 u87 87),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),Z6664,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4278 u102 102),(R (R Z7714 u94 94) u104 104),(R Z511 u106 106)⟩,⟨(R Z1337 u94 94),(R Z5058 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2398 u102 102),Z5835,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6905 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R Z4608 u102 102),Z697,Z697⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5206,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2632 113),Z6112,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,Z7058,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z173,Z3858,(R (R Z7238 u82 82) u94 94),Z173⟩,⟨Z978,(R (R Z4804 u87 87) u102 102),Z978,Z978⟩,⟨(R Z2027 u104 104),Z5404,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6503 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4112,(R Z7584 u94 94),(R Z349 u87 87)⟩,⟨(R u24 Z1198 24),Z4934,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2295,Z5564,Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z6727,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z567,(R Z4316 u87 87),(R Z7753 u104 104),Z567⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨Z2478,Z5955,Z2478,Z2478⟩,⟨(R u127 Z3295 127),Z6942,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4688,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),Z5232,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2679 100),Z6159,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7120 u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),Z5256,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2684,(R Z6176 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z178,Z3864,(R (R Z7244 u82 82) u94 94),Z178⟩,⟨(R u24 Z983 24),(R Z4810 u87 87),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2034,Z5412,Z2034,Z2034⟩,⟨(R u113 Z2953 113),(R Z6512 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4124,Z7608,(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),Z4940,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2319,Z5578,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6738,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4338 u87 87),Z7765,(R Z588 u44 44)⟩,⟨Z1410,(R Z5097 u87 87),Z1410,Z1410⟩,⟨(R u49 Z2509 49),(R Z5964 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z6975 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,Z7151,(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4743,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5305,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6223 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3954,(R (R Z7275 u82 82) u104 104),(R u1 Z213 1)⟩,⟨(R Z1021 u88 88),Z4847,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2095,(R Z5448 u87 87),Z2095,Z2095⟩,⟨Z3002,Z6567,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z4184,Z7646,(R u65 Z437 65)⟩,⟨Z1290,(R Z4963 u87 87),Z1290,Z1290⟩,⟨(R u42 Z2349 42),(R Z5791 u102 102),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3200,(R Z6818 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z611 108),Z4392,(R Z7822 u104 104),(R u108 Z611 108)⟩,⟨Z1452,(R Z5157 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z6997,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R (R Z7181 u82 82) u104 104),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5331 u102 102),Z1911,Z1911⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6311,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z268,Z4020,Z7356,Z268⟩,⟨Z1081,Z4890,Z1081,Z1081⟩,⟨(R u42 Z2146 42),(R Z5495 u87 87),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 (R u91 Z3057 91) 127),Z6616,(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨Z488,Z4240,(R (R Z7690 u94 94) u104 104),Z488⟩,⟨Z1307,Z5042,Z1307,Z1307⟩,⟨(R u42 Z2365 42),(R Z5814 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3242 63),Z6880,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,Z4498,Z671,Z671⟩,⟨Z1508,Z5189,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6079,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3491,(R (R Z7042 u82 82) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7218 u82 82),(R u65 Z129 65)⟩,⟨(R u91 Z951 91),Z4787,(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1942,(R Z5384 u102 102),Z1942,Z1942⟩,⟨(R u24 Z2877 24),(R Z6452 u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4062 u87 87),(R Z7440 u94 94),(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z4912 u102 102),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2241,Z5531,Z2241,Z2241⟩,⟨Z3106,Z6699,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z530 15),Z4292,(R Z7727 u94 94),(R u15 Z530 15)⟩,⟨(R u91 Z1370 91),Z5069,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5857,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,Z4628,Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5214 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,Z6131,Z2645,Z2645⟩,⟨Z3566,(R Z7096 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7127 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4716,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1801 100),(R Z5280 u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2688,(R Z6195 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u100 Z182 100),Z3873,(R (R Z7250 u82 82) u104 104),(R u100 Z182 100)⟩,⟨(R u24 Z987 24),(R Z4817 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2044,Z5416,Z2044,Z2044⟩,⟨Z2961,(R Z6532 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z390,(R Z4132 u87 87),Z7622,Z390⟩,⟨(R u91 Z1262 91),Z4947,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z2328,Z5583,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z6749 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z593,(R Z4352 u87 87),(R Z7781 u104 104),Z593⟩,⟨Z1414,(R Z5101 u87 87),Z1414,Z1414⟩,⟨(R u49 Z2517 49),Z5992,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3324,Z6981,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R Z7157 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4749,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,Z5309,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6244,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3980,(R Z7289 u82 82),(R u65 Z227 65)⟩,⟨Z1048,(R Z4871 u102 102),Z1048,Z1048⟩,⟨Z2125,(R Z5453 u87 87),Z2125,Z2125⟩,⟨Z3013,(R Z6576 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z447 65),Z4192,Z7656,(R u65 Z447 65)⟩,⟨Z1295,Z4971,Z1295,Z1295⟩,⟨(R u42 Z2353 42),(R Z5795 u102 102),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u118 Z3211 118),(R Z6830 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4412,Z7839,(R u15 Z622 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5162 u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),Z6043,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7009 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R (R Z7191 u82 82) u94 94),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4769 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),Z5337,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6335,Z2806,Z2806⟩⟩,⟨⟨Z273,Z4036,(R Z7370 u104 104),Z273⟩,⟨(R u24 Z1088 24),Z4894,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2156 42),(R Z5501 u87 87),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z499,Z4252,(R Z7702 u94 94),Z499⟩,⟨Z1314,Z5047,Z1314,Z1314⟩,⟨Z2377,Z5824,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z6891,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,Z4508,Z690,Z690⟩,⟨(R u32 Z1512 32),Z5196,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2597 49),Z6091,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z7046 u82 82) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3800,(R Z7226 u82 82),Z158⟩,⟨Z970,Z4794,Z970,Z970⟩,⟨Z2001,(R Z5388 u102 102),Z2001,Z2001⟩,⟨(R u118 Z2896 118),(R Z6468 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4086 u102 102),Z7452,(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4920,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5555 u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3110,Z6713,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z545 79),Z4300,(R Z7741 u104 104),(R u79 Z545 79)⟩,⟨(R u91 Z1381 91),Z5074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5861,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6921 u94 94),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z719,Z4640,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5221 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z6139,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,Z7104,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7133,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4732,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z5284 u102 102),Z1817,Z1817⟩,⟨(R u100 Z2692 100),(R Z6203 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3878,(R Z7256 u82 82),(R u100 Z186 100)⟩,⟨Z1004,Z4823,Z1004,Z1004⟩,⟨(R Z2051 u36 36),(R Z5423 u87 87),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2978,Z6540,Z2978,Z2978⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4156 u102 102),(R Z7634 u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨Z1268,Z4951,Z1268,Z1268⟩,⟨Z2338,(R Z5676 u102 102),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z6760 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z602,(R Z4360 u87 87),(R Z7797 u104 104),Z602⟩,⟨(R u91 Z1428 91),Z5112,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R Z6985 u94 94) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7167,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4753 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1880,(R (R Z5318 u87 87) u102 102),Z1880,Z1880⟩,⟨(R u118 Z2783 118),Z6256,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3988,Z7340,(R u65 Z238 65)⟩,⟨(R Z1071 u87 87),(R Z4875 u102 102),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2133 u106 106),(R (R Z5477 u87 87) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3017 u106 106),Z6588,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z455,Z4206,(R Z7669 u104 104),Z455⟩,⟨Z1299,(R Z5023 u102 102),Z1299,Z1299⟩,⟨Z2357,(R Z5805 u102 102),Z2357,Z2357⟩,⟨(R u118 Z3220 118),(R Z6836 u94 94),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4420,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1499 u95 95),Z5169,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2545 49),(R Z6060 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R Z7016 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7195 u82 82) u104 104),(R u1 Z104 1)⟩,⟨Z886,Z4776,Z886,Z886⟩,⟨Z1926,Z5355,Z1926,Z1926⟩,⟨(R u127 Z2834 127),(R Z6408 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z4044,Z7387,Z284⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4898,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2209,(R Z5505 u87 87),Z2209,Z2209⟩,⟨(R Z3094 u44 44),Z6659,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z508 u106 106),Z4260,(R Z7709 u94 94),(R Z508 u106 106)⟩,⟨Z1330,Z5053,Z1330,Z1330⟩,⟨(R (R Z2395 u102 102) u106 106),Z5832,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z6900,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z4600 u102 102),Z694,Z694⟩,⟨(R u32 Z1516 32),Z5203,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2622 113),(R Z6103 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,(R Z7052 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3830,(R Z7234 u82 82),(R Z166 u36 36)⟩,⟨(R u24 Z975 24),Z4798,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2022,Z5394,Z2022,Z2022⟩,⟨(R u49 Z2921 49),(R Z6495 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4100,(R Z7571 u104 104),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),Z4925,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2287 108),Z5561,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3114 108),(R Z6720 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4310,(R Z7748 u104 104),(R u79 Z556 79)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5084,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R Z2475 u44 44),Z5865,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3291 127),Z6934,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4678,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1735 u36 36),Z5229,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2672 u36 36),Z6148,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3616,Z7109,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7144,(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4736 u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5299,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2717 49),(R Z6211 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R Z7269 u82 82),(R u1 Z195 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4841,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2056 u36 36),(R Z5429 u87 87),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2987,Z6555,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R Z7640 u94 94),(R u1 Z414 1)⟩,⟨Z1280,(R Z4958 u87 87),Z1280,Z1280⟩,⟨Z2344,Z5693,Z2344,Z2344⟩,⟨Z3177,Z6775,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z606 108),(R Z4368 u87 87),Z7804,(R u108 Z606 108)⟩,⟨Z1435,Z5134,Z1435,Z1435⟩,⟨(R u113 Z2531 113),Z6019,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6992,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7176 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),Z4760,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1893,(R Z5324 u87 87),Z1893,Z1893⟩,⟨(R u118 Z2794 118),Z6279,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z249,Z3996,(R Z7350 u94 94),Z249⟩,⟨Z1076,Z4880,Z1076,Z1076⟩,⟨(R u42 Z2142 42),(R Z5484 u87 87),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3049 127),(R Z6604 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4232,Z7677,(R u42 Z472 42)⟩,⟨Z1303,(R Z5028 u102 102),Z1303,Z1303⟩,⟨(R u42 Z2361 42),(R Z5810 u102 102),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3235 63),(R Z6865 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1504 32),Z5181,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6068,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3465,Z7023,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7201 u82 82),(R u65 Z118 65)⟩,⟨Z917,Z4782,Z917,Z917⟩,⟨Z1933,Z5360,Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z6435,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z294,Z4052,(R Z7434 u94 94),Z294⟩,⟨(R u24 Z1135 24),Z4902,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2218 108),(R Z5523 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3099,Z6671,Z3099,Z3099⟩⟩,⟨⟨Z512,(R Z4280 u102 102),(R (R Z7715 u94 94) u104 104),Z512⟩,⟨(R Z1338 u82 82),Z5059,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5853,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z702,(R Z4610 u102 102),Z702,Z702⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5207,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6120,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z7062,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3859,(R (R Z7239 u82 82) u94 94),(R u100 Z174 100)⟩,⟨Z979,(R Z4805 u87 87),Z979,Z979⟩,⟨(R Z2028 u104 104),Z5405,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6504 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z4116,(R Z7587 u94 94),Z353⟩,⟨(R u32 (R u24 Z1199 24) 32),Z4935,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2300,Z5572,Z2300,Z2300⟩,⟨Z3119,Z6730,Z3119,Z3119⟩⟩,⟨⟨Z568,(R Z4322 u87 87),Z7755,Z568⟩,⟨(R u32 Z1405 32),(R Z5088 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2479 u44 44),Z5956,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R Z6971 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4692,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),Z5233,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2680,Z6160,Z2680,Z2680⟩,⟨Z3632,Z7115,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38687 ok38687)
