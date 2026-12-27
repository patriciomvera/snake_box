import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s25055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228676692) (lf 90117) (lf 90117)) (node (lf 1384585) (lf 10469965852) (lf 1384585) (lf 1384585)) (node (lf 139103322218653) (lf 1098953083654234120) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522845) (lf 801734195516096548) (lf 3522845) (lf 3522845))) (node (node (lf 5033271307) (lf 756683905859649552) (lf 5033271307) (lf 5033271307)) (node (lf 7852040213) (lf 954855488033030184) (lf 7852040213) (lf 7852040213)) (node (lf 16040911015) (lf 1099000918181838922) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 8707664936990316838954) (lf 3490135) (lf 3490135))) (node (node (lf 12013723795) (lf 9298167898639304491024) (lf 12013723795) (lf 12013723795)) (node (lf 12175328519691862294538) (lf 11677384750) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192107217) (lf 7305793433487435923464) (lf 132507192107217) (lf 132507192107217)) (node (lf 107212048023568) (lf 9003074065242245660740) (lf 107212048023568) (lf 107212048023568))) (node (node (lf 14698373275) (lf 1134990677303214104) (lf 14698373275) (lf 14698373275)) (node (lf 134705007206611) (lf 12482887738) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366109) (lf 9002947933666353479692) (lf 68727329366109) (lf 68727329366109)) (lf 1008913530189774888))) (node (node (node (lf 1335443) (lf 981901280086278228) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 8265123215508996046876) (lf 59926403964965) (lf 59926403964965)) (node (lf 12986944728738600452128) (lf 1004396185324437524) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408175) (lf 882803388063301668) (lf 3408175) (lf 3408175))) (node (node (lf 9887652997286160605188) (lf 8043555114444149587984) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12550824107) (lf 837764092583657516) (lf 12550824107) (lf 12550824107)) (node (lf 16040960235) (lf 7674476113383164837896) (lf 16040960235) (lf 16040960235)) (node (lf 3178861) (lf 945863679390810160) (lf 3178861) (lf 3178861))) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (node (lf 53331750412305) (lf 119858445107246) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 8117513223126915891208) (lf 16846315699) (lf 16846315699)) (node (lf 837759151089598488) (lf 9003074072938827055186) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 14832345237) (lf 6862945485923151052828) (lf 14832345237) (lf 14832345237)) (node (lf 14430134423) (lf 14227767374) (lf 14430134423) (lf 14430134423)) (node (lf 1007735) (lf 7231871355800711905300) (lf 1007735) (lf 1007735)) (lf 1008900885470511148))) (node (node (node (lf 13221568645) (lf 131954482544752) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 6862972514117985091624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 990906273405468708) (lf 3506487) (lf 3506487))) (node (node (lf 9731956875) (lf 9664118800) (lf 9731956875) (lf 9731956875)) (node (lf 516155) (lf 837764096744439852) (lf 516155) (lf 516155)) (node (lf 110016824881924623630630956) (lf 765686706262540296) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539321) (lf 1062964968028782640) (lf 3539321) (lf 3539321))) (node (node (lf 14429642899) (lf 8855220865286147522584) (lf 14429642899) (lf 14429642899)) (node (lf 102157552558725185994768402) (lf 9298167915131978907694) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908639444) (lf 882782497342259212) (lf 138554908639444) (lf 138554908639444)) (lf 878296495806578716)) (node (node (lf 1237135) (lf 783712100693688348) (lf 1237135) (lf 1237135)) (node (lf 67626206978131) (lf 138552827412566) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658034785) (lf 7674647256766074994708) (lf 8658034785) (lf 8658034785)) (lf 1135014320159031342))) (node (node (node (lf 13356032135) (lf 6198808649475800924176) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 837761894902612008) (lf 62125695672337) (lf 62125695672337)) (node (lf 7852564517) (lf 1004413779524010034) (lf 7852564517) (lf 7852564517)) (node (lf 3244363) (lf 8117450189224807006246) (lf 3244363) (lf 3244363))) (node (node (lf 82209907429036952849072136) (lf 116557896908816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1026937276495052932) (lf 8265096202707324796972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999)) (node (lf 89619861889040) (lf 9003001997752602951730) (lf 89619861889040) (lf 89619861889040))) (node (node (lf 10268876937) (lf 8855274908481676066840) (lf 10268876937) (lf 10268876937)) (node (lf 1744981) (lf 117653516173366) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 990868890009862156) (lf 8389615675) (lf 8389615675)) (lf 1008895937198424092)) (node (node (lf 3020234789) (lf 1008892084880850972) (lf 3020234789) (lf 3020234789)) (node (lf 68725987057755) (lf 1135030259721961550) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408145) (lf 8707800032884510294036) (lf 3408145) (lf 3408145)) (lf 102265520767034)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 981870486714171420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1135028616763703452) (lf 1004384090159480844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522847) (lf 990885382684229668) (lf 3522847) (lf 3522847))) (node (node (lf 10403029131) (lf 7822176171160722800656) (lf 10403029131) (lf 10403029131)) (node (lf 169332575600660) (lf 9298140890235679752232) (lf 169332575600660) (lf 169332575600660)) (node (lf 16175128745) (lf 1098992666072973375) (lf 16175128745) (lf 16175128745)) (node (lf 3375457) (lf 8117450191423830261802) (lf 3375457) (lf 3375457))) (node (node (lf 14161436819) (lf 6346382606463792283672) (lf 14161436819) (lf 14161436819)) (node (lf 1053962173196812426) (lf 981880382318624814) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 8117450172732132589576) (lf 1990771) (lf 1990771)) (node (lf 1008913528579162128) (lf 8707800060372300988486) (lf 1008913528579162128) (lf 1008913528579162128))) (node (node (lf 51129505521685) (lf 9298122867041077215256) (lf 51129505521685) (lf 51129505521685)) (node (lf 16443482325) (lf 138550948364346) (lf 16443482325) (lf 16443482325)) (node (lf 139105067245805) (lf 9003074034455920082956) (lf 139105067245805) (lf 139105067245805)) (lf 107213926875180))) (node (node (node (lf 872488965) (lf 117660831383638) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 9298239962830412316700) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101305041) (lf 1004411578487455764) (lf 15101305041) (lf 15101305041)) (node (lf 3211569) (lf 1098976173398310948) (lf 3211569) (lf 3211569))) (node (node (lf 95117487743109) (lf 9297933711458680799248) (lf 95117487743109) (lf 95117487743109)) (node (lf 16845856939) (lf 963864884029079596) (lf 16845856939) (lf 16845856939)) (node (lf 16040943819) (lf 666607514057605128) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 936857579513495600) (lf 3408241) (lf 3408241))) (node (node (lf 954848893111279762) (lf 94568200896536) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7583965201) (lf 138550143057966) (lf 7583965201) (lf 7583965201)) (node (lf 8389566579) (lf 666609713080860684) (lf 8389566579) (lf 8389566579)) (lf 107212584894488)) (node (node (lf 270359) (lf 9297915703657241051164) (lf 270359) (lf 270359)) (node (lf 9076798001593970114710) (lf 983118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 6567806583544469602324) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 94568939716652))) (node (node (node (lf 2617319431) (lf 6346364587667236257808) (lf 2617319431) (lf 2617319431)) (node (lf 96218677297294) (lf 8264925063722461151272) (lf 96218677297294) (lf 96218677297294)) (node (lf 1990891) (lf 122609640030244) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 1098993765584617508) (lf 3440955) (lf 3440955))) (node (node (lf 11745222791) (lf 1008885487811084304) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 13429788193594314358828) (lf 891787497707962376) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3391869) (lf 1099008059235991600) (lf 3391869) (lf 3391869))) (node (node (lf 13745439023113) (lf 83568118644760) (lf 13745439023113) (lf 13745439023113)) (node (lf 120410953392339) (lf 12482723894) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 1062926485121433612) (lf 7986667575) (lf 7986667575)) (lf 837755296490479644)) (node (node (lf 2214830097) (lf 7822203199355556839452) (lf 2214830097) (lf 2214830097)) (node (lf 121510733439179) (lf 138553095848026) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 7674728321559367811092) (lf 3260675) (lf 3260675)) (lf 1597494))) (node (node (node (lf 1677860873) (lf 6862891436130552741904) (lf 1677860873) (lf 1677860873)) (node (lf 11216124826914795126800) (lf 837761897721184296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1876165) (lf 1099000916571226162) (lf 1876165) (lf 1876165)) (node (lf 3457359) (lf 9002902911963730853926) (lf 3457359) (lf 3457359))) (node (node (lf 79724123619464) (lf 131951059927056) (lf 79724123619464) (lf 79724123619464)) (node (lf 6912860231) (lf 8855401020266358947884) (lf 6912860231) (lf 6912860231)) (node (lf 16175194347) (lf 8707628889501600137224) (lf 16175194347) (lf 16175194347)) (node (lf 878287698908119056) (lf 8707755023276515573828) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 64327135158341) (lf 1080980466318344246) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 8707664920497642422284) (lf 16980599027) (lf 16980599027)) (lf 89620667629596)) (node (node (lf 88859811084653856798556166) (lf 102265050841116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68725718605853) (lf 9298239993616737894484) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522833) (lf 8707854076080038838292) (lf 3522833) (lf 3522833)) (lf 963877535123947578)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 1134992876326469660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778331) (lf 1004413776973873164) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 107756703318052) (lf 3309861) (lf 3309861))) (node (node (lf 11476885643) (lf 9297915697060171284496) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544503480342) (lf 783720896786710572) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 131956832239784) (lf 1099000918718709842) (lf 131956832239784) (lf 131956832239784)) (node (lf 3490145) (lf 9003074050948594499626) (lf 3490145) (lf 3490145))) (node (node (lf 1946329107) (lf 85772107743256) (lf 1946329107) (lf 1946329107)) (node (lf 43435743043599) (lf 1135002771930923054) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 7748524298456525225992) (lf 7718199347) (lf 7718199347)) (node (lf 1134996725959720976) (lf 9003002008747719229510) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 10478164982626875817996) (lf 1008889887468552216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16443416725) (lf 8855401027962940342330) (lf 16443416725) (lf 16443416725)) (node (lf 139104664527069) (lf 882786895388770324) (lf 139104664527069) (lf 139104664527069)) (lf 13087637548))) (node (node (node (lf 1409392645) (lf 1135026963804553306) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 6862963506918730334248) (lf 15906218155) (lf 15906218155)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 990899676335603748) (lf 3375413) (lf 3375413))) (node (node (lf 774698310208405636) (lf 783705505234534416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1532077) (lf 94566053494828) (lf 1532077) (lf 1532077)) (node (lf 15772246187) (lf 6567707497755597504520) (lf 15772246187) (lf 15772246187)) (node (lf 3506545) (lf 936859778536783920) (lf 3506545) (lf 3506545))) (node (node (lf 1237015) (lf 8855211858086892765208) (lf 1237015) (lf 1237015)) (node (lf 16107962577) (lf 954858786567913518) (lf 16107962577) (lf 16107962577)) (node (lf 8389566565) (lf 7674512144379207122956) (lf 8389566565) (lf 8389566565)) (lf 1008913529116033048)) (node (node (lf 221199) (lf 94568469331996) (lf 221199) (lf 221199)) (node (lf 15101239449) (lf 123159530176596) (lf 15101239449) (lf 15101239449)) (node (lf 2023663) (lf 882786895388868628) (lf 2023663) (lf 2023663)) (lf 11678277678))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365801) (lf 837761893560401960) (lf 26941189365801) (lf 26941189365801)) (node (lf 1990819) (lf 134155384815652) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 882796790993518630) (lf 3350935) (lf 3350935))) (node (node (lf 26939175854089) (lf 102264245534736) (lf 26939175854089) (lf 26939175854089)) (node (lf 1630403) (lf 11543707692) (lf 1630403) (lf 1630403)) (node (lf 132507057823917) (lf 1062924286098178056) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539325) (lf 9002902918560800620594) (lf 3539325) (lf 3539325))) (node (node (lf 1261025489527685140) (lf 1080947480969265176) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 133605361377491) (lf 1008908577555300406) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623476) (lf 765688905688498188) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 10940022812)) (node (node (lf 6509830161) (lf 783712105122873372) (lf 6509830161) (lf 6509830161)) (node (lf 138003407855771) (lf 16107110512) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211529) (lf 9002893894868871446548) (lf 3211529) (lf 3211529)) (lf 119859854393398))) (node (node (node (lf 92919001391241) (lf 7895909104260166680592) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959840787) (lf 117659019165736) (lf 3959840787) (lf 3959840787)) (node (lf 1892455) (lf 1099000917779185732) (lf 1892455) (lf 1892455)) (node (lf 3162451) (lf 9003001991155533185062) (lf 3162451) (lf 3162451))) (node (node (lf 1812111379) (lf 1134986279256702992) (lf 1812111379) (lf 1812111379)) (node (lf 1035945575395639430) (lf 9298140892434703007788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 909801896485978120) (lf 16040911023) (lf 16040911023)) (node (lf 878296495001272336) (lf 8117504248913009967172) (lf 878296495001272336) (lf 878296495001272336))) (node (node (lf 85232590957988797898440714) (lf 131951596797976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 51132995510293) (lf 1135024762163740726) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 8117450174931155845132) (lf 16846315739) (lf 16846315739)) (lf 774711505823563816)) (node (node (lf 1035920284480454790) (lf 837755300651417628) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 68725718556701) (lf 9298167939321234718810) (lf 68725718556701) (lf 68725718556701)) (node (lf 3424537) (lf 91262686642212) (lf 3424537) (lf 3424537)) (lf 1008913531397734458)))) (node (node (node (node (lf 1597575) (lf 131952334995534) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 9298113862040845713436) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827035) (lf 1062972117002059788) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 115454224236580) (lf 3162411) (lf 3162411))) (node (node (lf 24740957921293) (lf 94567664025616) (lf 24740957921293) (lf 24740957921293)) (node (lf 11584834533905444192282) (lf 8264925065921484406828) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227)) (node (lf 3228003) (lf 1098976173398310960) (lf 3228003) (lf 3228003))) (node (node (lf 5704458261) (lf 8264843990133075312664) (lf 5704458261) (lf 5704458261)) (node (lf 6510223439) (lf 837765196256067630) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 9002920909869565952008) (lf 16443662515) (lf 16443662515)) (node (lf 878296495538143256) (lf 9003074068540780544074) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 121506572230805) (lf 1134990677303558168) (lf 121506572230805) (lf 121506572230805)) (node (lf 12618104422856248672278) (lf 8855446063959214129210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1139548161054703836) (lf 990873288056274964) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 954870334929666092))) (node (node (node (lf 4630683653) (lf 123156242038880) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 1062958370958917668) (lf 3522869) (lf 3522869))) (node (node (lf 1171471) (lf 8855220860888101011472) (lf 1171471) (lf 1171471)) (node (lf 1417373) (lf 7896044227642150830124) (lf 1417373) (lf 1417373)) (node (lf 68726792478765) (lf 7748299118475156291592) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408249) (lf 990906273405468720) (lf 3408249) (lf 3408249))) (node (node (lf 84023517546404981246148614) (lf 6862972505321892069400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 131956429430928) (lf 8265123225404600696878) (lf 131956429430928) (lf 131956429430928)) (node (lf 1135041812513980628) (lf 9002677717688710758412) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1134996726496591896)) (node (node (lf 86441664369572614215221262) (lf 8264916049926136627228) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15034138776) (lf 119861129461846) (lf 15034138776) (lf 15034138776)) (node (lf 8658067577) (lf 1062930883168043028) (lf 8658067577) (lf 8658067577)) (lf 981891932828155950))) (node (node (node (lf 11208351879) (lf 8264825971336519286800) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 1008898681950617640) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852630117) (lf 1098971775352168490) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 7674647266661679644710) (lf 3260741) (lf 3260741))) (node (node (lf 26940249612297) (lf 8855274904083629555728) (lf 26940249612297) (lf 26940249612297)) (node (lf 11953940565910645915652) (lf 94566053691436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080994218402152620) (lf 7453232278088559411208) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3441023) (lf 8707800049377184710706) (lf 3441023) (lf 3441023))) (node (node (lf 10268893333) (lf 837753098809589784) (lf 10268893333) (lf 10268893333)) (node (lf 8043744303020015894674) (lf 15033172022) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716776947828) (lf 8707628891700623392780) (lf 206716776947828) (lf 206716776947828)) (lf 963859940924637212)) (node (node (lf 417827) (lf 85767141900316) (lf 417827) (lf 417827)) (node (lf 9224371956933029609626) (lf 981902372551442510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 8707773011286746021908) (lf 3244301) (lf 3244301)) (lf 13087211574))) (node (node (node (lf 756688309946753158) (lf 702640714760290320) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1089973376418857106) (lf 138549740404776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023655) (lf 1004417079669555274) (lf 2023655) (lf 2023655)) (node (lf 3342675) (lf 936842186350526506) (lf 3342675) (lf 3342675))) (node (node (lf 10134659219) (lf 963849493148254224) (lf 10134659219) (lf 10134659219)) (node (lf 5436383241) (lf 1080958476622889004) (lf 5436383241) (lf 5436383241)) (node (lf 13577380161132323242064) (lf 1062924286098276360) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 878304191582781456) (lf 8707809066472044118084) (lf 878304191582781456) (lf 878304191582781456))) (node (node (lf 14698127515) (lf 963853888912998424) (lf 14698127515) (lf 14698127515)) (node (lf 14832804051) (lf 1135030259721961526) (lf 14832804051) (lf 14832804051)) (node (lf 16846119099) (lf 8707754992490189996044) (lf 16846119099) (lf 16846119099)) (lf 878304193193394216)) (node (node (lf 26940786663433) (lf 117658213859356) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510733455517) (lf 122604942254092) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391773) (lf 990883183660941348) (lf 3391773) (lf 3391773)) (lf 1135009371618508858))))) (node (node (node (node (node (lf 90119) (lf 14362894422) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 1135030266232520916) (lf 1098953083654496264) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3359007) (lf 882798990016725028) (lf 3359007) (lf 3359007))) (node (node (lf 5033385995) (lf 6862945479326081286160) (lf 5033385995) (lf 5033385995)) (node (lf 169328146415636) (lf 9298113868637915480104) (lf 169328146415636) (lf 169328146415636)) (node (lf 16577781959) (lf 1004418179583852624) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 9002812842170206535722) (lf 3391835) (lf 3391835))) (node (node (lf 14161207443) (lf 1080943083460100112) (lf 14161207443) (lf 14161207443)) (node (lf 128657491845314) (lf 95662746550318) (lf 128657491845314) (lf 128657491845314)) (node (lf 16175194321) (lf 7453367386077380771848) (lf 16175194321) (lf 16175194321)) (node (lf 981874338628845584) (lf 9002920943954426413126) (lf 981874338628845584) (lf 981874338628845584))) (node (node (lf 8043618171440365453450) (lf 954846691940007960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 121510330785941) (lf 123157785346106) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025499227619420) (lf 9002956940865608237068) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1080971124227833896))) (node (node (node (lf 1597587) (lf 116561319755860) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 8855419025868775440412) (lf 59926403964941) (lf 59926403964941)) (node (lf 12987084341976450695200) (lf 122605479002132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457327) (lf 891810587452260388) (lf 3457327) (lf 3457327))) (node (node (lf 86321394720907) (lf 8264916043329066860560) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824091) (lf 11543167020) (lf 12550824091) (lf 12550824091)) (node (lf 16846266603) (lf 8117197971152999383048) (lf 16846266603) (lf 16846266603)) (node (lf 3244397) (lf 990899676335603760) (lf 3244397) (lf 3244397))) (node (node (lf 117108525670533) (lf 6420241640352802766872) (lf 117108525670533) (lf 117108525670533)) (node (lf 62127843434513) (lf 123156980039726) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 9002956938666584981512) (lf 16309182643) (lf 16309182643)) (node (lf 878304192119652376) (lf 9003074078436385194076) (lf 878304192119652376) (lf 878304192119652376))) (node (node (lf 14832345229) (lf 92369446043676) (lf 14832345229) (lf 14832345229)) (node (lf 16577650887) (lf 14630469710) (lf 16577650887) (lf 16577650887)) (node (lf 1007727) (lf 7748380189865518874644) (lf 1007727) (lf 1007727)) (lf 1008913530458210348))) (node (node (node (lf 10000375941) (lf 1135039058432458864) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 95668786282536) (lf 96218744414351) (lf 96218744414351)) (node (lf 1990887) (lf 122608700391460) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 1062963868517138468) (lf 3522871) (lf 3522871))) (node (node (lf 9731956871) (lf 954842291477331984) (lf 9731956871) (lf 9731956871)) (node (lf 516151) (lf 9297996777246626889772) (lf 516151) (lf 516151)) (node (lf 13429734148749317144620) (lf 74770012209160) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3187075) (lf 1098993765584617520) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 783709906099617816) (lf 14429642887) (lf 14429642887)) (node (lf 102158438002440724053245970) (lf 1080959576134516782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 891789696731217932) (lf 2023543) (lf 2023543)) (lf 878297595318222876)) (node (node (lf 1826959) (lf 6862972507520915324956) (lf 1826959) (lf 1826959)) (node (lf 67626072694859) (lf 123159932829786) (lf 67626072694859) (lf 67626072694859)) (node (lf 8657969249) (lf 7748434233061047418900) (lf 8657969249) (lf 8657969249)) (lf 102265520603190))) (node (node (node (lf 7305658333200028598407) (lf 6346382602065745772560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695639569) (lf 7822257249148155150376) (lf 62125695639569) (lf 62125695639569)) (node (lf 6778560549) (lf 1004418177570586674) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 8707745999584586399782) (lf 3359055) (lf 3359055))) (node (node (lf 114908697059469) (lf 117657408552976) (lf 114908697059469) (lf 114908697059469)) (node (lf 1026937276495052932) (lf 8855392013067104190508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 765686706665242632) (lf 7584211023) (lf 7584211023)) (node (lf 94568939282476) (lf 9003074055346641010738) (lf 94568939282476) (lf 94568939282476))) (node (node (lf 10268876937) (lf 837753101628162072) (lf 10268876937) (lf 10268876937)) (node (lf 51132995625029) (lf 123151745400886) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332411) (lf 1062926485121531916) (lf 8255332411) (lf 8255332411)) (lf 1008892084880957468)) (node (node (lf 88255274378863047984037892) (lf 1080949679992520732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53332555816989) (lf 138546787582030) (lf 53332555816989) (lf 53332555816989)) (node (lf 3440913) (lf 9002947938064399990804) (lf 3440913) (lf 3440913)) (lf 107214866595898)))) (node (node (node (node (lf 1138821) (lf 16107724912) (lf 1138821) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 1008892084881047580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1135030266232471708) (lf 122604942032908) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178789) (lf 1062942977795899428) (lf 3178789) (lf 3178789))) (node (node (lf 11476770955) (lf 8264898028930557345808) (lf 11476770955) (lf 11476770955)) (node (lf 11437260579116744491030) (lf 1008898683561574440) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16175112361) (lf 1004423677276291154) (lf 16175112361) (lf 16175112361)) (node (lf 3408225) (lf 7674737340853250474026) (lf 3408225) (lf 3408225))) (node (node (lf 7748434236364146507923) (lf 6420169582758764707864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535523139655) (lf 1008901980485500974) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 8707745983091911983112) (lf 7852679251) (lf 7852679251)) (node (lf 1080953530431176720) (lf 9002947965552190685254) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 51129237020685) (lf 8265123213309972791320) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832803989) (lf 1008908577555464250) (lf 14832803989) (lf 14832803989)) (node (lf 16980599029) (lf 747678904554389524) (lf 16980599029) (lf 16980599029)) (lf 837764099630121004))) (node (node (node (lf 1409359877) (lf 1008926174237950042) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1134992876326813724) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709958095056) (lf 1004413777510744084) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244337) (lf 891820483057057828) (lf 3244337) (lf 3244337))) (node (node (lf 95118293082253) (lf 783705503623921680) (lf 95118293082253) (lf 95118293082253)) (node (lf 16845856923) (lf 981879282806997036) (lf 16845856923) (lf 16845856923)) (node (lf 16040943787) (lf 6124985639985762959368) (lf 16040943787) (lf 16040943787)) (node (lf 3441009) (lf 990900775847247920) (lf 3441009) (lf 3441009))) (node (node (lf 954846693886673028) (lf 774702704026288152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62128917192721) (lf 1008901980485697582) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 666609713886167052) (lf 68727597867093) (lf 68727597867093)) (lf 963859940656201752)) (node (node (lf 270351) (lf 6420241642551826022428) (lf 270351) (lf 270351)) (node (lf 15101255893) (lf 16912449614) (lf 15101255893) (lf 15101255893)) (node (lf 2056439) (lf 8707628896098669903892) (lf 2056439) (lf 2056439)) (lf 107213927415852))) (node (node (node (lf 4764803079) (lf 6420151563962208682000) (lf 4764803079) (lf 4764803079)) (node (lf 130853629149350) (lf 8855220874082240544808) (lf 130853629149350) (lf 130853629149350)) (node (lf 1925315) (lf 122610311200804) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 1062970465587003428) (lf 3473723) (lf 3473723))) (node (node (lf 783705509597364358) (lf 1080943082922754064) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 614467) (lf 119858310889516) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 909801896485879816) (lf 139104396091627) (lf 139104396091627)) (node (lf 3416479) (lf 7305793456577180106802) (lf 3416479) (lf 3416479))) (node (node (lf 18143619751945) (lf 954846689523843096) (lf 18143619751945) (lf 18143619751945)) (node (lf 133605092925651) (lf 102259816349750) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 1098955282677268492) (lf 16577880279) (lf 16577880279)) (lf 837759151358033948)) (node (node (lf 6509830173) (lf 7895990175650529263644) (lf 6509830173) (lf 6509830173)) (node (lf 138003542139091) (lf 131956428636256) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391)) (lf 13086867510))) (node (node (node (lf 2751602697) (lf 85771570872336) (lf 2751602697) (lf 2751602697)) (node (lf 11216124826914660876304) (lf 9297996775047603634216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443613413) (lf 1004418178778546244) (lf 16443613413) (lf 16443613413)) (node (lf 3490127) (lf 9002947947960004640806) (lf 3490127) (lf 3490127))) (node (node (lf 114358941237388) (lf 9664659472) (lf 114358941237388) (lf 114358941237388)) (node (lf 126458200121538) (lf 963864886311043116) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175194343) (lf 9002776794681489833992) (lf 16175194343) (lf 16175194343)) (node (lf 756694357259911184) (lf 9002902928456405270596) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 3959660571) (lf 117657945423896) (lf 3959660571) (lf 3959660571)) (node (lf 46734814781461) (lf 1008923970718318646) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 9002812825677532119052) (lf 16980599019) (lf 16980599019)) (lf 107212853674012)) (node (node (lf 96218610196615) (lf 837755297832845340) (lf 96218610196615) (lf 96218610196615)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211543) (lf 9003001981259928535060) (lf 3211543) (lf 3211543)) (lf 981886984287633466)))) (node (node (node (node (lf 1138823) (lf 117660831105102) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 8265096193911231774748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778327) (lf 1004417075508805644) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 108856349163556) (lf 3326245) (lf 3326245))) (node (node (lf 13624369291) (lf 6420241635954756255760) (lf 13624369291) (lf 13624369291)) (node (lf 1384601) (lf 6862972516317008347180) (lf 1384601) (lf 1384601)) (node (lf 15436906664) (lf 1062972122370768988) (lf 15436906664) (lf 15436906664)) (node (lf 3514795) (lf 882803388063301680) (lf 3514795) (lf 3514795))) (node (node (lf 1946361877) (lf 702645109988229144) (lf 1946361877) (lf 1946361877)) (node (lf 100949364644900102929465358) (lf 102266258800686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 8117459179931387346952) (lf 16577896691) (lf 16577896691)) (node (lf 1135014318145765392) (lf 9003074066341757288518) (lf 1135014318145765392) (lf 1135014318145765392))) (node (node (lf 10478164980977407000588) (lf 9298167903037351002136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134704470204565) (lf 9298122885732774887482) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549869) (lf 891794094777729044) (lf 16980549869) (lf 16980549869)) (lf 94568939372588))) (node (node (node (lf 2483134469) (lf 1135026965952036954) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 94569274638376) (lf 130303739125901) (lf 130303739125901)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 3391797) (lf 1062957271447273508) (lf 3391797) (lf 3391797))) (node (node (lf 774704907479523466) (lf 7822203192758487072784) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1532061) (lf 1135001672419295276) (lf 1532061) (lf 1532061)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539313) (lf 1062960569982206000) (lf 3539313) (lf 3539313))) (node (node (lf 3691192343) (lf 774702706844860440) (lf 3691192343) (lf 3691192343)) (node (lf 15034097808) (lf 9298113871936450363438) (lf 15034097808) (lf 15034097808)) (node (lf 8389566549) (lf 7748299120674179547148) (lf 8389566549) (lf 8389566549)) (lf 1080971123154092056)) (node (node (lf 778267) (lf 774704903049543708) (lf 778267) (lf 778267)) (node (lf 15034138836) (lf 131955623329876) (lf 15034138836) (lf 15034138836)) (node (lf 2023647) (lf 936830091722620948) (lf 2023647) (lf 2023647)) (lf 13087653934))) (node (node (node (lf 10134560903) (lf 684626313432203280) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365777) (lf 11274731560) (lf 26941189365777) (lf 26941189365777)) (node (lf 1597603) (lf 1004423674323501094) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 936839987327270950) (lf 3547567) (lf 3547567))) (node (node (lf 26939175837705) (lf 7822257235954015617040) (lf 26939175837705) (lf 26939175837705)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 139104396091565) (lf 1098953083654012936) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359103) (lf 8117477217419641045042) (lf 3359103) (lf 3359103))) (node (node (lf 1261021641035644936) (lf 83570937217048) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 120410953375891) (lf 14227767350) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756623476) (lf 7231889365801174908940) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 13087506460)) (node (node (lf 303139) (lf 9297942725255005323292) (lf 303139) (lf 303139)) (node (lf 9224371956933029675210) (lf 138554572243056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 7748524305053594992660) (lf 3293449) (lf 3293449)) (lf 123156241842230))) (node (node (node (lf 6198790635083801870468) (lf 8043483056850111528976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102266595197074) (lf 119858042454056) (lf 102266595197074) (lf 102266595197074)) (node (lf 7986798663) (lf 1004423676470984774) (lf 7986798663) (lf 7986798663)) (node (lf 3195219) (lf 801734195516145706) (lf 3195219) (lf 3195219))) (node (node (lf 3422724115) (lf 954842293893496848) (lf 3422724115) (lf 3422724115)) (node (lf 5436399685) (lf 8855446056262632734764) (lf 5436399685) (lf 5436399685)) (node (lf 1080995317913796782) (lf 936823494652854280) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 89619861782544) (lf 8707800059272789360708) (lf 89619861782544) (lf 89619861782544))) (node (node (lf 10537361555) (lf 10201530392) (lf 10537361555) (lf 10537361555)) (node (lf 64327672045589) (lf 1008926169741606966) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 8707745985290935238668) (lf 16846315707) (lf 16846315707)) (lf 878296496611885096)) (node (node (lf 1384489) (lf 9297996768450533867548) (lf 1384489) (lf 1384489)) (node (lf 123709890978005) (lf 1080987063925211232) (lf 123709890978005) (lf 123709890978005)) (node (lf 3490073) (lf 801731996492808228) (lf 3490073) (lf 3490073)) (lf 1080966176089964602)))) (node (node (node (node (lf 1204363) (lf 131954482479182) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 8265105201110486532124) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827031) (lf 1098955282677751820) (lf 1827031) (lf 1827031)) (node (lf 3326251) (lf 120952453464100) (lf 3326251) (lf 3326251))) (node (node (lf 9887652990688889487364) (lf 774698305979777040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11585104751532957909034) (lf 8855220876281263800364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315742795) (lf 630578717038575624) (lf 7315742795) (lf 7315742795)) (node (lf 3260771) (lf 891820483057057840) (lf 3260771) (lf 3260771))) (node (node (lf 1946329093) (lf 8855139800492854706200) (lf 1946329093) (lf 1946329093)) (node (lf 7583965263) (lf 9297996778346138517550) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 8117504215927661133832) (lf 16577880275) (lf 16577880275)) (node (lf 878297595049787416) (lf 9003002014245277368400) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 10537361549) (lf 6346436651858344083484) (lf 10537361549) (lf 10537361549)) (node (lf 12618104422856248573974) (lf 9298167921729048674362) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056891) (lf 1062930883167944724) (lf 1056891) (lf 1056891)) (lf 981879287706239020))) (node (node (node (lf 4630814725) (lf 123158389522528) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 774711502937882664) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990885) (lf 122606686879780) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 1098987168514752548) (lf 3359031) (lf 3359031))) (node (node (lf 3154255887) (lf 783705508053106704) (lf 3154255887) (lf 3154255887)) (node (lf 2072749) (lf 8043618180232095678508) (lf 2072749) (lf 2072749)) (node (lf 68727060930605) (lf 8117233999950018412552) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424633) (lf 1062963868517138480) (lf 3424633) (lf 3424633))) (node (node (lf 10268893331) (lf 95667712540696) (lf 10268893331) (lf 10268893331)) (node (lf 131956429430928) (lf 9298140893534214635566) (lf 131956429430928) (lf 131956429430928)) (node (lf 138554908754148) (lf 765688905285795852) (lf 138554908754148) (lf 138554908754148)) (lf 1135014318682636312)) (node (node (lf 1269911) (lf 8855211860285916020764) (lf 1269911) (lf 1269911)) (node (lf 15034122392) (lf 123159664394326) (lf 15034122392) (lf 15034122392)) (node (lf 8658067569) (lf 1098959680723877908) (lf 8658067569) (lf 8658067569)) (lf 1008913530592428078))) (node (node (node (lf 13355835527) (lf 8855121781696298680336) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 92367030239272) (lf 62125695688721) (lf 62125695688721)) (node (lf 7315693637) (lf 122609103093808) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 9002812839971183280166) (lf 3293509) (lf 3293509))) (node (node (lf 44533509398537) (lf 837748703581650960) (lf 44533509398537) (lf 44533509398537)) (node (lf 125358554259650) (lf 1135001672419491884) (lf 125358554259650) (lf 125358554259650)) (node (lf 1135039063399415980) (lf 7674593206973476683784) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473791) (lf 9002947954557074407474) (lf 3473791) (lf 3473791))) (node (node (lf 10268893321) (lf 7822257240352062128152) (lf 10268893321) (lf 10268893321)) (node (lf 8929188018558074372242) (lf 16107044918) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 801717702841729036) (lf 2056315) (lf 2056315)) (lf 981874339434151964)) (node (node (lf 1368227) (lf 954848888547098652) (lf 1368227) (lf 1368227)) (node (lf 9224371956382669815962) (lf 1008926169741606990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453)) (lf 138551552344118))) (node (node (node (lf 756688309946753156) (lf 9297861653864642740240) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3422855189) (lf 92367030435880) (lf 3422855189) (lf 3422855189)) (node (lf 1892551) (lf 1004418179181199434) (lf 1892551) (lf 1892551)) (node (lf 3391829) (lf 990885382684278826) (lf 3391829) (lf 3391829))) (node (node (lf 10403094675) (lf 9298122862643030704144) (lf 10403094675) (lf 10403094675)) (node (lf 1663051) (lf 9298239971626505338924) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 1098953083654111240) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 10939924496) (lf 9002956971651933814852) (lf 10939924496) (lf 10939924496))) (node (node (lf 14698111123) (lf 981868287690915864) (lf 14698111123) (lf 14698111123)) (node (lf 14295916741) (lf 131949449314358) (lf 14295916741) (lf 14295916741)) (node (lf 9298289549712696230074) (lf 9002920912068589207564) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13087604776)) (node (node (lf 26940786647049) (lf 119857237147676) (lf 26940786647049) (lf 26940786647049)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440925) (lf 1062940778772611108) (lf 3440925) (lf 3440925)) (lf 1135014320964337722))))) (node (node (node (node (node (lf 155659) (lf 14631329882) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 954848888547295260) (lf 32438747504683) (lf 32438747504683)) (node (lf 1008927827197329564) (lf 1099000913752653832) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440927) (lf 891806189405683748) (lf 3440927) (lf 3440927))) (node (node (lf 5033517067) (lf 92368640737296) (lf 5033517067) (lf 5033517067)) (node (lf 169332575715364) (lf 963862687287787560) (lf 169332575715364) (lf 169332575715364)) (node (lf 16577781927) (lf 1004423677142073424) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 7305793452179133595690) (lf 3490139) (lf 3490139))) (node (node (lf 12013756563) (lf 9298239956233342550032) (lf 12013756563) (lf 12013756563)) (node (lf 119860392116362) (lf 954858784151748654) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175177937) (lf 7674728314962298044424) (lf 16175177937) (lf 16175177937)) (node (lf 981891930814890000) (lf 7748569368537659473990) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 1286173) (lf 9298113859841822457880) (lf 1286173) (lf 1286173)) (node (lf 134704470319253) (lf 131953878499386) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020102025499227553884) (lf 8707854071681992327180) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1135014319756378152))) (node (node (node (lf 7158066364012550996100) (lf 1135023667417153620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8855446047466539712540) (lf 26941055082509) (lf 26941055082509)) (node (lf 106390194929471084095471648) (lf 1004400583371014164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3506479) (lf 936846584397053988) (lf 3506479) (lf 3506479))) (node (node (lf 95117487743115) (lf 8855211853688846254096) (lf 95117487743115) (lf 95117487743115)) (node (lf 16845856947) (lf 94563234922540) (lf 16845856947) (lf 16845856947)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (node (lf 3342701) (lf 1062957271447273520) (lf 3342701) (lf 3342701))) (node (node (lf 702645114753925252) (lf 774702702415675416) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7584096337) (lf 131953073193006) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 9003001974662858768392) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939990040)) (node (node (lf 990878240020267148) (lf 7822176177757792567324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036119) (lf 15033172046) (lf 14430036119) (lf 14430036119)) (node (lf 1007711) (lf 9002758786880050085908) (lf 1007711) (lf 1007711)) (lf 1080958479508570156))) (node (node (node (lf 13221601413) (lf 138551552344184) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 783718699374067752) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892547) (lf 122608834625572) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1098992666072973348) (lf 3359035) (lf 3359035))) (node (node (lf 11745239183) (lf 963849490866290704) (lf 11745239183) (lf 11745239183)) (node (lf 516143) (lf 11543363628) (lf 516143) (lf 516143)) (node (lf 13429788193594314407980) (lf 801715503818375176) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3219847) (lf 1062970465587003440) (lf 3219847) (lf 3219847))) (node (node (lf 963853893275631750) (lf 9297942723055982067736) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102158438020455122562727954) (lf 9298239972726016966702) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 936825693676011532) (lf 8121147479) (lf 8121147479)) (lf 89620667088924)) (node (node (lf 122056126677134) (lf 95667980976156) (lf 122056126677134) (lf 122056126677134)) (node (lf 104576584825608357357961242) (lf 131956025983066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 8707664924895688933396) (lf 3162371) (lf 3162371)) (lf 107214866432054))) (node (node (node (lf 1122313) (lf 6420169578360718196752) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 7896044225443127574568) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1941733) (lf 1004423675128807474) (lf 1941733) (lf 1941733)) (node (lf 3408207) (lf 9002893904764476096550) (lf 3408207) (lf 3408207))) (node (node (lf 114908697059465) (lf 119856431841296) (lf 114908697059465) (lf 114908697059465)) (node (lf 1630279) (lf 954857687056285740) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 7305676339897124077576) (lf 7584210991) (lf 7584210991)) (node (lf 734170311808974864) (lf 7453376426261984362564) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 1253525) (lf 9297996766251510611992) (lf 1253525) (lf 1253525)) (node (lf 64327672045651) (lf 8053702710) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255266875) (lf 1098955282677366796) (lf 8255266875) (lf 8255266875)) (lf 1008913529384468508)) (node (node (lf 1368103) (lf 85769960472604) (lf 1368103) (lf 1368103)) (node (lf 68725718605909) (lf 9298167936022699835476) (lf 68725718605909) (lf 68725718605909)) (node (lf 3457297) (lf 8117513229723985657876) (lf 3457297) (lf 3457297)) (lf 954865386523361338)))) (node (node (node (node (lf 1204357) (lf 1597560) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 1080949679992717340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1826911) (lf 1004396184787566604) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1098971775351734308) (lf 3195173) (lf 3195173))) (node (node (lf 13624254603) (lf 8855193839290336739344) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503578662) (lf 9298167911833444024360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16108011748) (lf 1062972121699680338) (lf 16108011748) (lf 16108011748)) (node (lf 3440993) (lf 9002902914162754109482) (lf 3440993) (lf 3440993))) (node (node (lf 1220629) (lf 702645108377616408) (lf 1220629) (lf 1220629)) (node (lf 61028331806795) (lf 1080959575597170734) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 9002893888271801679880) (lf 7852679219) (lf 7852679219)) (node (lf 89619862323216) (lf 8117513257211776352326) (lf 89619862323216) (lf 89619862323216))) (node (node (lf 10477894764999764770828) (lf 9298140881439586730008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16443416773) (lf 102262635085882) (lf 16443416773) (lf 16443416773)) (node (lf 139105067180253) (lf 765693303332306964) (lf 139105067180253) (lf 139105067180253)) (lf 878304193461829676))) (node (node (node (lf 2483101701) (lf 1008926176385433690) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 6420241649148895789096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 876645) (lf 1004417076045676564) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 936856480001851428) (lf 3309873) (lf 3309873))) (node (node (lf 6346382602072256233604) (lf 6862972500923845558288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 138001260044443) (lf 1008900880973873196) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250187) (lf 6272559592575707807752) (lf 16846250187) (lf 16846250187)) (node (lf 3457393) (lf 1062958370958917680) (lf 3457393) (lf 3457393))) (node (node (lf 954848892909928580) (lf 7895981166252251250712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12396716473473078771728) (lf 95665565319214) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389599349) (lf 6567707499954620760076) (lf 8389599349) (lf 8389599349)) (lf 963877532842246168)) (node (node (lf 778273) (lf 774704901438930972) (lf 778273) (lf 778273)) (node (lf 14430150809) (lf 117661971955796) (lf 14430150809) (lf 14430150809)) (node (lf 2056431) (lf 9002776801278559600660) (lf 2056431) (lf 2056431)) (lf 1135001675037114412))) (node (node (node (lf 2617434119) (lf 684626311821590544) (lf 2617434119) (lf 2617434119)) (node (lf 130853629149326) (lf 783718702192640040) (lf 130853629149326) (lf 130853629149326)) (node (lf 1925283) (lf 129757338239012) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 1098999263142838308) (lf 3506491) (lf 3506491))) (node (node (lf 1187857) (lf 79172890705936) (lf 1187857) (lf 1187857)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 132507057873069) (lf 936823494652755976) (lf 132507057873069) (lf 132507057873069)) (node (lf 3441021) (lf 9002893911361545863218) (lf 3441021) (lf 3441021))) (node (node (lf 10330320810210796666888) (lf 963853888912801816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118211795902611) (lf 963872580610506806) (lf 118211795902611) (lf 118211795902611)) (node (lf 135805928259798) (lf 7674593209172499939340) (lf 135805928259798) (lf 135805928259798)) (lf 837755297094647836)) (node (node (lf 2214797329) (lf 8264925057125391384604) (lf 2214797329) (lf 2214797329)) (node (lf 138003542139035) (lf 15033368672) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 8117450179329202356244) (lf 3293443) (lf 3293443)) (lf 116561319460918))) (node (node (node (lf 2751668233) (lf 702640711941718032) (lf 2751668233) (lf 2751668233)) (node (lf 1466419) (lf 11274928168) (lf 1466419) (lf 1466419)) (node (lf 15906676933) (lf 1004423676336767044) (lf 15906676933) (lf 15906676933)) (node (lf 3539279) (lf 9002956955159259398182) (lf 3539279) (lf 3539279))) (node (node (lf 114358941237384) (lf 138548129792016) (lf 114358941237384) (lf 114358941237384)) (node (lf 117661100425350) (lf 9298122878036193493036) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175194287) (lf 882780298319101960) (lf 16175194287) (lf 16175194287)) (node (lf 878294295977984016) (lf 8117477227315245695044) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 6107144219) (lf 119856968712216) (lf 6107144219) (lf 6107144219)) (node (lf 64327135158293) (lf 1080981565829988406) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 7674728317161321299980) (lf 16980599003) (lf 16980599003)) (lf 1134996726765027356)) (node (node (lf 1035923583082487970) (lf 8264979100320919928860) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 53332555767837) (lf 9298167937122211463254) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375385) (lf 9003074038853966594068) (lf 3375385) (lf 3375385)) (lf 981891933633462330)))) (node (node (node (node (lf 1204359) (lf 123156241842254) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 8855392004271011168284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778319) (lf 1004418175020449804) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 111055640854564) (lf 3162407) (lf 3162407))) (node (node (lf 13624500363) (lf 774698304369164304) (lf 13624500363) (lf 13624500363)) (node (lf 1376408) (lf 95669054717996) (lf 1376408) (lf 1376408)) (node (lf 16108011688) (lf 1098999263142838335) (lf 16108011688) (lf 16108011688)) (node (lf 3539297) (lf 936846584397054000) (lf 3539297) (lf 3539297))) (node (node (lf 46731190542357) (lf 7895909108658213191704) (lf 46731190542357) (lf 46731190542357)) (node (lf 100949364644900102929432590) (lf 8264979110216524578862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 8707754990291166740488) (lf 16846332147) (lf 16846332147)) (node (lf 878287699444989976) (lf 9002947967751213940810) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 10478164982626875768844) (lf 1080947481506611224) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9003002017000365523092) (lf 8265123232001670463546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549853) (lf 936830091722522644) (lf 16980549853) (lf 16980549853)) (lf 107213927071788))) (node (node (node (lf 4630618117) (lf 1080987066810892384) (lf 4630618117) (lf 4630618117)) (node (lf 15906218125) (lf 7822194198753371848744) (lf 15906218125) (lf 15906218125)) (node (lf 106994141370981130044981282) (lf 1098959680724000788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1098986069003108388) (lf 3424565) (lf 3424565))) (node (node (lf 774704907278172292) (lf 8043564121643404345360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2072763) (lf 102266124582956) (lf 2072763) (lf 2072763)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 1098989367538040880) (lf 3252619) (lf 3252619))) (node (node (lf 5838675991) (lf 9297933715856727310360) (lf 5838675991) (lf 5838675991)) (node (lf 16107839632) (lf 963865985822670894) (lf 16107839632) (lf 16107839632)) (node (lf 139104664576213) (lf 8117234002149041668108) (lf 139104664576213) (lf 139104664576213)) (lf 89620399194136)) (node (node (lf 188431) (lf 7822194192156302082076) (lf 188431) (lf 188431)) (node (lf 123159665344664) (lf 14228062292) (lf 123159665344664) (lf 123159665344664)) (node (lf 1958111) (lf 945837291111579668) (lf 1958111) (lf 1958111)) (lf 107214061289518))) (node (node (node (lf 11208302727) (lf 7822104113566684741648) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688749) (lf 92364211666984) (lf 62125695688749) (lf 62125695688749)) (node (lf 8929278100447367282850) (lf 1004423674591936554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 990883183661023270) (lf 3178821) (lf 3178821))) (node (node (lf 44531361882121) (lf 8043618164838932889616) (lf 44531361882121) (lf 44531361882121)) (node (lf 1728707) (lf 954857684640317484) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 7231871349203642138632) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3383707) (lf 9002920932959310135346) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527685128) (lf 1134990677303017496) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 133605092909203) (lf 14362001462) (lf 133605092909203) (lf 133605092909203)) (node (lf 206716307161204) (lf 7305676342096147333132) (lf 206716307161204) (lf 206716307161204)) (lf 89620667285532)) (node (node (lf 319523) (lf 837755296490635292) (lf 319523) (lf 319523)) (node (lf 8191345281055680184474) (lf 16912449656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178765) (lf 9002902902068126203924) (lf 3178765) (lf 3178765)) (lf 123158389325878))) (node (node (node (lf 684626317392527492) (lf 8264843985735028801552) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 133053390676130) (lf 123156577386536) (lf 133053390676130) (lf 133053390676130)) (node (lf 6912794663) (lf 1098987168514957382) (lf 6912794663) (lf 6912794663)) (node (lf 3227987) (lf 882798990016774186) (lf 3227987) (lf 3227987))) (node (node (lf 5570207763) (lf 9298113855443775946768) (lf 5570207763) (lf 5570207763)) (node (lf 4765294601) (lf 1008900882584829996) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 945830694041813000) (lf 1974385) (lf 1974385)) (node (lf 107212047826960) (lf 9002947964452679057476) (lf 107212047826960) (lf 107212047826960))) (node (node (lf 10537361547) (lf 138548666662936) (lf 10537361547) (lf 10537361547)) (node (lf 64327135043605) (lf 1080987063388209206) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 9002893890470824935436) (lf 16846250203) (lf 16846250203)) (lf 92362600939555)) (node (node (lf 26940786663461) (lf 10469621788) (lf 26940786663461) (lf 26940786663461)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244315) (lf 882796790993436708) (lf 3244315) (lf 3244315)) (lf 102265521111098)))) (node (node (node (node (lf 1335435) (lf 13087211598) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 8855401011470265925660) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843297) (lf 1099000914021089292) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 129749620228132) (lf 3440941) (lf 3440941))) (node (node (lf 9887652997286160605194) (lf 7822194185559232315408) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11585104751532957909018) (lf 783720901215895596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315742763) (lf 630578717843881992) (lf 7315742763) (lf 7315742763)) (node (lf 3309923) (lf 909834881834975280) (lf 3309923) (lf 3309923))) (node (node (lf 5704491029) (lf 702645112806801432) (lf 5704491029) (lf 5704491029)) (node (lf 5436465169) (lf 11677581358) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8707800026287440527368) (lf 16577880243) (lf 16577880243)) (node (lf 89620398653464) (lf 9003074071839315427408) (lf 89620398653464) (lf 89620398653464))) (node (node (lf 121506572230797) (lf 6420223628153316507676) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430134471) (lf 9298239979323086733370) (lf 14430134471) (lf 14430134471)) (node (lf 1056887) (lf 1098959680723779604) (lf 1056887) (lf 1056887)) (lf 981891932693938220))) (node (node (node (lf 9463472261) (lf 1135030262339436640) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 9297933724652820332584) (lf 26941189316623) (lf 26941189316623)) (node (lf 1876163) (lf 122606955348004) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 1062960569982205988) (lf 3408183) (lf 3408183))) (node (node (lf 5301739535) (lf 9297942718657935556624) (lf 5301739535) (lf 5301739535)) (node (lf 2072733) (lf 8264979109117012951084) (lf 2072733) (lf 2072733)) (node (lf 68726792429613) (lf 8707529810309797806088) (lf 68726792429613) (lf 68726792429613)) (node (lf 3449251) (lf 1098992666072973360) (lf 3449251) (lf 3449251))) (node (node (lf 10268893319) (lf 7895990173451506008088) (lf 10268893319) (lf 10268893319)) (node (lf 1728595) (lf 8855446057362144362542) (lf 1728595) (lf 1728595)) (node (lf 138554908754132) (lf 76969035464716) (lf 138554908754132) (lf 138554908754132)) (lf 878294296783290396)) (node (node (lf 1269903) (lf 774704905868115996) (lf 1269903) (lf 1269903)) (node (lf 1794139) (lf 131955757547606) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 7231925398996240449556) (lf 8658067553) (lf 8658067553)) (lf 107214061633582))) (node (node (node (lf 11208417415) (lf 684626316250775568) (lf 11208417415) (lf 11208417415)) (node (lf 26941055115281) (lf 1134999473396039720) (lf 26941055115281) (lf 26941055115281)) (node (lf 7315693605) (lf 122609640030256) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 7305793449980110340134) (lf 3342661) (lf 3342661))) (node (node (lf 82209907356971112272592904) (lf 9297996761853464100880) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 116561454579844) (lf 7896161321232462676012) (lf 116561454579844) (lf 116561454579844)) (node (lf 1135037413930598572) (lf 8117315064743311228936) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506559) (lf 9002956961756329164850) (lf 3506559) (lf 3506559))) (node (node (lf 10268893321) (lf 7896044216647034552344) (lf 10268893321) (lf 10268893321)) (node (lf 8929206032956583854226) (lf 983094) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615731) (lf 882782497342357516) (lf 8389615731) (lf 8389615731)) (lf 981891931620196380)) (node (node (lf 1400995) (lf 963856087936057372) (lf 1400995) (lf 1400995)) (node (lf 1810525) (lf 1135026961187029070) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 7748569341049868779540) (lf 3326221) (lf 3326221)) (lf 12483584058))) (node (node (node (lf 1138699) (lf 6346436645261274316816) (lf 1138699) (lf 1138699)) (node (lf 7852154917) (lf 1134999473396236328) (lf 7852154917) (lf 7852154917)) (node (lf 1892519) (lf 1004423676739420234) (lf 1892519) (lf 1892519)) (node (lf 3359063) (lf 1062942977795948586) (lf 3359063) (lf 3359063))) (node (node (lf 12013707411) (lf 9298140877041540218896) (lf 12013707411) (lf 12013707411)) (node (lf 50033081278475) (lf 1135001672419835948) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323012656) (lf 7231925392399170682888) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 13087408144) (lf 8707854102468317904964) (lf 13087408144) (lf 13087408144))) (node (node (lf 12550627467) (lf 1008889885857792024) (lf 12550627467) (lf 12550627467)) (node (lf 16443416787) (lf 1135039055815114806) (lf 16443416787) (lf 16443416787)) (node (lf 2072701) (lf 7748569336651822268428) (lf 2072701) (lf 2072701)) (lf 107213658636328)) (node (node (lf 11342766217) (lf 123155772080156) (lf 11342766217) (lf 11342766217)) (node (lf 139103322218709) (lf 122604673597448) (lf 139103322218709) (lf 139103322218709)) (node (lf 3473693) (lf 1098969576328445988) (lf 3473693) (lf 3473693)) (lf 1335374))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 963856087936253980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1135030266232520860) (lf 666609717040283660) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490079) (lf 936842186350477348) (lf 3490079) (lf 3490079))) (node (node (lf 9597722763) (lf 756683907470262288) (lf 9597722763) (lf 9597722763)) (node (lf 169332575715348) (lf 9298122875837170237480) (lf 169332575715348) (lf 169332575715348)) (node (lf 15503777959) (lf 1062972121565462608) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7674728333653995716650) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1134986279257047056) (lf 14161240211) (lf 14161240211)) (node (lf 128656485138570) (lf 963865983540707374) (lf 128656485138570) (lf 128656485138570)) (node (lf 132507124990160) (lf 7748515291257270468616) (lf 132507124990160) (lf 132507124990160)) (node (lf 1008895936393117712) (lf 8117504250012521594950) (lf 1008895936393117712) (lf 1008895936393117712))) (node (node (lf 51129237069837) (lf 963853891194765336) (lf 51129237069837) (lf 51129237069837)) (node (lf 14832804037) (lf 12483231802) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025498824900700) (lf 9003001976861882023948) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 94568939175980))) (node (node (node (lf 1089541) (lf 1008923977362178134) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 9298167905236374257692) (lf 59926672416805) (lf 59926672416805)) (node (lf 12987084341976450596896) (lf 1004410478975811604) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178801) (lf 1062947375842476068) (lf 3178801) (lf 3178801))) (node (node (lf 86321394720901) (lf 774698308798349328) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550758555) (lf 954857684640120876) (lf 12550758555) (lf 12550758555)) (node (lf 15906726059) (lf 9002641686692668473352) (lf 15906726059) (lf 15906726059)) (node (lf 3375473) (lf 1098986069003108400) (lf 3375473) (lf 3375473))) (node (node (lf 7822122132367603810436) (lf 6862963498122637312024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6510223377) (lf 11677925422) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157)) (lf 13087473688)) (node (node (lf 270363) (lf 756690507358601244) (lf 270363) (lf 270363)) (node (lf 16577650839) (lf 16107044942) (lf 16577650839) (lf 16577650839)) (node (lf 974943) (lf 765693303735009300) (lf 974943) (lf 974943)) (lf 1080971124496269356))) (node (node (node (lf 13221666949) (lf 5756068777307456864272) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 7822203205952626606120) (lf 131403384971407) (lf 131403384971407)) (node (lf 1892515) (lf 122609103093796) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 990907372917112868) (lf 3391803) (lf 3391803))) (node (node (lf 11745222795) (lf 981863889644208144) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 116559775957036) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 882780298319003656) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375485) (lf 1098999263142838320) (lf 3375485) (lf 3375485))) (node (node (lf 1253401) (lf 10200989720) (lf 1253401) (lf 1253401)) (node (lf 102158438020456222074355730) (lf 1135002771931463726) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 990868890009763852) (lf 8121147447) (lf 8121147447)) (lf 107212853133340)) (node (node (lf 2214830105) (lf 783712102304301084) (lf 2214830105) (lf 2214830105)) (node (lf 104576584825608357357895706) (lf 14630715482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 9002812830075578630164) (lf 3227907) (lf 3227907)) (lf 1335350))) (node (node (node (lf 13745036271623) (lf 702640710331105296) (lf 13745036271623) (lf 13745036271623)) (node (lf 11216124826914795126824) (lf 8264979106917989695528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2007269) (lf 1098976173398679602) (lf 2007269) (lf 2007269)) (node (lf 3440975) (lf 8707755006783841157158) (lf 3440975) (lf 3440975))) (node (node (lf 114908697043081) (lf 123154966773776) (lf 114908697043081) (lf 114908697043081)) (node (lf 5839118407) (lf 9298113870836938735660) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 7674611221371986198536) (lf 7449731119) (lf 7449731119)) (node (lf 734172510832263184) (lf 7748524331441874059332) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 1253513) (lf 10201186328) (lf 1253513) (lf 1253513)) (node (lf 51132995624981) (lf 138546787237942) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 7674647252368028483596) (lf 8255135803) (lf 8255135803)) (lf 1080953531236483100)) (node (node (lf 30239724216359) (lf 1134992876326273052) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133398294557) (lf 1080980466855444564) (lf 51133398294557) (lf 51133398294557)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065)) (lf 963872585778118714)))) (node (node (node (node (lf 1335429) (lf 16912769148) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 85769960669212) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 794719) (lf 1004400582834143244) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 97859890708516) (lf 3227941) (lf 3227941))) (node (node (lf 11476787339) (lf 756683910288834576) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578646) (lf 1134999473396580392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131956832239784) (lf 1098993765584724050) (lf 131956832239784) (lf 131956832239784)) (node (lf 3473761) (lf 8707800044979138199594) (lf 3473761) (lf 3473761))) (node (node (lf 1677893651) (lf 6862891440528599253016) (lf 1677893651) (lf 1677893651)) (node (lf 61028197556295) (lf 95665565122606) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 7453376393276635529224) (lf 7986896979) (lf 7986896979)) (node (lf 107212048367632) (lf 8707854103567829532742) (lf 107212048367632) (lf 107212048367632))) (node (node (lf 10478164982626875818004) (lf 8855446045267516456984) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14295802005) (lf 8855392020763685584954) (lf 14295802005) (lf 14295802005)) (node (lf 16980599021) (lf 81367081975828) (lf 16980599021) (lf 16980599021)) (lf 11544059948))) (node (node (node (lf 4630585349) (lf 1080983770423492698) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 774711498508697640) (lf 11611234445) (lf 11611234445)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 3326257) (lf 945863679390810148) (lf 3326257) (lf 3326257))) (node (node (lf 702640716170477700) (lf 95667175669776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1126002723126591642) (lf 1080958476085542956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16846250155) (lf 666607514862911496) (lf 16846250155) (lf 16846250155)) (node (lf 3482023) (lf 1098987168514752560) (lf 3482023) (lf 3482023))) (node (node (lf 954848893111279748) (lf 8264916047727113371672) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 132506252353681) (lf 1135002771931119662) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131093) (lf 7231790286609372577804) (lf 8121131093) (lf 8121131093)) (lf 981891931351760920)) (node (node (lf 221207) (lf 6862963500321660567580) (lf 221207) (lf 221207)) (node (lf 15101255833) (lf 119860995244116) (lf 15101255833) (lf 15101255833)) (node (lf 2056415) (lf 801722100888240148) (lf 2056415) (lf 2056415)) (lf 1135014320024813612))) (node (node (node (lf 4765048839) (lf 6862873421732043227152) (lf 4765048839) (lf 4765048839)) (node (lf 130853629116558) (lf 9297942731852075089960) (lf 130853629116558) (lf 130853629116558)) (node (lf 1990851) (lf 134148203995172) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 1099008059235991588) (lf 3522875) (lf 3522875))) (node (node (lf 26939175854093) (lf 1134986279256506384) (lf 26939175854093) (lf 26939175854093)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 990866690986508296) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506557) (lf 8117459203021131530290) (lf 3506557) (lf 3506557))) (node (node (lf 10330320810210796666888) (lf 1008889885857595416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 133605361361107) (lf 981886979388424246) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623476) (lf 8117315066942334484492) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878304192388087836)) (node (node (lf 6509830169) (lf 8855220867485170778140) (lf 6509830169) (lf 6509830169)) (node (lf 138003407855819) (lf 138553498501216) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 8707745989688981749780) (lf 3350935) (lf 3350935)) (lf 117660831105078))) (node (node (node (lf 79790579942186610048679940) (lf 7822122127965194256400) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959873587) (lf 116559507521576) (lf 3959873587) (lf 3959873587)) (node (lf 16443547845) (lf 1098986069003329604) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 8707854085975643488294) (lf 3211601) (lf 3211601))) (node (node (lf 114358941221000) (lf 79172890902544) (lf 114358941221000) (lf 114358941221000)) (node (lf 126457193447558) (lf 981879284820557868) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 891787497708060680) (lf 16040943791) (lf 16040943791)) (node (lf 774708755769425936) (lf 9002920942854914785348) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 6107389979) (lf 123155503644696) (lf 6107389979) (lf 6107389979)) (node (lf 64327672045637) (lf 117655797940278) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 7748515293456293724172) (lf 16980598971) (lf 16980598971)) (lf 1135014318951071772)) (node (node (lf 8486285992611741450374) (lf 8855274910680699322396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68725987057693) (lf 1135024762164019286) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408153) (lf 765703198936973348) (lf 3408153) (lf 3408153)) (lf 1008908582051905594)))) (node (node (node (node (lf 1335431) (lf 123158389325902) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 954848890963263516) (lf 1417261) (lf 1417261)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 114354578391076) (lf 3326247) (lf 3326247))) (node (node (lf 1155085) (lf 6862963493724590800912) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 7822203208151649861676) (lf 1531963) (lf 1531963)) (node (lf 16107995304) (lf 1099000919389798492) (lf 16107995304) (lf 16107995304)) (node (lf 3195235) (lf 1062947375842476080) (lf 3195235) (lf 3195235))) (node (node (lf 1677893637) (lf 8043483061248158040088) (lf 1677893637) (lf 1677893637)) (node (lf 1712209) (lf 8855274920576303972398) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9002902895471056437256) (lf 16443662547) (lf 16443662547)) (node (lf 774708756306296856) (lf 9003002010946742485066) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 10537361557) (lf 9298239960631389061144) (lf 10537361557) (lf 10537361557)) (node (lf 1761367) (lf 981886981401952314) (lf 1761367) (lf 1761367)) (node (lf 16980484317) (lf 945837291111481364) (lf 16980484317) (lf 16980484317)) (lf 954857689941966892))) (node (node (node (lf 2483200005) (lf 1080987068958376032) (lf 2483200005) (lf 2483200005)) (node (lf 129753983303820) (lf 8264916056523206393896) (lf 129753983303820) (lf 129753983303820)) (node (lf 1892581) (lf 1098959680724262932) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 936857579513495588) (lf 3506485) (lf 3506485))) (node (node (lf 774704907479523460) (lf 8264925050528321617936) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16980074653) (lf 7822257251347178405932) (lf 16980074653) (lf 16980074653)) (node (lf 68727060930667) (lf 7674512142180183867400) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375481) (lf 945870276460675120) (lf 3375481) (lf 3375481))) (node (node (lf 5838921751) (lf 783709901670432792) (lf 5838921751) (lf 5838921751)) (node (lf 131956429430928) (lf 9298122879135705120814) (lf 131956429430928) (lf 131956429430928)) (node (lf 139104664461525) (lf 8707529812508821061644) (lf 139104664461525) (lf 139104664461525)) (lf 107212585238552)) (node (node (lf 778263) (lf 7895981168451274506268) (lf 778263) (lf 778263)) (node (lf 14363033752) (lf 138552693194836) (lf 14363033752) (lf 14363033752)) (node (lf 137455464202462) (lf 990873288056373268) (lf 137455464202462) (lf 137455464202462)) (lf 963877534318641198))) (node (node (node (lf 13355786375) (lf 7895891089861657165840) (lf 13355786375) (lf 13355786375)) (node (lf 26941189333009) (lf 954855485616865320) (lf 26941189333009) (lf 26941189333009)) (node (lf 1876069) (lf 1062972119015325738) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 1098969576328527910) (lf 3227973) (lf 3227973))) (node (node (lf 44533509398541) (lf 8264979093723850162192) (lf 44533509398541) (lf 44533509398541)) (node (lf 1613893) (lf 1008900880974069804) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167084) (lf 7305658325498614562824) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408255) (lf 8117504239017405317170) (lf 3408255) (lf 3408255))) (node (node (lf 1261025489527668744) (lf 102264782405656) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8929206034056162730178) (lf 14630469686) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 206716776947830) (lf 7674611223571009454092) (lf 206716776947830) (lf 206716776947830)) (lf 107212853329948)) (node (node (lf 352291) (lf 10469425180) (lf 352291) (lf 352291)) (node (lf 9224371956933029675162) (lf 981901273039798350) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 7748542319452104507412) (lf 3195149) (lf 3195149)) (lf 131954482479158))) (node (node (node (lf 756688309476966532) (lf 8855139796094808195088) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 133052920774802) (lf 11275272232) (lf 133052920774802) (lf 133052920774802)) (node (lf 1958119) (lf 1099000917913403462) (lf 1958119) (lf 1958119)) (node (lf 3277139) (lf 891806189405732906) (lf 3277139) (lf 3277139))) (node (node (lf 5570453523) (lf 8855401004873196158992) (lf 5570453523) (lf 5570453523)) (node (lf 5436399625) (lf 9298167914032467279916) (lf 5436399625) (lf 5436399625)) (node (lf 62129722499121) (lf 990866690986606600) (lf 62129722499121) (lf 62129722499121)) (node (lf 837759150552727568) (lf 8117513256112264724548) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 12550643867) (lf 954846689524039704) (lf 12550643867) (lf 12550643867)) (node (lf 12544308438262509879316) (lf 123153356161078) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846250171) (lf 7674737324360576057356) (lf 16846250171) (lf 16846250171)) (lf 92363473469480)) (node (node (lf 22542605918217) (lf 116558702215196) (lf 22542605918217) (lf 22542605918217)) (node (lf 139103053766869) (lf 1135039055815180400) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375389) (lf 936839987327189028) (lf 3375389) (lf 3375389)) (lf 107214866939962)))) (node (node (node (node (lf 1597579) (lf 138551552344142) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9298122869240100470812) (lf 24741897609229) (lf 24741897609229)) (node (lf 12987084341976450695248) (lf 122605478903828) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359023) (lf 134148203610148) (lf 3359023) (lf 3359023))) (node (node (lf 9887652997285959254020) (lf 7895981161854204739600) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104751532957843482) (lf 9297942734051098345516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891)) (node (lf 3342691) (lf 936856480001851440) (lf 3342691) (lf 3342691))) (node (node (lf 117108525670547) (lf 9297861658262689251352) (lf 117108525670547) (lf 117108525670547)) (node (lf 62128917192783) (lf 116559910174766) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 9002947931467330224136) (lf 16846315731) (lf 16846315731)) (node (lf 107212584697880) (lf 9003002015344788996178) (lf 107212584697880) (lf 107212584697880))) (node (node (lf 10537312397) (lf 756690502929416220) (lf 10537312397) (lf 10537312397)) (node (lf 16577650899) (lf 1135009369001230394) (lf 16577650899) (lf 16577650899)) (node (lf 1056863) (lf 6567788569145960087572) (lf 1056863) (lf 1056863)) (lf 1008900880973791267))) (node (node (node (lf 10000343173) (lf 1135030264486920288) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 783718697763455016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1876131) (lf 14965669924) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 1098989367538040868) (lf 3424567) (lf 3424567))) (node (node (lf 5301985295) (lf 837748699420868624) (lf 5301985295) (lf 5301985295)) (node (lf 138550948757660) (lf 8855274919476792344620) (lf 138550948757660) (lf 138550948757660)) (node (lf 13429788193594314408036) (lf 9002677715489687502856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506553) (lf 990907372917112880) (lf 3506553) (lf 3506553))) (node (node (lf 14429659287) (lf 8264925054926368129048) (lf 14429659287) (lf 14429659287)) (node (lf 50033618231379) (lf 1008901982096457774) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416615636) (lf 801717702841630732) (lf 134706416615636) (lf 134706416615636)) (lf 774708756574732316)) (node (node (lf 1826971) (lf 9297933718055750565916) (lf 1826971) (lf 1826971)) (node (lf 51133398278219) (lf 14362280022) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 7305712375291212873748) (lf 8658034801) (lf 8658034801)) (lf 1135002774548742190))) (node (node (node (lf 13355901063) (lf 9297843639466133225488) (lf 13355901063) (lf 13355901063)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (node (lf 7852564549) (lf 122610311200816) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 7748515307749944885286) (lf 3162443) (lf 3162443))) (node (node (lf 82209907429036952849072140) (lf 9664315408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 125357547602052) (lf 8043735273822407524396) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399366828) (lf 8707610875103090622472) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3539327) (lf 8707854092572713254962) (lf 3539327) (lf 3539327))) (node (node (lf 1253527) (lf 8264979098121896673304) (lf 1253527) (lf 1253527)) (node (lf 8929206034056095482002) (lf 16912449590) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 936825693676109836) (lf 8389615707) (lf 8389615707)) (lf 1008892084880695324)) (node (node (lf 1466531) (lf 981870486713974812) (lf 1466531) (lf 1466531)) (node (lf 53332555817045) (lf 123153356161102) (lf 53332555817045) (lf 53332555817045)) (node (lf 3375377) (lf 8117504222524730900500) (lf 3375377) (lf 3375377)) (lf 13087752250))) (node (node (node (lf 2885787659) (lf 6420223621556246741008) (lf 2885787659) (lf 2885787659)) (node (lf 7852154901) (lf 8265096200508301541416) (lf 7852154901) (lf 7852154901)) (node (lf 16040911047) (lf 1062972121162809418) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 1098971775351783466) (lf 3424599) (lf 3424599))) (node (node (lf 14161191059) (lf 1008885489422041104) (lf 14161191059) (lf 14161191059)) (node (lf 12175328513094792527882) (lf 837765192095285294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 9002812823478508863496) (lf 16175194349) (lf 16175194349)) (node (lf 89619861979152) (lf 9003002007648207601732) (lf 89619861979152) (lf 89619861979152))) (node (node (lf 14698111115) (lf 1080947480969461784) (lf 14698111115) (lf 14698111115)) (node (lf 14295916693) (lf 138546787582006) (lf 14295916693) (lf 14295916693)) (node (lf 68727732019293) (lf 8707800028486463782924) (lf 68727732019293) (lf 68727732019293)) (lf 981891932425502760)) (node (node (lf 1384615) (lf 131951865233436) (lf 1384615) (lf 1384615)) (node (lf 123709890928797) (lf 1004423672310235144) (lf 123709890928797) (lf 123709890928797)) (node (lf 3490077) (lf 93461709930532) (lf 3490077) (lf 3490077)) (lf 1597518))))))
set_option maxRecDepth 524288 in
private def p25055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177632885dc800f1a1c00345db8d0e176a356c6af0d5919a635786688c471abc31146358d7a18d233fc6bd0cfd1ad636586c88d071b2c341467b8d9619ea323c6cb0c8d18ce36586328d2f1b5434b45cd8daa173233ec6d50cf9198e36a86628c8b1b54322463b8daa18ea0b8c6b502e1198635a86608c571ad431545d98d6a176209cc6c5027119be362866e8c531b1431445c58d861712338c6c30ce116a636d85a88d3f1b7c2d4469d8dae16a234dc6dd0b511a6636c85a88d2f1b4c2d444358d3610d2304c6990869181e34b84348c0b1a7c21a46038d3a10d20dcc607037117d630481b88bd718140dc45cd8c0606e20b8c5f502e104e62f58138800f173400345c98b92001a2e3c5c7000d17162e280068bf3072c20784250d161b2c2fc816b031e1b242b085830d121b54322827f05390a661608298853b0b0414e429f85820a7a1e2c41107890e6620983988737104c1cd4315882a0c52180c2cb06010d1616683449f87103c211441f881e107a210c40f08410b8616782e0825f10640974fc183b63f02018c2cf00613e562348f949f2f07447cb4fab893e3eaa7c4c2d31f113e2e2918f8a9eb70b1c7ad4f7785823dda7bec2d31ef90b7e16782de9ef310647bc4f37808a3ce21fdc3fb1e6d3d060238f40841b0774106421183ba0842107c1dd041d0f4e20c83d285bb0b3c16e42db859e0b6a182c2d306090c0e16983028a83077c2a0435785aa0d5a0f8c1db03e107b60ed81ec84270774109427383be09ca13bc1df04ed0d7e16a835e86b30b541ac43a988360ea213ac1df04e909e60ef8278842b077410a42f185a20bc2177c2d105dd0bae16882ea85db0b44176430785a60c1a184c2d306110d7616a835c87b710641ed43d788320f5a1eac41907a90f6620c83d88857105c2154e5f85a2397a7dfc2d51f7d3ed60ee8fb488a7114c7e14f7183be3dc27f8c0451e7913260ed84c89fdf119c29d4fed81da01640f74feb82a23fa634685f18d7a17c27f3c4ed049939b6221853a8d031a4c340463f8d7a18fa6d0cda11cd93f961c581289fc7132c26784549cbf018424382f09b47032406380249b4336846d183751cbd36861b683691b413f860628f4c9fbf05ac0c74ef786da3bda7eec17f018207127edc46509253f662e083ed1e3e3f5e0e58fd58d2a063c300c6530c013ef67de8e2f1b220d9c7184427881e109a170c04105c13f4e20d841707653f4623e84929f9f13ac27484549f9b108c7e5c54f1f931a3435dc6bd0d753c7e20781cb07da108a77fcdeb1dfe0dac78f4fc78b561662736cda51cda0dac7324fc59d4e36ec1b58ec29f87111400c81f08c37194430d4fc180aa07c27dfc41908360d5a242c485090216da7decfbd1b2e0d8c6cc4fbd86e20dac723435b85aa0d6a2e9c6870ba53eee01f816300ed3ee6168847b05dd3ede0ed847d03d93ed6258809504253ece2dc852d0b05081e0eb807f040d082e0eb807f04153ec65e28bd307c22f2a7d7c5bb0b053eb601a8fa89f57075c042820a9f53116c16c465b8d0e196a7d3c39102ca04a47d2c2bd0a793e8e23585930a753e862ca8f9f871214f2799c4871e653e7608e818e9f371394162825b017608fa354c6c90d961aa27ccc4e5097613ea7cbc40f0b860cac2124f9588ca38ca682cd0509ee33b27c9ce1109ee38b27c8c08504113e3e56684bb179d3e367c6846108ba3c027c6ce3308b238d26fac1fb03f237d2728ce1103ee394278ecf8d1de6117c78e4f8d88b2116c77a4f8b82120d7a147c2c3051d3dee1688f7a9f1302341824f8786560c7c46f461f8daa187a7c2c68b1f071b2c2fc4f818ad615a422a4f7f87c62b2a729c0c501d902de70b8e5303ee33ca059c0b3001602da0f7c1db03dd3df604683069e67076c7994f7b80b60bc27bcc571069e0f5a348c6930d213dde2b3816f05393dd62bb8f7389d216da16fc04705bd3dc6291810904ed3dbe06280e88ba3183436285d09edb13b42834f6b898a3da6351860e9ecf19f436a85ec9ecb126c2614f63854e07127b0c6570d471ad43514f5f89ea0cd232fc65f0d86182a7aec01f00160b7a7adc45f00720dd416c4f5989fe16da7abc09f0cbe1b0c2ea4f55826a15140aa8f538aae3d462f986930d7d3d3e1c881289e9b13b41274f4b858604cc2a382910aae3d2631d86d50d6d04be2b683d6825304bc006812880f701ec1138225194901ee64d822919a101e603d800900f13d161698f44899311f40ff805d03e11316264842d0989056630b81c502b204927a3c49b098d3d162588095060d185e07d80f90389173e2e786169e871b0c32f46198d86186233bc13f0389172e2e586769e830b3c1c782dc8ceb198435a86749e7f119c2348e349e7b0b3c23482de9e770b3c17046158d86185279cc2cf05bd179634784df8d5e179226dc0a70349050e0a08143004904f626f843909b504ee09e813b00493cde2b6817907ad3cd623285069e6701840f84f318c8a1b54363454181fa09da29ec541087614f273ecd591aa208ac73e4d59844e089410c8d589e5f34f470e82231bfd3cb67278e1f0452352a795c22b044e35920f1c1d303c53ca6402833f10053c9e1df880485c70b8c792c32506362e92171cbcb064e23a2018c04505c500ae0158031005200b46944031805632a40198c98805700ac01880371935) (q (ReplayFast.packedGroup 6 0x43ce24f82fea1e3110418350ef8d020e6a2e8c5d103c543b620a80bf03713d7e0668f5ea1d7004c05750e9810218442ed809ea1cf015c17850e588de0b6a871c46921a9438635184c0a1bf146413a50dd80fe027a86dc429081517662ec860ea1b3119c29f50d7811608321a1c0f706850b86237838d05c143560208f38a1a70b042b086968c27184c0f1435588860bbc1aa50d183ba076c125435586aa0ea228ec5210a390a362a3826f0519433e197842aa08f02fc8234df587c2157c2de81cb1bea4102866c1810af20f5a839c5bd20e5432e0e78069064e3fa2864c0c101860092863c16b0ac20a72862c5bd07c21092829c1d10642414a861c1d1064e109a860c549026e0a4285fc2b309dd42f61f78190a17704d42a28398a17318fc32450b782ee02d285ac6470d3942ce1be83a8a16304cc2a382909f1f3e3c5e550af87c2247a856c55f202d42ae0e78154a15315142a94107826604d45544103820e040c0e250a786920ee2725c2291c9542964ba83ef1221428e1d08394a143002c0098076a06b17040e79034a13f002400980b482ef05dc0e245778ae615dc79a8454a09f01a48275069826e41a284ec08b2137129c10850998422023c04580eaa12f0c9c47550958a3214fa849c25d013234f2830c56720c1125624a8437092d41f605e81c9064241042f280dea09b04dc2a481b90c820a3a068c1c9022601a48268156819f05ac16081c901a2063406780d30bd617c40a640d18bf617dc2f885cd01a20532369d07d02f609ca0b9c6d302e62f42848c46b0a7541f67b8907d04e905ce1598172a11f12bc10941738afa2e1c84783dd057204f4568826109762d741378e9704e6003400d817301fa02c40d2508f8afa423c5e682b9027a2b4413084bb1d8a0ffc29e8bb50a663b22847c5a305722b42845c33508551b4e36988eaa113063c0d7814ca103044c0e3818e8da72f442be9081056202cc09e86d304c22b422c2c55f0b091b4e50086d315a142065e890812112422c1d88a0107e22ed2845d08b140142362f98640a11707244b98b5d170e044c099826f0ac205ac0a8829d0c8e17ba80ed01d032942268409089140207245ae8b8704de15840b5829d0c9a17fc7ce83b11769422650081c912e62d745c390878226421613790638ac205ac14e9063031d420e5e683ef140142065e6832b170e16ec2fc8a00a0ff16f42fc507d8a420f5a83dc6db00e941e6334868ea0ef09bc7bb507587d6073c8395071826e41c2839cfc31beb37d42c1507188260b042a4826f051e41be321869ea0db02f405d8b2ca02f16f480b41eb849e07ac14a506b85aa0b4c1ea5061840a3e6c830829ea0d315241475037864e40da833c01502494196299811d1bd53fd67fa818c8d6716ec0e484bb01321aca81cd0390ccd19b62fa866ca0c717fc32650618c8e1882368c16b0ac21b440c8505f82ae417681980dc9ca317c42f546cb82ca04a22d1c4bb04c20cac2de8f971ca21a3c2d186caa0b718042c15059808602b22fcc3ef0bf10f160b683c4a0af025410840738db601ca82ac1bd01d93cee269850687270e4c79d46838d061a2a829c0bd01bd41460b981750049413e09981548bd301ac2f4504da06603827f4c4271fd2055a825c53d0a4941262a585b6a08f139c189451d8a3a16da822c4e7047d410e01a809ea0830fbc2de8424a07f05ac2b0829ea07b129c1074d57844a355a33bc41b0ced40ee102829ea07319fc1cd503783a201a481ac4271fd20552728c5c31ca23e5a816c099205913be124824f09de084a819c5f10bc540c60c8902f9f061a2c21046138c261972816c2610176081406f8f9b0bbf187c2ef502b817e0c52814c57907b513462688454a04f0f6c1ec8349081540961738549026e0e6a811c07101d13ffe2718ffea04335146ab82191abd407e06180eca03b17ec2f881508da31614300c6010da1406e1158d56a03306442fe80de83df080c11b405580aa07ba80bce510849405623682daa027059c03c5011880210aa807c17907b140367b484c6a01704840d24ff39fe613ea7eec5610d26139410286a70c3e19147ee823ea0131ac427e5007830215e41ec5005822a063a801c0c5049940060628fe69fff02f41894ffd88ce124a7fdc16b03213fe627182e706293fde0c78ff59f0617ba7f9cf99084d3f760d8829e9f53059c0d180ee9f331a443584f9188f6124a7b9c46905b517a607085e909f917f626f85fc8d531aa42c24e518b0a37d635a868a8dbf186c30246dd8d2e1a2236dc05100a60712003c0070c051b660dc869a8d67037c27d85e98bd21aca36bc5bd07de3f0a36ac3691b611b4e25d80991ac51b2e35684fa8d9313b412546c58c9e1a52361c64505390426084852304f11af618b809701dd1abe6fa8e508847170421146938b763e62343c4191fb915ae2b58f728d0b0b1c7d44653893e3e4211fc2c5047d08260eb8208884b103c212429185860a420f4c1d503d10bfe16582fe851b0b0c146428b85860a2a14dc2c105350906162824085b30b1c16c4343859a0d0a1a3c2cd068d0d061668340878f10441e34313882a0c4a2fac6530be9193e329864e8c87194c32146398ca618e22f4c6530bd106e634981b88bff1a4c2ff466b8d2619aa328c6930d09179e34985e68be71a4c2f9462f8ca218ba309c6510c25) (ReplayFast.packedGroup 6 0xc9c19288e8a303030c0e24dc19b8209ec1408eda9b83378c13e8dc09dd73bac13e827b1ba93bae6df82811da13b2e775827d1d9517460fb85d100dd1cb628e827889b706ec26d472b8e561cb422a4a17923a046450b517f839a073c47f428784de0a1a6efcddf1c820a0478d44db834a136c051813aa2fb022c109517b8b5a16628bcc32f01d545d60b69174a2ef072c0c75175839606428b9c5c121513106140827f188145c620d841907c62ee28b7c41b13f145b61f08974a2d708cc0585059833e022c1179058a2d3106c20c851706bd459e28c853aa2cb19f435b4c838662320a61dc41b187500c62378030a2c7105c1995161833e41628afc1fd1f814576021819f0249456e224843b09b9453e045914ea2b3022c1084c23844e308a606cc0d1f2e30428aac277055d454e4c58c5ca1eb31fc1df8c8c9cbf0df433c4381870219e25f4c52f17d1315e115821f18ad30b61988c2c98f30cc463c4383894e084a1acc38306b130ee61d8e5f1889309620d90f505d919b6612827d183d1726336831281ef0b2c89180f70b9142be8578c8aa2a3314c72f8c72a287105c20c83e707da2f0a610cc210436308a891c3bf224544c61158c1ea22f11ac2c991488a9f153c888c6bb0d31442e07383328b93172c2e45109839e17047e191079f92155a85acfeb1f8542be1bf83589eaf3d5c1805045886e441a79bc46d1e6d3f361df8363175d100e1c484029f7f11b47d7c38705b53e6620d8419060a0c0c00d844906bd100e20b841908053e5e20c8f8b812a450a68cc51904f1332e35d8556998b105c20d83b89317106c20c86748c2700ec30982d88417082c662898b07de2632662c3e307d2264a65ec0bf208932d620d841917720f845e04cb18b860cac7cb8f9909f932be2b390b520ed32b60d484269957112426e4c0184f6303a1acc41b08320d6233cc5171f7d0d6607f83588ceb0b547c5461b894a0c0a301cacd07c22b2a284c5bd0b0d130e11a80b2893f126c219c45b222d10be20783eb0a563f32105c917215e246204fc103221101060208047001a002c7b98361013e142c1058433195203d41e1838704e6333c19e82a1219a33041848ccb077e127c1a28675085d10ce04f82810865125e02781e88867027c02080470786002c023804104161424261809f08c2142c7b98361004e0034004843303c6182c3388345077a0c2465a83bf092d10ce0f9860303e210ca301c44304ed10ce2198caa8987027c1058041008e009c005800901ee03d465884c30c16142423081e303e632bc0fa8cab0a1f11f40f844c38016011c020820b01ea03dc6588f731e86143c65e8603061232d424d84c28c07003419e8387219a09ca287c0f5008e010404f820b1e86002c07b850f0b2e32ec30183071969180e8a9842e8a1f011c0208bfb196211a4006850f09a9142610b821f229e32b2261c42f092f0e1c65d443383ea32ba105c20b013d10be0409110885b191c14e420b801a011c020820b07870f0c13e827f19510f0e65882811989082e2248276813f11a402080270016334c04f8d190416349c115845d0786182c0f181f3060e110424943c38082011c65f80f519a63dcc1b0820b1a4e027c68c800d00161864338827b19fe0f0c18483bd068a14248aa43c3889212c413c8ceb052e44c2105c041013e34646698047197e03d47b9836108d20034005833d094a0c241de83c30c3219c41a291230866142467f915122b233ac105829704f10f0e7b9800b0082027c68c84a506120ef46698047197e03d41b08469004e003419e860b04f633fc8ac9151092e33ac216842f068a19e430d860285ff141426a84412215027e005804119a6011c65f827b19fe456417f8d2701023dcc2348027001a027c24b842d098617547a18301077e0f0a261c02700823dcc0238cbf19a6002c13d8cff22b20204261409f8102182c30886190bb6027c0c58d25229a33ac24f860384160a5c139449784f633fc60281e303e6125c287c4ff0a3a09da17fc0810082011c65f8cd31ee611a4013822b05fe130e04f818b07870e1c69242ff89361174115808103a6300460182cd0baa17742ed8f430d4a184417f83010986131c0f183bf078613d42dd84e31f5e07cc24886c708e21a5c2878602a2ab09e414b82a122a9456610b822b043e349c6759157894e453a8aad13119d5454e24c849f195a08c410982a104fa32c28a8c4a7046245348668212a29f0a84109514d8b2e45228a5c56d07a54526253823109b9451e25384d8a28b1294183514389620c228a0c429066144fe13d8ee29ebf126c89e8f5f098544f6040809aa277057c0e2513982f20f6a89bc27d1b8944d61508278a2670c1c6ed42ff8102126c17f4e2784fe389a898c49d0446082a897c439086e0bbc896c013060d327e019802d193d44ae00d80b4a25307d40f151278d6e155a892c01b0161448e07b851106894486876869aa23f0e2c365511d8c2a07a288dc01301614466006801b015d445e16c8f610985442e232910aa22b08ec13351138456078a888c3bf06013da67b484c2a21f096c261510d833e02d2885c505091944261be835a8dbf127c36f8faaa20f110426e5105807e058c03a5103826a42a4880cf5102a143fe23585910a7143f6224853aa1f701fc04d50f988520cea87bc4b1012a085287ac0091e71))) (q (q (ReplayFast.packedGroup 6 0x17c47c19088a39f06bc0c74d69844e356411291cf0542362413e8d68a3d30ec451b51cf887610e41138d59044a084c6c4801b04fa09e46b451bf8232371a8d5c26f1d0137166e2828104f63a448a78ee29b8b37b46d5827d22fa0a846e2487f87de41047c2819490fb21fc43e8a39114a095c54d4b439686094c4814d4990ca044c4254d3b9a76352227cd1b909f134fe694827f1a7d388e13f8d8c9b2738ec6c9827f1c4546965a28253120938ce044920a97672ecc719507ba35600f490585b5007a41ea0bac17502fa0afa5d9c2291a8122361148e3890ff2234130825504be21fa4bfce430452351227cc439086e13cc27c897f092a07fc23484390b6a031407891b11ca60a4c7b781c5237e45f40458331056a0acc21480b500120034021814507560e847de8bb309762eda7cac54723e1382e0c082ae80bb01740f8497f89f20cd44bf4d499c16086c6a44cc18c6618f25f4c0c723d125fe5f4843908d2125414981ff12fe3e52506c21d198125fe171842b11d2469418e80db2392068c4bf8a0d022632a27cace431c6e08a46a29159241238b269dc229043a34ea7c9c3c319a538de721821d1c0d38b66668e371c592fa624a81ff08d210e421b84f324122fa427b8f9497d33e4c72145c78b5a473a0b9c13502662db20b8c52d1f96109a08bc52d17d103c60de91f50491020e0b98bf680cf14b42dc80bd082a07342a986bf0d6e17cc33581b921a61a5c0a88155062603c4041855f0226045c03381710b8d292e0c08179057d2236525888d04a222e2525c25304ba292a4a0c85b04a625021d2c05f074a0bc231cc6390d3d0a8e1518278a43b278c81ac1cf0a8e04cc2e0921c9ef740d47bd52218c721b0290fc11d1b8d4876213868d243717c431f86bb2435481e2b090709ef716d41788f7b0026481a90dd19b02a209fc2a9520584de466a81ac5b5074a462400980c9240913e627c903500ca1254149893124332abc57c813309c2485c0aa81532156071c08c8af313762b8c15e82b315f62afc1d585b90ac241c457452178a8e17b42f9863b0d7e0a3c1378abf056a2bec8edc5b90a5a154a36cc54702661b628e2c439086e13ca8d9c4c9038940d627c8439086e119c24a829303fe24c45578af9026646cc45291c500d20c5c669903523b62bca8e2c8a5242e471466980db1c89485e8d28d4501a6333290ac5c1039e109a909c27f1be5484633586bea41f067c059520b833602b243ec87d04b2098c44951c98086472227cc4f92373080424a44f9887210dc24a829303fe13e48d9d1b909e53e567ca91b319a146e68dc91d101c6119c21c85b5236245f404582b505660a9c0e28331085202d4004800d00862b4c4d881450ee20eac56351bf9f2a334417a92091c7113e68df84f9066a482a906d0d30d6d482e27b8469087210dc7c984f3241316d47dc80130192481e02f920589de3d8c12444f98b7e11a421c843709c23e5466882f905ea13e47218e390d560ce47dc82eb0d7613cc214800900260054064839d0756155c85f81251f7a151c5535203801247fa516c23b145921f643e825b145948063158264a3ff02240cd80b4a3fb0eac17551fb9092096c49151f99522096c44a51ab801646aa8fbc0d311313e4e6668f931c6f0bd471b51d1887210dc8e851f5854e024427751f3854e084a8f8c5c1220d476e2d691daa3df16d413b8275054604040e251ed834204a28f5c1cb220d47a60458248a3cf044c8f2cfeb084d478e173839aa3c30ad413c51df8a8e154a8eec151035e06328edc52f0a5a2b8c8e78afaa3b326ec1598abea38b16b429691c515f5475e2da819f23ab185c09251d3838203a28e8ce5309e5473e1fe8598a39b229c12d8a9ca37f229c4998ab115b247340998415057a0ad44de91bf1581473657e8173114d472e573852d15c947260cf8125003602b28e3c113203b071c80e51c58b32470e0d180b2a383040c1af51bf8226033a883d107084d46f608c89b4a377176c89e51b9887210dc07480c509e546de05084269997151c2ab40a18d1a151c665409d8a8e2aca000c0a1000202728dac54720dd42de7dc800900be42da02bc0571f713f267e48426a3670bd471c51b1818a09228d7c08b016103de04080f6a35b18ec2e851ab802601d28d4c1bd01d1469e073803d016142f602b82ee8ba31adc2a941d9805a174207bc1d901ed027e72f809e8dbf0b2c36f504d882641327f4c1cf1fd115de2d6857683d703240f5442f8b7210ba856c3e1215941d60e590bca0cb16f483a504f839a413a3b8c3f120c91bae3b886eaa31b11dc8c6517587c645d2889c0332225467e01a82d89e8f116c7a350ed858a43b27fcc31b1ff1108e20784228d270954349509d8446467a64fc03b193d41060e590409f5b0b1c7d6465383ae194a119c23321390fee20c83faa34b035c06d8c9a8ee3095c12987708dd71bac12886eea347003c0088fce970323445c1832117014686536832114e9467e03f849d04110f261e483089f77015c7dd519d88ee11e42db519587f246528cdc547051d466604580870499465e2129079062946561a4919382f20f5a8c8c5b10b5a14947e7518f888a10f4246435580be0bb20a0c01502820d528c6c4a108ca11528c5c20100f1462623f82eea30f016c0e25185a30a239c18e8ba4a30b0c9c18c88dea307) (ReplayFast.packedGroup 6 0x493e92e8227043a14b4927525d8a5a161a927d24f1e59161e2dc8586a4b705b468e52598632259a92bc5610535495618c8a6ca4a708641138e8ea4a33cb410e924fa2b23832926c5bd081e13844a389730a8e14b42a986bf0d6e1a44869904112ae0acc488524b9242094449d4d6985ce15246b452498c7e0a3a8dbc251164d3fb6108808f01d1161e2c386cd0d761562735c1cb236d391656683191589328677a8e451cd600ec0fa8ca099d703bc6709159047633aa02ac0551fd933a610c8ce8a48f14dc2e35245839e10bc29585a120c9359e0348d66a42f08141378e82a35708148d54d5991be230447688d1082a485a69dcd591a75490e2dc852d118204cc2a3886b038e044c920d1010aa548fe2a98547109941be20a81330a8e41ba91ec411195d48ee2a38caea47301a40e6815302aa413c08c8135160e0eac582523780d2073491a8d05138e02f44e0903381ba40cc8274d05a0be044c0d881b51a0948d604c89c4a4672c2c1378b1490ff044c43f505f839a0264089905ea46317042135219863a2b1290bc5470b7214b4904d0d30ba1475e31d91d6a40301a40e6904f02a6055408c81351dd147e629685b90be61afc2a98547154547165728ac107da47128f7c27723de006c00a80caa3af1914145823b0535474681a8aa288433fac2105089822642228e6c52d2411053e089904107de1a3434585f11f06053c0d79176a38b05ac817d02f22ed46f65278253112146e651d88a704ae2a7288ec8a904ae2a7a85bc597085542ae08981191429429e6f180d71a71422e08991bca0df09bc2b085b91fd341bc8cd4fd7839e109c3458f83022647947f481af1f27034c0c64caf858632ba712cfd7084937067c28fc29427284c81a89da9b2b37047228d9504fe38921e1c3c31f2541ee09a8d14a07341ec1298b0d20722c5a83dc8cb11b240e609992049feb21dc12989ce9ef72be455789bb0266485c0e38f509ecf086c6a04f5182260542787c52d15ed07a623281e89e134734779c25504c222ea774caa71dcb0eac5544ecba3f23a1e12a826111553a16742826104b62a62742c8b704aa228a731c52f1dfd397609985bf215639462f98de18d7e332a6e2c2bd0279364e1fe908a9afb051c0898a1699fb046467e4d77822a33f62978cfc9adb05ac68e4d69a0720c526b3c1351a263d9c0aa4d13826a344a6a6c133233534760998d1582263412689c2e70a8a0e6a687c5c3084d342e7758d929a0b071c7fa815099fb36b410c8d9c89f306d418a42039d9638aa0f4d1b909f2080c10c822703d212548e280c51ede10e41498cfd08ce3712078c0f10389340e01d82d89a033bcc68e4cfd8086475a672ce5102a1337e08281c499b33d440aa4203a372080a66bc46708d23432650c1e30c1e18ac135420383d24714062820301d12fa685383ba8c0b0dfc1d4450d99ca335c2868d0e8b9f3a1472e8ee50a1b08ec3294203887213e424a81e923a23df407181ff08d2119c0f981d308ae16d411c91b117d245f41018ca1066242dc66c8cd51a06343468082cb0936125c23a85cf0c0a14341508cfc99b300ec0f1860b0c1e185435184291a0a125c6708cd919be3372682cd171a1e344c66fc5811e8d32961b78cdc994312540f48239019a07cc27c8457005a078c900860e840710e40ff91b122fa080c5f4823923a2038c23481f308ae16d46508e871a1600ec0f1860b0c2a125c85b8d14994310e48d8917d17d208e4071846908ce115c2da802d03c6182c30886150cb60cc485b8e631942125c7744ca185ea10a416c8f0f06de3c4a498c5c1114b05547a8855283d313e424a8de103d2089c11284691ae63c2417c820100f50d0e49881e283d313e424a8de103d20d0c45249318c1e18ac1334343926212520f4c4671ad2080419a845703e611a464f81e30c1e18ac308865b0c1607a46524265871647b20f4c4f708d2119c14981f3087210dc279823904ca07a40698d051a3e1a147ad836106de32dc8f68d1a83d308e465084691ada119c6c086710c2a07cc21d843703fe353402481e9086211d46bb8fb905d600541cb839d04ee35f46b3836906853296100846903e6115c64f81e30c16183c30a862b194a07cc21c843709e608e413281ff1ef6034c68a849719bd32966528d7305f23c227a5c5bf1e953c2619a8d7e9db344743054de1892a13e421c84371bc2089c10c84f3066a0a4c83d84391e120b8c21591c91f4237126f0cde1114a24c6149893100d24862743cce9048a337a6f0c43b1bc213dc05982b3033e09d419a84671b81399e2a3813300cd378621d84391bc2086405982b3033e45f46d582751ccd378619a80b3056610ec13a819f1d0e378413d8ed8a1c343843074f09886e3474747824508d23dec779cef305ea3c22745c1d1084e17962f280dc892f11d424b4e8786520c6c44d4ce79d0e3a2c17a8ce6a45f18ec14842a3820a0a8a2ecc0330bb243ea916c033000217662ec81e29ccf09ec7404e639cc6337c17a8e66a41316e490443c3878632fc13d8cfe8cbf292c1ec41958cbe0c020c9c193034e0652915c52d0b7617ec2ff86bb0d9e48a67d985a10aa1489e01b81e2a44b1adc31d90c1075e2ba2911c52d1f964102905d06f051948262ac81578d7e17cc0a9c1570352054a8fac11d1fb142260e483ef208221fc346868b01a6)) (q (ReplayFast.packedGroup 6 0xa4c26d815f056a18e418c84e108ae051c15e85c104a201342a389a10396109c346867f0d7640942a98a650a5e0eb4531404d858a103c4cf8a5114aa1ddc3ba81cb040a05ac05f8319084e1a2430f86450cc61734120829f053240ac02685650ac609c417482e70272181a32fc20504de46ac1138e008c7307a4276815f057a0ad42e084cf1602332c35f86b70d2218ec31c8fc307ba119c8bd46398352072c8cd826f1385161e0e58319220d057e26d81e909da10dc930829303da10e40af8587110618e41288a8b14f62a3c867832f075e0ec47cf909905d62a1454082e70a6639a411d8e8c8c732cfc5268b47165a433c0f083af07623e7c1758b3516620b9c71d458783d213b4930815f09b6218412e8251087610e421b81e10cbe161c5978b41219e0ebc1d88f9f05d62cdc59982e70a5e38ea2c3c439087607a4276926102be218426d825d04a2078432f84e10b0e0acc518852d0b7248cc58a8b2b16160a141608561082a151c31c45878a5a10e421d81e909da49840af886109b6097412881e10cbe0afc34390cf07ba3e7c2c384b524a11a1e29685b90b5a13845958b0b082a0b0c2a385510d6e1ae434b86330abe0a1459c826d14960abc8ac8211011e1a1c0ad80e88cbf16b427091ef116e22f445588b10b7214b41618547082a154435b86b921a61a5c31988ad0abe0a2415988b510ca292c08e82af1166084404a83f30cbd21860f484ed24c2136c0af829310c2223c54691bd1463433c1978fa890c307a493084db02be13b4149843714622a3453e89a9237a433c7cf83af076205941758a870aba21845414a31a4c2057c149888f8b7214b4529854714ea29b41d7855314e21afc173813721dd21861738a908ba30a4c521415f89b607a4276815f236e49841498a7702bf136c0af82510b8210740f484ed0ba20acc430925f16222c6c2a38ccb04de441c35b81a9110318ec8cd48618ba20acc0af84db03c209442e081e909da14b42ac86b90c660a14580826f16251e7e2a392088ba3136c0af82510b8210740f484ed0ba2497c5888e6b13a5174626d815f04a217040f484ed1602151c58e89c50632488a0afc4db03d24984149888f04a6170420784390b5a1384430879f11020acc2e88a5d14d6151c6578a8902be0fe434383070cbd17462968a530a8e17042078a6f0ba12206930829314f214b42e0925513460fbc518479f83d2498414984db111e13b421d84390a7a15743cf82b3041e09d4529921714bd1e7e93082930f3d21862e0840f09da13848de888711020c6429685470aa61afc35b869121a64104430488f8b82103c27684e1148a28fc52783190a8e14b42a986bf0d6e1a4486990411481220e441825d04a222ea441ca4d04a6223a430c8610566220a520c99d05662902537d26321a6297a3cfc55d0b82294c2a38a6f0aa61afc3488f1f13451576297852d1505136e0f484ed086e498414981ed0876136c2ae84cf057a0ad413a8e590f3e2a7451d8ab1137a2b0457281e7023a09bc0b28d9e8f3f07a426d855d099e1e7c72cd24715991e7e0f4926109da1b7c54a8ac70a5e119c72c46df852628ca2aec4db03d213b421b9261052607b42ae91b9153a2bd457e8a3b15622b6486781e7075e0ec47cf82eb15d62b9417385331cd115768e584e103d213b493084db1cca40bc22b83b1058a2bdc56b879f155a3c3c72285b9082a02fc2a381e70aa21afc35b866b0c3e434c34b9047205609042ae82e90dbd472e930829309b647a4732502f87622a62732c1e909da49841498a950a7a14dc5198e5984ae07a4276843724c20a4c0f684f508ae2a8c0f384690a06399465082f919c3059c6704a91823a375229bc52f2395136e0f485ad205e136c26785370b320f7456885c1083a391420f868d0d76332c551460382ca365226dcad103d213b4930841d1c8a2a54548902f086e0a4c0f6843f087a10ec21c92750566048413a84db147a2acc56181e704de140c72c44db8b821074722852d24de16b41ee86030cbe136c3438306a4eb49d42e0852d24de0fbc4d852778b8214b49374a9183d2107472284ed24c20a4c8dc92730b822a44449854703a2441a93ac5c1156639ac4df4a31a4524102517ca2f1462151c2b090d30d8e3eca939ca3304ae2262817c41d24c207a414984ed152649cc15e82b51c8a49d493b927915b22b0481789bca4f3170420f868d0d7614bc2ac527787da26c293acaa715ca26d42a391eb8b8247aa939c41d086e07b421d853d1c8a2b1c939927515fa28ec558853303ce49dc73882b3081549de5588275158209bc72d52758b82107c04ec68d0d7614bc2a99229013949ce1f58ad2a4df48a420f511da372170488e852d24de0fac9148423083e0744938c319113548a6346868b0d761ad4914526f913a095c51a511da23a28f2549c40f09c22a5c54e8a910a5e170416185470aa61afc35b86910d2e3c7c4d582b3057a2a4c2b08a9ea477103c4b9894712ae25b42e0923aa05f04740b5831903960fb4817526d811e08425b3ca1116ce496c5ee4beb943e2dc492d8beaa4d70c645d55269945640d44f3526797aa40d45af526587b606ec1d4526395a6094453c526183d2122c14a525f965e0c645a04421839e04cc2104d69817e04dc6b45251a4a2161a92ec5830c02063a928c22724a12cc629685331661) (ReplayFast.packedGroup 6 0x2a7c56d8ab311520b1420a80bf026618040b685eb0b9a17c42fb8f930299180657883f3150517ee275804d09250dde4dd8afb038e16e4296811322060eac5744297831e18047d9405580aa0ad48458297136a26b44d7852f0266151c137828719820a3a14bca8d052a422c55c81c7052e433c19783dd040203bc04b81930bf617c435d815104e204cc2978aa6852f2a3402a908b0252181c55c84e9056a083c27580b3052e14bc1bb81e90a0610aa1bbcdad152a34e411d8da522be47dc65f4297913a2b545538ab7040f105409980ce80ab2a3455c84eb09d20a2c3038129211614f429b82bf06ee0a5c066832f213236b402a81f304d6189c30c8fab1bb63df469c80ef040e07f433dc23b1b49015602a8a91145a36921bbca8d057e14dc29e908b02522ae4303804d06ee218c4df89ad039a2b021bbcc35186e13a42d685b1038e29f455288a9153e2b9c55980bb026605442f685ef0c76173433d919b02d205b413682af15e21494108809507b20cf41ee8376954b071c2dc910315763ba444a8aa50ee210a418e8de294fb13ac2748a7d15122b062dc8abb8266151c9204ab985162b3a555c3f71ef12a365468928949b16f45264a8d951a2b423d1c5bd02261e8a554c1c101d92a466ce81f51b492a365668e4523a12a263c487871f9d2a1e90690a8950b07040754a8394fa2bc45258f7894fb1eb43d7845494f704cc2a3912094e349cc54a4a6f87e24972536c5b914d92996137868d0d1218fc322828d04760a62145c28b14ca0a4c4944a658c0e2992536c1cb14c129ae0b58f9c949b073c08c83eb21690a2e303828b088613d445ac44909e521f6089879784de0544846919a8d7b073c09985bf0d790a2e568828b0f2e0af415988b50b7e14dc55181330a8e154c35b863b233609bc55a47978b7e2a8c09989b1038e1af608985859ca2054227bc4f514a10a2e303804d0b5a13843cb828b057a0acc29d82750d7a2a7457a8ab115fa2b042e181cf02661584137907123ae2bac34486c7232a2bbc1f0858509ee431235ec2b3057a181c27085bf10fa16fc15982bd0b5a29340e78427206a1a3455986bd0d7614b48ca91731551293618f8ac48d7b2acc5508aab0a5a18de2b083e120e50a2e3cb84f50c0e013435e8a9d15ea26f455882c5081e073c099811314d60ad4560816b04de29b45268527050e18dc31881b90c7608f41454a6d82d60f741fb917715de17dc322907694d726f40898af50b862bf43d1c3ef14c51af63cb86070d7a2a644dc8aad038e04cc3d182b5157a05ac137919b0c8243b456b47a38f2e1af44dc8113155a151c09981c70b7e3c3c920479f8086049235eca6b0f3e1e8c15a81cf0b7e16b40898a6d0a4e440c537816b0d7a2a8a537c5bf0226298c1f183dd15422aec55c86bd069205a41eb4a6d8b7e044c53183dd09ea013452646bd8b7e39743788d1d00ca1af23cfca6b0b7e1e7c55986f1063e2b6a535c9ad206a0c7c4d9479f839e16fc53047978c0e01342708797057a0acc29c82750f3e2bd45728afd158214cc2b090648f3f16fc3cf887d95322af45568af71e1e0b1413785610266151c6338fe88f3f073c3cf8ae714da2aca3cfc40f0a5a4914553879f156d1e5e3cb8af515ca26f42e1887c8f2f16fc026853f211629bc0e78a6b0f2e26d453689ac8f2f16fc2d68a6310fa0f743cc8797231a1662537cae11372223c5564a6d8266151c3ba4a6b94d62b9c43e89be94d7073c9228a61136929a6255915894cb28cc12c8a94949b29348bd4a63838e3f0c346868b0be23e0c8e7815094c30fbc2968a5da4523f0a52dd0c9038929561f8906294a311dc2464a4d8942136243ec1cf022615541f68f1f035e3f523d1c6071e121e8c27a8e8510fa0a4c8fd8ecb064a40d23d1c5bf149a181c27a887d052647ec1d587a2949b181c52684f510fa0a4c8fd8f090b7e3b2c09985470eee07343ba4a4f85260eea526ca9704b62272522c1cd1acd290e2dc852b0aa52906008801f016928fe1a7919294630eac56448b5875616fc56484db1589223e0998547038e1dd2430c13723c5136e26d8d128f471e8c44d889f112a344c8b28cca8f47041c03481cd02aa3d542f98de115511dde2a38775023214bc0e3855310c61ae41598633050e225a3bac1190a5e4902378c133039e479a343c043024d197e29385248c73077c16a852308a9181e27684f1009a12322e8c2730a49167638b871908a915963d487ab08a9158e3d087a308a915663cb879908a90ba62a481370b5a16c433f863f05d115560e781151fd63c7a26dc5450cfa449a22bc52f04e10e661a583ba85d30e64834833d04da1492138c5590b3a1552120c3d302fe0c1a0f4c5950a79057e37886ef08a904e69298e36809b49840f484ed087610e414984db02be133c15a820f04ea04e4026926102be07a427684db048209440f08b0104e2115c142c26f0a8e0a141748631035e220222bc4ed099e149c2978b230b8e2c7a174c2850c6218cc32286b9053a166c2a84271856a2c4a120c43b056a09d421c820f099e0a4c2e882410cbe297a120c29314a50136930843b02be0ad413a81e909da10e410784cf09b60a4c0268139a36e293452d865f14d1013626d863904a21704930843b02be0ad413a81e909da10e410782bd099e0a4c0a3845709c2013432f8a6124c2)))) (q (q (ReplayFast.packedGroup 6 0x170452e487387ba0f844ef8181069e0f5a284c5c1039e103c02a8253009a16b427088730a1221ec388871311ba233c22a8547026632bc3ba88fd0eee23d2284c5c1039e103c12982c50a1214b44598a5d0b82073c20783dd07c2231c2a3865f0d32158446986f70df222d446a48c78de61bd446188c7116b28fc22a48b390d2219c2b08547147521ce2e081cf081e094c16284e105661b9c43d86e910da115428480bf10de219c2a381330cbe1a3434c85eb1f86157c0b483dd1ef221ca3e0c5c1081e015416284e10f8222cc1598bd309c22d6c2e081cf081e151c32f86990ac22e12459c5c1039e103c1628a290a5a278c90e85470266197c55d83170aa624c430e868d0d321adc0328fc30aff15fc31d80ef2162353404b823b04f608b23e0c05504a60b142708877120a0acc46c8561207246d446547b989ee01342aa87b9030a0afc2e081cf0b5a044c5308a6307ba0f8c3e088b31f9e2edc45a8bc8916707740ef8e0b10611f0616a90cd10651ee62e081cf14c22f4a31bc8b304ba291a120c607164618dc15e8607138a181c27b804d164a15542e085ad0226298c1ee83e3163e09043dc87c0946f28dc6c647b985aa0b4c1e987b8848313a42d68b211ef20d3c1204a37843a366a3e0c7b11f9d18de303863716451efe18c90348c6f181c27b87bf164a01341dd8b29039e13ac27485ad0a5a271415987b30f6211543bb8b130c6e2c823dfc4f70c0e28f40c28607009a0afc59181c70b82155451b8a6d0f821efc7e7811314c60f741f188b5167528f659e87a31689036e0998547039e14b481a80db126128ee32f869894730fbc6e09074946f2ccc2e08a608aab17042aa4a35a2062c1a516c60700aa14f42968b1f145a0acc5178e910432393a517c4ab041d28b609481191bd926fe2a281352202155a143c52f023a0a1c910923e89ef013427b49bb82d60a0e13781130266071c0a88d1d0bde0894319828291ef05cc4dd89bf039a236448288f70ac216e483849bf82a22aec2f785b90c660a1c5ce49bb91962df45b681cd0b72440a4dbc04d14a126d603480991a0926ae2dc89aa9367089c1128d36935f105406749ad9b3a089c6f6434b82820d2c2e849ab838e04542958aba933738e41128d78916b0d3c86648818266220445a886910de466c29781190c7a18cc14348b5910209bc4344881838e04cc2a381130eea054446985ed04de2202454c0b11a75227e1a786d30a490e661cc83a8913714d41dd48939efa0f6a378c5c30de11bb611382191b5515562aa81af0dd91dde1fc8a3e8ddb04547ec465f8266151c90d46358dda09843c14509839e16f41f58fc30d161ad43468635023214cc2848227051117ee8c486390751115e66d81fb1bed0a2e18c82e70516109a02ac05508ad0a2e83c902a813b0c9c9384055813a01541d88055052617ec1458af30b82181c1458a9b00aa0a4c51c8aaf03ce02741d68ae9218218c67a48cca813b027422bc0550516115c57c45599b2a0f0c29bc2f71a15027602a809d08af13ac026842f8526124a04ec09d05162b8c303828b153601541498a39155e079c912845685230d44292428d83a20c84213409d8c6213ac02a8607052607b404e8af515b22a7451d8ab103ce2b9414689bd057a2bf429e85331bfa07ec670428d95ca072c08e828d056a0c648e2428d95ca2bf429e85330cbd027602a809d057a14dc15986310ab213841468ad7155a2bdc55e84150a8e16e4904428d80aa181c27482b3057a14f429b829309d607b40b384e10b822a4c88e8291147a2acc561854703ce46b414642918b82103c1f58a2f24ee0c5c0778ceb034607e4738409d80aa18c42ac82930c0e13ac0f6809d137226ac4cd89ad0b82079c2a3852f0aa61adc31d828d052226bc0d482b5085e26fa04ec52f023a027415a8777153228dc5568abd03ce0a1c660828c8eef14bc2e08f1f23ea1a340b586bb23be2a8204ec11d0a5e14f404e8a370cbf0594548409d8b823c7c1f6809c8ab30a4c30384e115c22a5c51a8aa7081e170416281e70a8e156415e82b315ce2adc2b0920a8ab3181c54b8aa7052628d40f38ad5017e013427584e90ab226d40e58aa70a8e181c54b82c50b82103c2d684e10b62298457382b5156e05ac657826f051a29948268adf0c763f0c56e86b707ba0d442a986d30cbd18c602a828b0c0e2a6c57c8af315c617041498a39155e079c2a3852f0aa61afc35b86910c763c7c14691d880ab0154494437782660a1c13791d70c6101565688a8d00aa0ddc1d583ff08560c5c14584e1057a0acc3bb90cf11262b6c4548a4515d9224e2708607116a224c44d889f1ad2225245ad1f924011dde5748afb157e180620985450b72171e2968a8686ef2a3402a8ab909d601341bb90cf065e068c077820109250dde02a82bd15a6015415e85370b722b1c1bb81a9039a1ddc44a4377958e16e455181191575057e22188b480ab2a34145804d00aa0ddc1fe82b508560eac7bd84e909d6433c28085c70a6a057c0838a890c0209bc8cd88638c8217cc82746018f161e347e7437780aa2a3414583770c0226cc4df85b90a5a0eac4db90a922ca344a300ca8d0bf626ec4318113038e13ac2748607009a18042dc910315763b924ddd0cf065e0f741d58107040203bc04b91c690c7044c27584e90c0e01342968601838e) (q (ReplayFast.packedGroup 6 0x13a4303804d2132142410080ed05120ee2284c04d09d20154867853707ba137469d80971402044c80e813502662dba1ffc12f00aa061c128850907fe29da284c50903190ffe1dd818d0252433c1db804d09d213ac2d881e904020ffa29bc32f057e0a2410080ec851313a427585ad0b6206f40e080c30bf60aba097c289057a04ba284c32f077513de005821085370ea416a829a825f13ac0268493031a04bc8678289045a01341978595025213a427585b104020edc1ffc0ed0382030c8c483a90c72156214dc5b50b623f3c0a1814114b50a2e1c4837923210a26145828909d206343038055009a04bc86784dd07ba0ffc7d0924f14050a2e14484e900aa0634303804d025e0cbc867909923da3e8414c828b19fa286214cd0cf0346137469d428ba19e3e841ee84e900aa013429684dd24a10a26274818d0c0e0154026818505360cbc867909907ba0a241f983890756137469d809705162fac09a91c6851713a492780548507044c14b418789ee181c5928187050508f62de8a62830f0634274860700aa04bc19790cf21323e840c382bd045a04a411e8cfd139108f658f8d7700a9061e0c6812f219e181c274832f09d6015402685ad030e08f41ff89c4847b137484c8d3b034608f20c3c18d025e0cbc02690cf07ba181c27581c70512124c1f9820101de025c089818702664072144c185031a04bc19784e9009a433c303909909d601542d6823d8812137415f8a4b055e34ec31c8892845b0ff4867418d831a0154116825310a108b6303893b031b06341168055047a063411682838c0e2c9a11ec25311d50636303818d00aa23ac1298b26831b063402a8253057a0ad443582531182071c0898253026605442f6863b233609bc468418d845a0af40978607056a28bc02a84f7031a02cc141823d115d0a0e02a83fd0856140469d423d857a48d415a8129160204cc11e89c7063a48da11ec113180e033c589418d9fea071c08990390c8218f42ff8647031a094c46c88cb040a05ac1378298831b2c5c45c816b01320632116c055045a094c162812f009a138411e828911e21c4438988cf017e3f3c145828310f50a2e099854711e210542d685b1038e044c0a885ed0c7619f42e68d4d10c205b413688fb11fa0eac1a8904a85130154116825309c2490c141c2b31ab108f602a822d04a613dc30389051196151c12091db1fea1adc159863b207108b602a8607025e08b4159823d07560a0c2a3828923b622f45978a45166d0a2635f86b70be618ec91c8d4d04de22b2141c8ab16062914583423d80aa181c09784f7164a013411682b309d21374594823d0a8e14f43038a2f00aa13842dc852d145a154c10e86b718b2434c589423d8c0e2c02116c22d13a621944e089c70b7207342a381330eea27241d58a45139508b611e822d0483044c0e385b90a5a2aea116c8bd045a2cba033c31d00cd08f64558b03045b0c744da418796220a5c584412f830e0a6c15a812f057a090402a804d0b5a16c411689e10ec21d9450589ed0a8e09bc7e78d4d0c8218f4340864710c241dc50d8a210282226c1a885d0845b044c116816b05062d62116c1c7058a2d443f787f1171604cc7e78415017e05442f685cd02d205b45ca8aab0775061e2e081cf05360ad409782bd048201540268187045a0a2408c828b047a0d2e13786311a990a2e509831914090a2611685c1039e0eec11e81330f2d08f62d684e10b621d143a389d91f9e0a2c29a834b13b908b64ea87bf13d5061e2e085ad030e044c53183dd07c60eec11e822d05aa0b4c1e987d0847b16b42d88535113e2d5a116c7c71f9d04be14d82bd00aa090427b82b5025e28945cc820502d62dd41378d4d21720a62097c5c1039e103c15a82bd09c214245ad85470cbe19243468fc307ba061c4f7820504de32bc6a68299144619040b48681025e0cf41a490bb1439061e0e785c10cbe1a347e183dd0c3a04cc2a3840f058a044c14481510a4e17b48bd863b096a42c46a6823b047a09f42f58187045914262e081cf0a12151c0998775142a26ec5c7450993c615545b4429b8a6e181c1208509009a1ae415980550b5a1ee45f08b791736151c099820504de3534320863d0d02191c689829b20ee0a645f6859b17e2069c8ca877517c91ee629685b916b2151c2a986b70c7635341378b828d7313a416285ad057e1ae4513883d107e2f845bc81c702263f3c20a80bf026605442f6863b0cfa17346a68d1302d205b41368bed17e20abc1a8905707b51ae616285b909c214b431989e10ec21d9450585471f9e10542a986bf0d6e1a0431d86971a2635342af8a1b04da28841a890cd1f424642319c5b9022614b40e38abb16b10a5e2af83e902da0a5a144c113038e154c92086bf0d7206bc2ff8633031a089414445378a1213dc5e545098f72090427b86070f82142415f853724d6499a2bfc6dd084d14de3038a2f09d613a42e081cf00aa01342d6852d11660f741f083bb10e615fc00b81df08a2462429d87c70a8e04cc81a8abb1262043429b487385aa008c227919304f214ec3e892170fd915fe22a877717461efc5ab45098c0e13dc3e084e909d6142402a804d0b5a13841598a03248a17040e7840f058a14b445988730a8e04cc81a865f1576154c49883170c3a1a6435b80650afd21ce3a2874713b621cc22a48b38a5a) (ReplayFast.packedGroup 6 0x226c82780bb20b9053e09782b90b8e27944a98b7f16ca2ddc0e48069063a053a2e3c5c7064e0c745ef45c7a0da04bc15c80970562227c0e680692065161e2de9196848b04bc15c8503012e161c21582b105763e842e38245075609b413886bf0d6e17fc2f986450cf621343bb88668cf719ec423884f0676217a33dc8810eee16e443d4555a2321f4413982ef0ab109b6296852f11e90916097858705760ac411784e90a0610ac7be82b91fca13d410b826b0c4e186427f8477012e0edc175838707e621841228555002209b22e3c8ab10b9161e09782b9012e161c2e38867119229b415d88ce8b8f0ae48c282bb10b240d4445458790ba45fc43c88ff212e22ac43f82b5120d0c960e883248aaf1a4414643258b820c9c88342878b82161a0b9c12f057211dc246843b0c6e07fc1008097048e04bc2708325050e0a4c15d822f056209d42ab85c702e6246c4a8899712c218062a391db02d6158413786c30d6d05ce42b8173075604a408b90ab0cf636b20b9c17313de28a43008a1c82e705cc0898d1511ee05ac2968b9c90af273c58682411689171e12d85bf0b8e0eac09483c300d222c22e3c8710392215c49e89450b8e24e2438c9c11386274c90389ca90af044c42b852d048228d242bcb111ada2c6a2abc8870106096c4e88b0f1ada2c62143c293012e091c09784e105760ac4457855707561f2c42d8847109a213c42a85bf050d1f2e3e585bf1102219c46188cf117e071c1f8922b14d5155e457855710b6215c42f884f0b7e171a2abc7cb0b7e155c35f85ff0be61ddc43d887110d2171e20985c68eef071c08991dc867709bc863432588ee123421d8637012e091c097832505260aec19d887310ee1ddc12d889b939a2c2c1208b4090e71bc4193889a86770cec59f825b17e50cee123832722320cec3cf82771b291bc62e08069064e40dc0da8e8a864b091c09782930de20aec192885992022164464824110e90c96378832510e6226a192c1cf0b821f2c19291070a8e22d64338a6d119d1bc6443890310f223fc46683250de122c612d893a86ef14b41bb48af910e22ae46688791ada236a44fc91d1322258c4cc909720fd226e2e0888b03a2109c34686bb1996224e4a8825b126d222e2e088471cd62132443c9951286096c42e45578aae332c2a288c490ef24fc4c7825b10b121ce192832710b5091688c87d1015e05141224861801e007405747d1801243aa3e5c90310ee241412088ca8f8f23fc48383ef10f11f0640383190ffd1efe2d685b124c90a0e4f08b7905062dca1bbc1130ac20dda3dcc56123ae1ada3cbc5b50202337a3bbca2517ea09045ba4283838e0a0a2e3c5450b8d1b4e0488638848f080412344f3888e113427946b9a1062f52123c247025e08d407785010c0d19f67138d9a85d30ba450b465f8186018a31cc4ab042918de2338a508c0b11fc17545cf857604ba123c2470c0d14361ca83b687332554137896485d335f408e8982851714bc2968984848f04bc31884e91efa029405480ab012e13ac14981f305760ac4117850301da2aa47f8848b03fe06f41ff8399219e3e847f2824703be1562123c12f042e033427a826b15520e648678fe50c4e18642708247076e0fcc2aa826d0e4e203428685cf0fc609bc3e5426d876e0f7427484eb025e085c2708455051609b417485cf140218148e38d1d026a2dba2e7c50d16ce16e42e784130a8a155c35b863b21a635345a545cf96c20904503450d8c6e0b9c28682f90b9d18de5dc8b5524b627e2174c957128e25b44b58f7705d219222aac26b0c52183478e8ca11c5a0a040f18dc9005e32da1ccc5b1077615541cc46318a0603ba30ec1dd046d181e2d685b5233a294421c84f28c0b05b40b58b968bf712a4183429b85ce0c5433386630cfe1a2465691e2848f16c414d42458b6a02260448087038903c62da8245048e03c229bc63704a62222284c5b5145e49b47b144f991160c6444343ff80b60bba1cdc54505ce13e41cd429999d23342144c4ab042108b60fc8dfb043a37ba097c12f136d07a60b283c2825f013409784eb0925063604881c4825f0a4c0974187863222c2097c055025e181c0c3893b04aa25c20c3c0550c0e04bc92581e9031a061c15a804d025e25bc27087250e4e48ec7e783f7069e14d4369919083d30eec0c6c607031a061c15a8a2f057a013409780550b620cbc867822d03d2165c8f683b71a76290439282011f9e03b40a080c304e646242ac4187825e25cc026812f0b5a13840c3828905320acc1ff89810e721cec4c9895512ca10547e785c10a8e1ddc657898c87ff25bc92c924c85330a24097897512de4964852927685130134303818d09d204bc02a90cf07ba3e8426e924f12e9061e1dd804d0c0e06342748055065e42641db82990a6d04be0268a5100aa061c128812f14ee0a2415e805505120acc3038a2f009a0634274829907fe140c274804d09ba181c517818d00aa34ec100819f01da07040619189073316c41dc8509073217ae13a85588aab18141dc43ff809a01540c684e90512181c1598a2f05320eea144c12f00aa061c1288a770a060ffc2aa82888ba303fc09245558c0e06342749099009a08b402a85b10772155469d820101da070406180c1231202d41cc91a28aab16b42da85b11eb1142685983b88513140c0c682bf025e))) (q (q (ReplayFast.packedGroup 6 0x10aa2bfc22b201915566a082f51a8513a622d8f8c89530bd475443999d4a3ab417a8cf886ef25fc1138d7f044a25fa1a8ce170456357a1a6cd3b00a90d2673a82211c210c5670982211ced0c4e1f18bae85d3003c00e80b4853b37941b48dcc851f072c918428d8daa36d2145c5c31fe50a0e10f85d8848f0eec1a683b8847b0b9c5df41ef869e102a0b8c5470b8205c20d7c5450afd053e2e08fc922e50536254830281b70ec409640678526019a050d19b035e0a72041c3f70b31019e09782b90b9e020c27f80db01060284033812f0562091c0a7848b03de02ec162827309d613a4270861d047a0a2c2dc828d062e0a0c4898715121a243c20a852d08aa151c2b0814d195e16a448a89170cd20d44189428d825e053c30e824701060ac413985b508563e7c11b86d30c72023c009801b003e07148c883a102890a0e16280bb051608f42708317051a0a3c394872305061c7a147c4eb09d2138422a83ab025214f48c8835108121dc44bb894b12b60a0e20a8282851b14b42dc82c5051a10540a6895d05062532146c94912b225e42098282851708f448f895512ca07241cc816b209a26241d581290a7a2614145921e847b24744a9896303920ba4137816b075641344c341ef8c02250a0a6c2e7047a42a206dc067048e04bc27088471096217442f8853058a105442682b10506213a033c12f0562036c0a681ef051a13844eb85b90586151c31e81330a8e0b0c3a4874d00ce27aa146c1ef029a04bc15880db13e6279c2a3813304de218c14741ef829a036c09782b113a228ac4f289f1026609bc2b091d70bda413c4f2414d810604bc05080db029e053410381130a5a0a3428081ee851b10ac7f28f9f214d07be041812f056209042dc8113039a14b48818297048e09cc0a7861d09160a342e385ed0c8a07bc81f428d89d613a43e28b4f169a11541d583510a7a4642103c2b1040d09ce139801b0aa9081e5af842d1711053609782b101b6081c089814d082a0a340998b5c851b033c5c3414d839a2cb45b28b8d00d204cc2b0826f029a475c2f6420782262f8c5bf8207173d036e09782b1048e138406d887910ca21ec436886710d20b1483740db825e0ac412380db09c2356206dc1c71176241c47788cd11b60b1405f8415026605ac13781b90c9a431a050c12f0142036c4c8897d127e105416282b113262464270895f129e0a0e2b085b90a8e09bc34e8647218d08f6908902a81b702844fe812f047a036c0508bcd048e0ac45c0842d16b108f605080db047a2f3414189cd058a2784505875f0ec6138473342838142036c11e8859179a16e40e6828d022614b4881824105062dac18a83130cce19942f88f830eee034c0a9431586920eea146c24116c508f60978a2717c210540898b790266033c1588b9a81b70284097824711fe232415883768143036c11e80a1062a29b448985bd051a1a3435d91db0a8e243218ac3270bf1028611e8999130225542e080a1051908f6123885081b7073c11e86490b8219ec06d832114c227d206dca6d01b6276405e81cf24621a2433185c10d1a1aec29690a913ba22cc92283e113b60c544ef467b847a1a6433d92688d330c845d5467b8c9217047eb823c8c9308f45ea83272112280218ac349062508f6123823d11da29b4435423d848e21e448387c7022608f2189c4e1062a0c4c17282fb0f7d18fe36e828c810704bc15c80828b8f01a40a945a7826a336485441b787e24012041c247025e138415882bb0cf6020c2d388930586151c2e3891b12c2265c13785610b7206da2e3c25b0c01169e2d38b5b039a16fc12d89c115fe2c44089816b0a5a440c5838a6d16160eac58283f124563e722d3c4e10586151c2d385c7145227bc2dc863d84de15846a6863d0c7e191c34c81b30539171e0e68113085a2e742dc89ab01b614b45c78b9922060eac5c8442d822604cc21645a78266151c0e684e10b7e096c2d389d30eea036c43889c9075627322d3c25b048204cc58d8113085b09bc0b580cf1a9a1694216863c8107221c04185c716f5020e2d3825b0105169e0998b1913a22d1c1378113218e033c32485a7249119ee27088730cf6216c4268847109e217c2df82c30a8e09bc2b081b7a18e1924323863f0d3a06dc8cd467b89c221cc3dc88cb10ce233c2df81c70cf6044c29688c9220623141d587ca8f7313843dc43779202235c43a8377116d1ee609988730a8e21dc432887b10d2476c13787b890ef09040e3813310fa2372439c8871206233443c88db120e071c089826f0ac216ec8318a5520e21f1c47983ab11f1155613980150aa9216605e80bb1655215e034842919751b4625a86d08c03242c4a289390c0224da3cbc6b723b51bc60e390868d87151c8ed467b839e170453086bd119d17e609782b9123a16f42fc82b112c517962f284248b8f096c587455581961e5a23bd1190f3d0c962968270848b3bd478582f51a3d05ce01e8074829f091c09781f3040207fc0b9848b0a060a4c15c8245029e10ac7f28fa10562140c23b855485d30ba448e89831332258c0e4826f14a9053e09782b9012e0aec0a783250b8e27844a78b79022601a48e645c78de224345368954864b04bc2a382b9064a171c18e8a0b12fa09045f045c78a8e0ae404b84e10b8e264c4be85b923b6105435b90d30562257a2e3c1cd00d2) (ReplayFast.packedGroup 6 0x1bc11c84f504060acc15880b30c52099c0ab887390e621ee2968a0090e721cc04c886482af02cc0ab48658a5a23aa133c0b310ca23b4133809910e7351c6b082271b09219643d8a1f14562844522891e8c531834313cbd5178223b45d58a4512e918362968a0107d22f1a133caed15b624d45228afc84070c5c10982b90cca03441338d0b1e82080a133c2e71755055e0ab8f4104cd055e7c68ea31c62055c68442679a16219413386270c52185430684971a9e37e43a48e6e90cb386c365c2811b6d0346209852d170e280447589730226034409a80ce8ccb0c5c332896b177e2d5412089f88ccb26245f78a1f16e22e4c47d842d01a1146e28f851b0b6d0d0e2a585b70a3e0ea20f5c4170ba610ac28284ed10ea219c7a680c70bae06f47a288ab219e226c037823910ca16dc8ce83d9092607cc2a683ab073e0b6c0f5866506863a947518ea10b020d945db434386860bd4755434386de18b20f5c4f510e61b2c0cf862d03d60d0c71883651c5d0d0e1b783691c8d07ae2308c9f03d60d0c113807b13360bd46b9487389ea18b43348fbd005a0d0c113887306de0dd46f448739b9e3bf41b38ef890cb105c2e9842b0a0a13b443a88671e9a031c2eb81bd219e226c03790d1047213d415484af042615ec10b822f20d6115424482950762059416d802b0c5a1b4c1a188651b220dcc718486586de0dd46cc434388c20d0c0ab81f5194a3352316cbb70a5a2ed22ebc2b505763f1c2b582128ba713b420b886d08ce21ca134c235238508f6063824c83d708941a1410f9af6361c6ba8fcd1b050426063821280df04240f584ed082e13d44348f6d065e22ac789806f1c9e043c44d8d26821f13b411c84f508c6055c10b82251b12466405980b10566067c006872d227e37b2037c2c904723c048718ff108d208f46c4887505be012c01480d31e8a37b478c8e4f0102074c0fd822504ce189c31685c50ba6043c037410983d608e427a84b51eda0cbc08482690bae117411388648baf12d471a90e31fe208f4796888a84d304240f584ed047213d410b887d1e7e38d443a90e31fe20b7c7a2823d1a9600ac71f80d3227a09a431485d690fb085c08484b51eda0cbc0f5823909ea1174432c157113608f666b8d0d1fe20b6c79c8ca700820dec6914157805a221a084c4b51eda22ac19781eb09da08e427a845b10fe055c15d82b10572219444d887d021238ec68b803b110d042622d88810076221c692810912ce24444ba82e707e225ac1d589688213349416b823d021a0dc41e1811302120e544fb423d997e054c36585f307561afc138823d1751220617a8cd290fb116c1d883af02ca2204017888710f9220668b8d25197e0dc45d082e71759055e27a823903d612d47b6832f09da21fc20b8881112622ac562889f1a2e0b9c564842907560ebc6928ad1158e24a4138837102ad22ae7dc847b07fe01847a6489f896a3db4197889b82ce462a449c45b005e221c445d1f71a95221e0fd8342910312d47b684ed233202cc05891a70566067c004800d1f72220439683c305ea3baa440c87d19a521fe10b8229044e352c8cc80b1234e00246698fb910fb0bd471d4877838e072442848758496093402c81ff0a1d21c62dc8561207e3cc42c14865896a21920f5c86910e2119c23484371eda0cbc2768ea710fa21dc1d7918b03d633ec7dc887490ef3a9c1db82eb02ce21da43ec3b10756462c0f582ed10ef33ec43ac2f51d5d21c6276841710e221b4439c53b0a7e162c2db919d07561532438c86909da08e4764887103e6080414981ff0912387c67d81eb1cae0bbc22e802d1d5e125c30a860b03c63cac7f8885890e321a47b6832f10e2404c67d487190d23db44388ea71fe20b7c6b28dbb1c3e10a4763886703163d3472b81bd03ee06944d1487185ea3e44757486d8a2a144c2db486989da1194282842b10ce4534125486783fe3f42432c4291ed9048e0e480990321047e08f81231b45218e2e181d10656109a42dce231c01120e24185b690a74674246455d8aba214a42cc2f51d4d214e5408533151d13f62df84fc8d57138c2df84fd0d561ac433f866b0735212e28b83568f973a7c75c83711b651b4e3698ea31d8e0dd46db47c786e23a823dfcea31d7e0dac6db42dd808e0b723dcc5ad0a0d108e1ee84228eef32f4823866b0c491dc6244848b1f011d8e0ff84948ebf07ec3a4474d84aa3f7234ccd3b0d3113a625a84e88283152c0a0474988ba444a2e4c4150b910bfe23282fe8bd30ca42f446999e5e19ec73e821f1ac5120634c84811afe087c72146dd8dba3c9418c8ba68dbb3c945e546d588da4352333c47f21790db61b68d6e8c9319243338d9c8c930da41ba8d96851b19241468fc48da71b4c6dd836f1b611b4e1b983711d4d120634c8e8e83db12040f6469d866203ba34cc6990442406a34ccd450446381a33dcf2f044239f2042c36f05b1013e04290f2800f013c00346698cd232cc65c8369197d19a6334837506d6348a334cd0d06da341a333c36b1c91199667b8ced19e23f3467a46499f8a0db41ba8ea08c7b003489546399c5e36441b68e348c03330c1108ce2895312a474f860119d912a6254860105e633ba254c4a919e5180617b82f91d3517e675d82211cf117660e590308b9f0ffc07641d9809207622e3c3bb076604fc1d445a987fa)) (q (ReplayFast.packedGroup 6 0x389246eca951466096456748d587de072c80b44c7895e0aa410a42038406131a250c4a1094616da463d0ab023a246a2fdc5fb118d233e21c90fc919b090c2db48c79e8a092a462c21b006a231245cc4a71171231606b90fa917f08c484d48bb89da019a45cc383041e023c12748b1818a093a212c1cb07c61092457c47d00b9227e74c827b1b75131e2638e34912709bc83b90b920d1222e221843b0919221e0f88fb700b20932440c3bd1f1521fe8978f390012002c87882ee90fb11a47d7487b815a120243ac23b21392196232850509a9216e20d90489047110c21d84928e4b0e7c2a646838852069233cc36308c6467a2fac2c3026617d21e3c4250d060f1a339c2530176037a332c3212081138613f8e1e850b09bc7398e81044e216c142423f89c204bc11f418d841a023c0c643cb839240b21abc3cb06ad197610082948c5b219431646458e4e1c940124309894a0c222eec44d087e13722d2c447087e12322cfc1dd0d321e3a24fc49f0c39131e1018ecd04f63742247c447087e123a24fc44d087e1352248c44b087a13521c9c44108721232181c45d1ed21d22164d1bb0c21079e00d800b0249075e2738d68835317040f38ccb220e1adc0d4922e83a71274263416193ee2edc1f78bb0808f011c625407f83ae01fc2e2400783aa001a025c41b10d1011e0258c6d1fe2011a025c04b10462ffa025c047082e442c3394047982e011c5ff830318da012c01985a503a607cc1c980cd093e0b24248846508ce324c64b8fad0cba0a0413e85dd18623194000803f02c203f40c2812485930b240e9449f819a305c0e184f5093e324c28280ea893f3eb424f865d18fa17747cb90fb18a90e4e8b1867318d90c0e02390e317fd0b2623e8c5f03ea314a0e9c04717fe074c8718c6c83a7011c5ff8c170066169423181e30c22196c8cf804b882e16cc1b0804b192e19e402b85c680970dd41b490af1861011e0238c7d0cca1064181830508723d72023c047192e118460b804b03f6317a025c0810596012c01985a503a6078c411860b18da17142cf8f411861011e60b80330b4a074c62f81fb01a6191463982c908ce21d463e8081104631b404d804b0baa17142cf8c31008e0e4a43ac4191f2e3154141845d0c36324a322c6450ccb208c636464588de3092025c41b0092012c8a845a58b4a199488b86449047106c17a886918e519ce64282f305f231cc02b8bfe8c8b1914332cc550432317a322cc970502085c6188c5f044a305c045804322191696649822718bd167e07a80f318ca262c64544f18a160d121e2c3c51b8e0da46e143c586ea0dac76e42dd866601bc19a41b79db2078a050c26f0a8e15843cb863b0c8a02820d9c3e7078906b627885b682ff0c5c209859f035a06cc20884150b4a0b74293867302fe2f6433283af12f6208c504842b036e16545ee4823882a05fc208867308262f641d582dd062e208a434c47b05d5208e808853c82ff05fc18b882282ff19cc1fa83f310d105ee0bf817a90e7119c24643f188f6439a0dbc3f120b606da434c53d05b9209623385388cdf0664093417b82f60092266c18120510b7620a840f174a133416e84130cde20941fa83f3177e2f042958bac904b10442098bb8899b0c5c41284cd082a10445d14825904a0b74432c52f0a662f52412c66f07560b742088baf07ea18b22b8c5710aea1152411c42b0ce710542078ba48cdf0c5c2154665882a10442078bdb07562f5a32cc4790a961152314c4a3094a0f4a313c44109b10d0600a8126825703f4095432d842e02ca16ec2dd186e0cb4637803905f20bcc6018c7508f6439c1ce8c8f06d60d042e5865905b2118c627432d85ba30dc8718c0305ee31d4234847b1e72002402282f118360e7406a8c8f065a0d041b08f72865b11a420a840f0ce619bc19684f509190d06208841301ea0d0216ec62718de0b74313838f18dd189e3148627180518a61798c7504023eea313c2f91e8231ba180c49b060113462319128899b0fd42154487899a1342030c061090d01360268f348c1b003489245d7801e007405845d3889610f426e420384060a0413e8dbc890f121c177434380da01ac42842438552423a101cd9104fe3882084c4ed1e9a042412541bd888210e424941758a3a09d208fc11f104a14bc422411f8a6614b4411406f80de13b421488690a0d01be2768417023e10e4245806f057a0ae415981bd0426031c0ba81eba3663d320dec4370406092a068c013018e07c47a6406f89da047c245806f052a10ec21b8417075e09d42a682a50b6d01be215811f0916433c18b85d300de06f42be80d1076214cc31640d190f621942be85330a5a18b453b8ba912e60eac03580bd20be2efc56882b101a106f608f848b086e10ac867889b0a0a13b40f584c9037a080e12680c903e106f60f590cf0ba601bc20b8243038a02440de41eba19e174c03784ed082e3d3412580c7037b175c53c8bd511da01ac29783c30c5a05941d5862682af08bc059411f885622ac867889b0a0a174c03784ed21a2105c43388751e9a02e40de81c1018e175c0f584430892113c28e849303e60a4c1a183b71ef2146c0ab82d7072a047c313842b0c5218341014629862e18a415880d10cc918a6551892915a2099e12089b08407085c059887282af10ac20b85d31e9a031c2eb80b9219e) (ReplayFast.packedGroup 6 0x1a641a6828d0f31063e15a801f08960aec10990030b6a03142778023088a060c0e2805d03fa29047b74155856a007c22582bb0426400421e84d8826f0fd436c410f81ba113c21e801f08960b3c16a82bd021e240c15c82b3042614ec8009003127204bc1ca811f1041043e062801f088a0ae485f915f03463dba06ec10f01ba04dc0c787530572055415e87af0f560284159878c82ab10f40088191003e112c0dc82b704260cdc26c80b102a906e60c886fd07ba202c40385a31021064637e840105721e44248880b0322250c408419184c210a43ff83231d75063e37e806f031e06443ab87650e7a0c841498715206a1daa0c8c44b05720acc084891f08a5063e00c844b088a07cc0f885e900de1bf43ab8765064201bc3b283dd0ed649dc3b782bb0e0104de06e8137021d055624088071f0e202a09bc137057a1d1a09bc1370e8e1e2421e801f0896068c159821309ba1a6209bc2b90e8d037608786fd07ba072419580dd056204dc0aa87db0f8a044c0b58561031e17fc3678fb30fb1055609b80dd05621bf4011844f04f2051c0c28155103e1fec20a891a82ab1f7c0e483dd210d04de06e82b10dfa04dc05e881f0fc61f24050881c826f037437e83dd0f92055415882d305aa04dc0b4816d02d61fb43fd83db0ab61fdc2dc85471f6614b436686bb0aa105562078413082a205c39483af102504de15881c903221a5436085e30372179409b81550b3904de09b80a11076199440e41b98d820b0c0dc86410c9a0cec2f2c7fb0d861fda19dc33b240a21122f1c73b0e46028439b4191856206442cec43d088a124a09bc137075e1fa405088288323193c0aa829306761c8a0aac2930e7503763c88185003e004405686fd032201bc06e815512321e020aac185003e004405683dd02aa24643be415581320724190815504ba41f4408415585a60b543c290410d163e0c7fd91750ef213343bf40dd832201bc37e809903920f7414980dd0b3a207c39485bd064e01a451c81b10bc9037640b87310df202f418e806901ba178c2f881548b3b07242ce80bd052602641ee82d305aa0c842de90410bca1a2c7c18ffb22ea01a42fbc72f099a1c8a2cec06f0fb620fc1908f951089064637e8099030a007c00880ad07ba10f422584d70b3a06441308d63097620420c8c099030a0b4c16a881b0fae064441784cd057d064616180bd082a07240b681910bee173409982930e65167637e8185003e0044056843d0896135c04c859d04c234f46b184bb03c21e122cec9190f050cae08782bb030a007c00880ad06561c0421e801f08960ad410984d90d310cae37e86f50e02113c21e844b088a1e543d3856306460cac14987890aca40d42ce432b8f4e1dcc1318185003e00441ee844b056a165c109870506560cdc43d87908bfb17f48ba47058392113c21e844b088a158c40b87f1106e026405e832302d64062380c44b12620ad446a46f982661f5237ac6fd00de0aec3c8880b01320fd40e483dd04c220143ff816d017a0c8c80c46e98b82107a2f4c2b905660422087c10f0dea17a43878547231e01bc38485c10e021054227802305a20b4c15e86d90dd21c141f191e1056a1be41378caf1d9e0c3c76945e98e261c3c8c7806f0e12113c011843d05a60b542f484cd05661c143ae86e904ee14ec0e5852d052e393413d8ee08bd31bd405086f8821f17a415e810e8ef71dec41d85c310811dee2df85c1106d18d6050871e821f18d408782cf05aa113c21e853b072a1dec49cc43d003e112c15982b9033e084c49c477b88960ae4159891e8c6b006422584450c6a0ae43bd46358572204440589030c6a10f422584d704c624f44a1c4bb0f2124f616982d51d663b047938ec48c6b10f422584d705a60b543c187850efe1dcc31a84bb1d663b041df8ec49273135c34c87908ef70acc3bd410f8572240c15e810e90430b3c16982d50da63ad47638ec3077e2082087c44f087a14e400f844b059e004416982d5016213744008805102220343c883e50a563c8c08782291d8d17a600f8011015e17a249bc7c50e461fdc12087fa86570c84195881a8adf007c22585ad0ade084c126491d8576136246ac019089611143bdc1f102111b6616982d5229517a62f484b5087a112c3ff87530db213742488811056201bc3ef88070ac20c8446a46d98ea61b643bd82bb123917a636c87530ef624743ff86d90ea624dc40584e30ef6098c0e480bd057620442dd85e8926f01bc7b68807062e24dc15887df057641fc40849378ef624763c8891983c2424a36cc6d91232247421e844b09b21374498c2b5123f07fc084491d8db20aec48c8231092207fc364491990160b7627682dd0a0d1b6636c89190576204248dc26f0ede008c008873b024a04cc08980cf1b5d2466227802300221e443a98261013209dc1498d5b1a7a09ec0928d2a8db31b643c887ff0ea6098405e832309c61aca36cc5bb05621f7c3ff87530f920b040b58561082a02f427181c90046006400f80110526191436c880c8ebb1d741f483ef10591d763b283e10eb9245e6c38d2501a63b1a48ac19f0729244e08e853314dd241610288fc920705e483548fda0a6177c65e43cf8b6e0f3c1ae458d8b1a16da1e6c3cd03050d7628d835c91f7141c47cc47b1fb523de0b382948353151c0d448f185620852477c1cb07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4540ad41538ffe054c0bfc0bd047e20020a9c15305ce200a0a9c0dd017a0b4416a84291e1a200416183e707510376408815301ba0f9416141538646113c21e80bd0a7205fc06e880d0a56092416981530ffe09e418785b9082a160c363818f0d2d0b4e64a8429191109e61688f1108523c2a124c0dd101a14ac2dc830d0ffe105403282d305aa1fc4188833b099a20b42af85830d8e092427382788647157c161430d901a05fc06e832307d61ba434586b50d1a1aec18685c10b0616845214323861a03740bf8065101a0b4c16a87fb099a20cc1ef86e90d1a1aec191430d901a0cdc06e42c380ca0b4c16a87df099a201211fc23f1e5105fe05e8801047e0cfc0bf880d102220142dc852b0abe1f243ff82c30a8e0c342a7433f889e10f405e8539101a0b3c169833f066e3bba19fc44f087a02f429c82d3067e0b441798f02867f203419bc52b102108fe03282d305aa13343ef415385a63c542148f16826f47d44064065901a019405087c880cb0194408412d80e2124a032c06505aa0fec3a980650db20f7409b880d01ba201c2e081cb1e3e1a2c7c18a6a81bb02f440040658582203409688050822159c03287ff01ba0ea405e880107ce0b4416a8153075e200c19f82e708523c320a9c6fd100206140118019003e004403a8645024e045442b40dd865e202c2df80dd0f92151c8888cca80cb04b4215880502de159c0a9880b0ffe01943d980bf0576165c3c88205053e192c311823f0a0d06ce1d3854c82a702f4400812d20221d4c0968805101a01942df816f0ace104416080230032007c00880dd0f660cdc32881b302a619143e487ff038e29ea19bc5bf01ba063c34d412d900a201c05e83371002203405e844f004610f4167801105aa0af4202853f025a398a19bc3df1001063e2a387c882b70b4416982d51bae37741858dd2817b203405e83ad066e200a05ec18f017a17043e0815b242a1a3435d8ccb0f9106460e791e4831f0cdc1d58802817b0cdc0c7833b104e0eb43ea8731017a0fcc3bd883703220f6c3b28f53075a1cc40e387d502663d421edc7d507b620b4208831106760adc3f8856704de1a7c3218d4c87e70ff40e383f287fb205c09983db105a104418884010c7642c40f28fe10f7602fc2e6816d02de0ff43b244018bda054408983f3857a1d9205ec3ad0e621f5409983db105a1c240e680bd0bda413a05ec709017a104418885cd07e605bc1fec2b70fe10ea615e8752866f0ea419b43f38eca0c44384816d017a17321edc3f70db10d3603488a4866f056c0c782bd031e0cdc1a681c70ea50d362a281350022008c092834d059e0b540a885f30d7e0f6c1ca852704e10f6e1fe8806869b0b3c16a85c1039e49040a885270be20e543468422866f044c3a9418f831e204214bcd8d1b5209f46d6418f866e0eb40c78297105215243ec4297875a15142a387ce831f0a5c1f98337075a0ec41a6844f087a14ec40691db0d7e1a443e085bd059e0b5420f904107ba0e5409082b1031d0d36162883b104e0cec2dc8413069a09243cb434d89ce205a124c2d305aa1a5c869855f04910cde1f982c5089e10f4225844508021cdc1ed85b923b61adc1a6873107561cac209842f0d2e434c19b434d87b6476c35b85b9058a103c5368715069a1cbc2af8697085f139c394440188021d4c15c82968803113c21e853b0022008c0c28125052e0b3c16a839507ba1e8c08981c7080216e4296824122061f541d587ce88031f6484282b10fed0cde2af833687e70fcc1d4829700ca1c6c29685b908021eec1d587b721521afc3408d130f6910060328a6d05721d0a1f9c0650f790f6e2a3871e852f0ea4227843d0a76008c22582cf088a004416a83db024a0e5420087190aca1d0453681c70226158c14b83f30f3910061ed801f08960194108843d0022137405a869887b710f400f844b00ca0844227853b088a0acc1ed85d30d3215943c680a10f110f6e16782d5034624521d4c43d088a10ba1a6c3f912050cee2a387d4817b02f440b433785a60b542fb432b865e141a191c5c10aa6151c3ed4321a2aa0afa188c2c504f301943dd4249905a13343f841b991e208da0c8c4e3102d056e0118019003e00443224155837e16da0a9c137075e3ca208fc4630c25043e016845d1ed2078a078c46303c5037627187fe80ef12d433d406581ba043c0aa8011004603c4092844f00ee0ac413c843d059e0b4416a853b00ca20743b588450fee1cdc160816b038e044c3ec826f210e04cc6df83dd072a1054227843d0a760b4c08f8ddb06223392032c011004603c40928077056201940c7811f089e10f429d82b1126e113c01182b104f2054c31a873a82a705ac0e381131b8e09bc3e687db0ac216e4489406581e21c9c227843d0a76004401180f1024a0b3c16a839507ba01dc158815b1ede01940c78113126e054c0b585ef1f0642020c7c74f0ede02843a3415b8022008c0788125059e0b541ca83dd00ee025c11790030b621d4c16882d5238e04c409a83a9100503c603b8019088a0a4c0f891b1045e059c7b74077832201dc0628453049d01de00c8011031e03c45208f6f02b601dc0c8ca4104023dba0c7ca41018a0924222915f1edd055608780dd018a008c00f844b059e004416982d5057615bc15a8213200605540c786d907ee0f6c2ca812d23fe) (q (ReplayFast.packedGroup 6 0x54c39f4021824e008405d800704b6005c11c84f509e60af415d82b50ec21d5439f874b082e05bc102875b0eee3e6c2b683f505f618942db83d30cd60e7c7fc87588043005c00386e700320af43884019824e0ae415984450ddd005e0938239000e13d4279801d002e032c00c80210dfe1c1c37b806500ee1c4437980a10e1901de15d86ee80cb05ac20b812709ca09543a682050e221ddc65e82fb0c42187c32386a7053e166c2ad856709f61c0c25a83f507a616dc2cc839f013d0086003801900421e3c0e4812704b6139404c83cb0ce6179c35884fd0fe9008615d80070032049c12d807700ca06142288021087e003c14981250e7214ec06d4077824e096c0328077030a1144010843f001e0a4c092853b01b61c74050873481b7077c08980af9b7636bc13e8d8e80ef06142288021087e003c14981250e4214ec3fa81130a5a36ea032c4f5091d006600c82b5101d00660038065024e1394158801904b602ec359878e803316ec09387030dde157c1f484bb0d521a4a003c0af0262006406d800700ee0ac43f7407783a201dc15d82b10ff20fbc45987f480ef0ac43a5400781b6006409880af024e001c3d087ef0ec2026403282b5039219cc415883d0bc205b40c78f830245001e00e8131001e02b409380db003207740e880070e7e1d2c1298065056a1d6c3b680772159001e0e88127000e044404c867309be1a3c82087dd00ca0ad441841118f1601943cd400783a2103c09380bb058a05b41f181110f161e4c37182b509ce1eb482085bd215a157c2c38df50d120f1c477849b0d2e14c4003411183a2049c04c85fd0ce5036e00c8131015e049c16286e70dfe1b8438386f70396105405f84e700ca1c0c0b683e305621bbc15a8711208216f4856855f0b0e37d434483c711de12f425c8697000f14a40ed82fd0236044423980068033006409880af02b6036c15d8839107a02843e9415b85761db43b480a10e89036e00c82bb20fe203a00cc13101b602bc00e81dd001e02b400c82c302b61bbc18685051a75056e09380bb04a61cfc3c987a1039205ac20a82930f521c5c11f92148033006409880af024e1b9c37f87070dde072c0b58205197a189431086910c8e40ec2cd8426803304c40578127003220543d08761040a072404c8cbd0bbe19ca00cc01d0262003c056815b024e07743aa80190f25056e3c78127040a23f404c875082630af440782b30572056c057801d024e08e400b80cb034e04c440a87a10fde081465e86210c8e495c13787d282630af415982b9088e1f841fc87e70f8604c422585470fe904c620d855f03021fac3f281790cee0714390813114990fe615982b9057a111c3f08451004200742268397089e112c2ad855f0fd60c1c807913907f20d6a227c5490f85112e09384e70b7a103c162863e888f1ff409384470c4a32f4102812c888f16f42ab41a7824e1bfc38386ef0dee16f42b08205197a189431086910c8e40ec0d3842682b702bc09382b905660af41618293025a094c38386e50e1a40d4379412d8f5a056c3c340db815e049c38580db0ece04b412982b90f4904b60938819106a0af442185bd05720acc3d287f3040a32f42ab862481b71c2c0578835103204b406d8843024e0aec15a87a50fe6026448240dba0fa02643d282b101b504b6385812704a61e9415d82b11086036e83f87f2815f2024223801d001e036c05781dd025a007400780ad089612043c7444ba16e04b6282800f003a02b409640af89a602bc30e40db888e114421f853b03be036c6ca8861089a219409644478572175c15e85dd0b3d11163a686f680bf017c8c344018802069221ec095096208421e3c16d03960f1a217c08b22d50b2623d8f3900120bba016c22501a600b4164875e83a7088422e86570d46074c2be88ce884703d41a2441f867e15ac246441188fe120a008c0110ae11016008865882f700440bd4401802241421fec0110ee10fee008848687e7004486443e7802215da1edc0111fc50ea60088fce86af00447c0413b802204ea0a1c011028500960088024867f004422a433b9de62d0a186c30d0432355a186ce070436351211ec30d1e5905367a28305029a08f219bcd3f1a950c8e2c084c4863308941138d7286233d942628eef0b023bb2186c225044e3622173c4e11c1d076e0ef81db0502484a16ac43f088e124a041c56d01050b4e01d84d081e300ec07842d18a3e0d5a167c38d21c90b0e3758126803f022c00f429b86320a6a15bc4ab0a11027e28b809e84f317e470b424988b612fa0b7c16f20c108fe34a85f50f0d036e010800f01b604920c7c23f07de063a11fc75b07c21d820c7c3e9105506062ad855f0ac246543f5417f806a43720adc7a901421e2a0a9c4d70d3104de228843f0a7504b630e859e824f1ec486881db03ba1b2421f8a5080cb060403241159d7a03766d980bd8502385a032c1df03ba15e4157402388ca135200fc22f0485006604c82051aa1004600c80110ea5006606e8065056e1f7a008c2c302da004440380bd026e2002008c0230032007c0088127075e191406e8065017a1f7c40082c30f920adc0998753038e04541f3816d1fee0542093c0dd087a0b3c22282d105aa054c808880302fe1ffc09382e71dce3c1418e82f90dfa04b468841278ea602f440080230032007c0088645024e) (ReplayFast.packedGroup 6 0x19d40a98c2e815b0c0400284f081330fac1ef8af0806300c415c82bb030100c620c841b013219d40188417015a2f0c56680e11f1243d4088822722a60efc62d40998062105c20c80ad17862b341ee85af017616640ad811b01323e24070411b806216bc1ee80bb0b32056c7cc80988177106420d80bb06fa212a05dc031082e10640568bc3159a02ec070c0e102363e5c62b8c4d044630f208dd0f50456044205dc0bb082e10640568bc31f12044408d83bf18c6067c13d8c2e823731840cf827b1855038660c8c0b182a08841df8c0c8177105c0568031159a106405d811b1f2e3e2434c40bb815a105c4fe80bb00622b341c291690c7a03840918c0a81c3062c07041239802302208dc417083202b45e189fd02da2b34018841b177643d408881e1045629d4149907b12dd00c6018846b1f4611242c984dc8223311c1df8c488063106430d83dd083606fc018818102b6026433a8cc50242048c8054099882e10640568bc3013204b41bf8111077e320413e8c608223324413e8c628133311c1df8c4913160dfc0964031815a105c018896f0132105c0568acd052629d40f08165183d02660568417006225bc20c861b17862b3420d829314ea07840888c470cea0efc0a94031882e02b401882bd13f900c620d8417015a2eec09a841917862b34018816d1a2a14140e18417012e026407588e681bf23b41f088e4815b33147e981310526046c05685b50386106406f89b11346139c4e2814d049e07840f28c47061e30ea08dc4190312063c08d4189823604c61ee81bf2016106414982bd026206240f08c3f02ce3fc45fe8c4303f20bd461d418994f20f84539411b815a45bc0c08a010a8a170420c89fb056a27a491e89d6815b10641f1818501be45c45e38545050d00c620c8031030a037c0c08189023602b41f18bc509c6072c20c8bc71a1e1a34344867f0cc60e6a0c4c4171796138c5e685bf08362eec2a2841917862d6491e82b5170500c6018818882b7105c20c815b17862f3c1f28bb08063105c01884191786106c5dd82b31706224c5ac4031883206440188ba307c20af45d54191882e106415e8fb08063170c18f8030831f0af40adc15b07d60f7c5e4415b976e0f845d740318062106415e8cb5021a056c0b2916d12d90626018810d082e106406f916f13fa26c44ff811b03122444500818f04be0a4c4d1418f8d5627fa0c4c41713fa170c8b7815b826a0642018c3dd037e106401881a501be062408d815b031e27fa0d3c1fd1161063e0c080df09c6170c20c89fb015a10340c782b513d20b042b381af1401063e05680df035628042a2829a82b70f740df8031034a062420c80df0236056c20b818b0662304a0c4c3dd037e00c40d2818102b6105c20c8bc313fa062c0c4861b0b26304460e83bf182a262c13f8c0e8313056c1ee81bf0062069420b89fd0316037c5e584e3030216bc2cc8bcd0b7e106c20b8bbb07ba06fc0d280bb179a15142938bf908322f0c206837d0a9e0f0460a4181882e10640b7c14f179e2f0c1f489fc829f053c50183e113f5056e1ee81bf0062069406f8417083205bc0188c09082e2b34070846509b2129c61040e1a26230ca018c41701c200c46198c1f02b6308c566415b82b60af401884170832037c0b7c11b1859056e07080311866105c20c8fb11f1e04c425d8bab063e30b2018c0311cbe262c088414f87c60fbc5e44031829e10647c485af01c20f740188c7f02b61664623853502de18f413d91e118c105be0a784191f12038463f82bd02b710647c484171f1e3ec409884bb17560c7c63c414f81c2056c20b8419077e2f145e18ba315960c7c0a78bc909760cc4643414f882e10645e1841b17720f742d785990a4e2f1c15e89fb0312053a0adcc8d02b616bc1ee859918920af431e82b51a3209ec631415b882e10647c78fb1026212ec5d5831f190504c656583e115a500c6070841902b604c46468031191a0f742d78599192216041b98bb6806310640988c4902de0dc40188c6a82df2b1c1138c5c82b702ec20c8f89082e31ec1b38baf17620f8415e8bb681c304f415e80e082a732441408c4882630efc1b38bae825b04443368c3882233104634827b18a1038605d80e107ba18f420c841b02220d7c091cf370729046e18f89ff07c62f1205dc4190176046c1f68312823727ec1ef89f68223112421d84d881c3164c09e40df882e10645d18ba507c627d206dc009223502ee20b89fd082e450c5d840ada2e245ba04fc48b0752141c24483fa80ef19f4140913680e700f4039406581fa4572014c37b1ee500862339166803b0af415c82b30259006674a8ebd04fa385a00bcd3d1ab609f46b2400f8e2e1ea481a8786800f001c37d831d0ff9001e00c8007001e049c12d85c309ca005c80440198032001c00781270dfe1c4415e82bb056a1b9c37786f7039609541028cbd0c4a1a446874019800e003c00e812700321b9c820868f0d5a1a4c37782b120fe1bda00ec007001e049c272825b03a20a2c00e812707de096c2728cb0803b12ec093825b09ca02ec2e1801d201212dc25d81d10d22179c33590c501c2037c0148fff01023d5a00ec75505721e4a00bc69110c5003e0108007002e13d421f844d03ba003c15c84d70bae1e3c19a8480801f13d40078861093d003e27a843f003a11340ee800f015a))) (q (q (ReplayFast.packedGroup 6 0x8947dc85590756038c2148123072909561f1825504c20bc44b44261823204744854137826e085c05f833c848f117c23184e91c9d04de05f8331026d04e6233858b037d04de05f8217025e07fc45881370271052623381a10a7504de10b83f8817f085c09782010912122c05f82bd0146068c0cd80a71fe2433c09b85050bba137455484490322091a09bc217025e02fc0d190cf1fe2029c0cd80a3057a141c1dc815b028604dc25a40bf8916085c09781ff1162080405f832f219e0cac82a82330b2e098205fc217025e0fdc15f80bf1e6e164c2cb858f096102fe1dd83b9042e04bc1fb8175057e07fc45890d70402122c04b8507049a107c18b863d05d20ff4098840d080a056c24284b302d2020c17d8527017e25cc13886bf0d2219ac0a4828f127e411c4be4149921e242c102890c817f052c0a48d15050a274450782c509ce02fc2e4428584e21afc3489215139a43b45054205840a0a121fbc2010916085c09781ff11620ad41dc83bb096e0c6624584890a0e038c31e82e906020fdc0a982250b560c6225bc50504664154130c63d05d20c041304299853201ea256d26d1a75064e7c2819288a7342c10182f507850866716821919cd05b619f854d02da054c15f44518cee153219ec46506790fe61c99158848f0eec01283db048e12b41ca41538262054c22843f7803e022c1fb813086333e24259840485330c6417a829906320bd42aa82271af1086e10d845305e60c1a0b9c3f90319057684d83fb018204b2058c173007a38cc0ae8087016105ce01e8172889b1134096435b895e0d6a0b9ce33030205ca09cc6dd027108962bc8e0a8437086c10c82251aa912d685183ba8963113c0984073807a38cc03944ad83424242250c2170012004c10888a888ff069442d850c88a711fc10c82251aa50d6e154820e855f06941ad4261857e411422982ae84a7028413088d904a62c5a130c26104aa22b2248ce870921127e8d2826104aa22f2247c48f1282044c7fa44919196094c586448f84c209546a44487829e2c8a178c113139100c601882f0890b056c044818285330894446424d8532089c506415b81c604b202cc24b049a01640ad44838a5a08f2240c63d0f3d07c685080e882b7056c0f8447f9ece380a10dcd430436381223ac27b05023a0a10ec21d06e60dc478082271c69087610e8417882e3c8a239c3710539115614e83751dfd114e25184518ae60cfa227c3bb072a0e7c1dc444d881a04c2225c8f511e6230c05088d2888f06941ca429180220a421b5c36b06ea360a222cd2f1a720da4699443f856a0e0a21ac25f05dd0dde19c82e306ed0fde1cf83a7025a0a9c15f81831f6a0fdc1e943d9802205ec1ec4427878204a420c441f8dda28da114c077050208a419b431986322eca20dc247021510664d98d290452366a20bc37506e63bf2208c8b90495103e253833e881b0e9c1dc426d920e23fc3d18878822f103408b88f304c22f9a08bc26d04c2045a206c5330a5e241c1308bf6880709340e283fb854e02441c143f9854e04b21f2c3a702890f061e0826107c742ac463896881ef012407b435582860d521f0c4dd0ad20cfa0edc1eb03b61372049c093228906760ce812c87bf3634706827f1c010f4613688ea879f216c1ed43cb81fa0c02022c04501610f1e0d0833e867b189c246415d82ba04b2173c33d05cd0f061e08119023a211a1e0c855022621ba0ebc925124624ac0eb892c8737387c7958ec8813b027444c435186ee0d4475d43859a8e392c70d43818b1e063a1bfc01107a50d962d8850686bb126c8874359854e08da04ec09d063a2b5a19ec281113d0876113821d1c110c5618a8eac8443386c73d82211d890c7e22e922c862711742308dec82030404096430f806644f2056ce131be211d4056419589360652186c2811b6509e609c8278860f408404b830d1c2e087c73c4301831209da17ec3d102a90ab600883d8842b0ab410a42cb831e124a056ce1f1c2a38746f88e1b1c32075422c849b05960efc2858609086a19842e580ac85cb468427c42c39fe2438c07742c18b9e12a214fc4631a050a7614e829f1bce0dbc6e5429f86c60d946e8429d853a37aa14dc0c5035e40041538091051706f41094287812204b202fc307060a12b41eb40318062017a039c03100e5097e0188410847f00c420f4175806205d2111c03123a907ae01884a083cb00c41e741e180620d720edc0310b19072601888cc838b00c489d418d806206320d6c0310359070e018872c837f00c442941af806207aa044c03101110696018851a834300c44364191806246020c7c03123390626018851c82ef00c40bb41038062040a0c0c0310db505b6018856a82b700c4242415980623d620a9c0311ee905360188158826b00c430b4131806216da096c0310389048e018851b23810386018805f05dd02ee2538231041e10f4803404b8a3244d2023c5db0d463d7a018c031008e0444070804b05ca02ec0188047082e106c2d985c707720e1c0b38c4305ea2ff2070c04b01c2048c09882f50259048e0188047070e3f4a025c1350096048a09ac04b1889048e0918c29050231da098c123180a0a045fd412d824631c41408c26817700c4023833d07020d6405d41238062011c2ca84028237002483341118342447a070c167198902ee20c841b025a) (ReplayFast.packedGroup 6 0x11610b804514d2456411490d70a0e110422482a70366056a022c293042e10f41ad81dd09161224100863103fe474c8d480e9065604c41dd818d01c249b41b082a105660ad4224816d204e233c203839f003e0e6c056827d1ab608ac74b401f842e007c19e806c803f007c10b812300d9007e036850508ca085c039842b0b2e32ac036850508563efc2448045003e13fc232821703b615341d1821a80e7007c022806d0a0a0c1c05f9184808b01b4232821700e60fec0d7808f008a0e0a039c06d042e119481e8045856a452200fc06d09fe02fc10b8073233201148b08117003e100c064850f08220acc261401f8a0a045c134842b016213fc2328007003e3f9c36480c90a1d02c623c847d0161007e253801f067e216c09b83b4816302c40d6407380e6059c0c34073842e02fc036814d00e6061e10b80bf00da05342828269085608cc79b88f900da141405f821905ca09741288187116d053614991c9022f1414134842b05260eec79b848909fe11940038137067e07ac7d1844e8163007c364406d816201b424a40c783821324127406d80da02c410b812f02ce06f40638d3b00f20714047926d039211e4455849308d20a62063c1f1042e01b40978ff10162031c0b28167022e11ec0c78453054a05d208bc06d0162085c09781bd22b23edc0b3824d045a059420f80bf1fe2031c08b80b303460acc10e81750a6e114c1d68030822f066c05940c79ffa05242c5818e80f706f4411926d08a201e604891f280db02c424a81f1018e34ec05f80b1042e01e4441924b018e0d6c0c7807b037a3ff4107806900da08f415a852d1121031e058849503e202fc10b91c9017e02c403c8217025e06f47f8860d0166128415e82b31f7205240e1845281630a4c0dd814d042e045c69d812f03fe093c0638243031e072405880bf072606fc109843b056615341d58426822f06ec0a68217025e07fc125801f031e46640e480bf016245841c981bf22fa10ec23382b3056a15341d583c1022e26b20ddc0b1017e06ec1bb420b854209d4224917c8377085c05f814d025e07fc12780c722c2092c058839306720b8c8be82a1056a05246ca414d842e02fc058820b052634ec11382bd056a063410681bb0382002c0a6848f0831089e05f833b042e04bc24f81490905082e05f80b10676085c14991c90922082c20f848f057a0acc129849e8417085c05f91c90676456486b843908920acc15a853b091e127c29689ac816302c40f8c0bf05b9069e2e08fcb2185052e1d6854d026f068422340b184020a4c0588217025e04dc69d835b056604c4106818d0026006c1f24137826e085c09780b11a760d6c2458489026234ec10b814b05d6153414c844909ee3ce20a5c3ab07460b6c14c4137842e02c469d843d06b604bc2458489017e001c1dd83b9026e04c420683a3073e0a641c3838f071a0dfc7e38419047a063410582a1070a09fc1138ede826f0ee405883bb042e34ec1ad807b025e02fc034850702620c5c2a1840d0746063414c82b5071e0e3420c823d029609b48f8852d120102c609b8217017e02c209bc217025e122c24480bf000e0a4c7f88137239202cc8e1860d03360af4159814921ae093420f821d034e07c41d58395034a0d7a0f8c96900d2112a0d3c01107ae04c423f8724826f085c0978ff1052604dc0d1819f057a0acc0a483b902ea0eec1ca839d08a504de10b80b3017f04dc05f8494826f04dc05f8217053504de0d38137017e085c09781f1037a208c12a827101ca34ec1ad820f054e04c40c7845084e304dc10b84ad01d1095609b8217095a03aa0f8c217026e02fc0de8d3b042249b40f84137817e04dc24a42258276056a09bc0bf042e0a6c09b420589ba18f422484a322a904de0d38137042e04bc28380e3038a066c10b8137025e141c05f832b01c606f48ac8fb701ce093411681c523fe010c4118ff1062e18f413b8225056a09545338a491516081452c422d83f608b212ac0bf026e085c097832b0a0e0c5c7f880e701c6089415a88230c7a09dc0de9159012e07140b481bb23fe1214021856d031e05547fe8fc707ba17644ce89a1134e08144cf42259046085c31e8277037a45641268fb7057e089412a8a75080e0944243826084ab208c10b863d04ee0afc1128407025e05241268097029e09840e291ff0086107c10e825484c307ec0fc8df884ab208c10b812f038a05a4155818f02aa15342ec83ad134907be0f784068453022c53481c8834f02fc0a2c217024504f60fc8da0826f02fc14a412388ca06f4249838109b902fe1498217025e048c09b820123a6069c05f82bd056604f40c68698817f069c09180bf042e04bc09b8144834f048c10080e9018603bc05f848b0a0a3ee416f8298828b085c1c9833d1a760844936800b0445048e14980bf033e085c24040bf817e085c0918393067a085c097813704023fb434c4137834e3dba091c0bf042e122c1008f6f01de474c0748505018234ec20c8211031a0a8422482b50a7608a411e40bf8526085c0978201017e04dc19e8123057a028c0d1819b0566029c0a48ff1085605d40ad85a506aa114a091c137017e085c09781ff1162427c31e83f9083e09541d581450112048c15a85a90272020c0c1815a824702fc09b8217025e07fc45883f9083e095431e83011fe2427c10082bf0292)) (q (ReplayFast.packedGroup 6 0x327209ac1350d0d08361c5866e84170a5c23a83de840b0e2c21541f18c9218e208ec11d023224420f6c00f0929066e0cd812c83a710dc7364089938a09644ff407181120a741b98070839309ec1408e5a820b36c41b18db480bb0bf402e4101820a04020e2c3010049070621e82b121ed06ee5e58bd30f4627fa0dac27b1d2906ce00f88dc8363247426a40af803e06c2012c025015d032601d81b2806b00d406441b3806600dc69741b1913228cc1318ace835f0d3c1bf41ad9c220a0475341ab847a0e6a0d4c01f0441063600f9114830f007c135415d8a4205720bec1cb0dad05ee00f82d282ef133c265800f000e0cfa0b5c22b060505866c78da7043e34aa0a7ce111d4a08ac6ae4145803e363c6dc822b1a5504ee6d88e1104f63a4a091c7d1046d045e7538e11050236c2081c50302a901c61b384731df5007603889728037006c0be9154801f003c15d800f056200741978103022e0b0c05a84890b9e048c19588bb0951048e11a800e822f007419790cf001e040c055911f046a3e8419584eb016a415407088230bd5040e00e832f01de02d60b3865c803b003c00e82b1179a2f3c053cb5901422e0a008c0110a49007600782bb003901ce22484af00ab01ec098401d803a10740078055015602940548235045e4004100829305620eec1dc84891fe2029c0718503044605240ba807308a5029e7f884890a0e019c16040739f720e7407083a3002a0e541e6815480ab0074149801d040203bc0078505046e3d1418b8631235207fc7f0841d07720ae415880730262409c2a1814f01724424038401d801e0aec16a8295001e23dc081809701560294054822f027640047db801d062e056c0b482d5083a048c02a80b5014d01560a7811700a9048e2058407022f0eb40bd88690cbd0076007810305aa0a5411a88f710460074158850704ea0ea423381650ab1040e47b81bd001e03bc0748f6f0a0a03040dc40b994022f5483f8b86816b051467b8e5503ee386a053c5d9135249dc4d340899dfe115477b829c80ab107402a4073801e08dc07480c1098d018e0a1839d00c5017608181e080ab05841f583ed1405009e26783db06ae216a00ecfb900ae407a007c00f03fe02d2007c05d004e1b7c7f08027016a0804244801d001e0cbc86780ef0b9e3fc42cb850700aa12a2007c2bd004e01cc18b8503001e02e40d581b1036a03a404b82e907fa04c42a18089125e34544dc4089a3e2022468a89bc801f0ad408b80a70a8604c400783fc822f24bc54c8aad13722af456b82c50266071c089816b082a3392053c089039e47c45684089926647ac4844073891203bc15e82c305d20ff4160812f07720f3c283401d816a122c2448201003a0cbc86780ef1fe2068c15f90cf065e03bc0d18fe51f3e41542e782c10ab204bc10582050a0d0076013801d062e01cc4978aad15ee2bd40508241157a0acc4dc4073822e2b440e7921523e21a342a386bb064a2aca012c10d05cd007605a848b091208042e78aa90cbe007415f905501de0b0c17482c107ce04bc1dc885b0a0e4524039401d955203bc0449055004e0acc0cf80a7003a0b0c01282c1083604bc0ba4117926a24cc08b8a6d0566242208bc925126a24cc0508926816b01740138a3280bb045c06881f30a1e3edc00480130186400407480b500ba3f4208bc02702460cbc7f0831715a22b3408b8a948247034409187b9004e0b0c283818f00aa0b02091c1f3024505b627681ec82bb0a9413a40d182ce03420a8cdb3029b0a0475e414584c233740fa8cce826f0a940e1411783522a8a068c1f30529017621b843901a201740bb82128213068486c4107820e0542075c2f71c5503960d08538819300e469440c59c3e087c73f406d8d5e33b2013c06d004e0512051c01f1aba384410f8e74811b0dc420b406d80da028c06286670119031603685068147028c036808c8147085c051806d003e438c2838f6d14d20c5413c82f3016102fe00f85f88163007c05f40a380da085c54286991eda0adc28340799f72480c070406d804e01e416a8217052a028c84f8fb900da01e40628ff10161028e05180a703360892062c027037a085c14d9158817f02fc75240b1803e0c541cc80bf05ea180203dc4790a9901e601381bd0d3201b4013821705363fb2036c0e70d3201b41548027042e140c0de818f02623f047f0821100f64282036c0e70d3203940138217037a01e41078109115e04b2022ccc305f23842013c293016201b479b8201004e41542458045042e031426e8449094607ac7d180730346067c215844e818b02c427f806d1e6e08040138489042e164c15a82bd0b9e12040ba845281630804013808d955241540c882c30f72007c21a84a8804f1224245820100da011410b8505065e140c7f883b90776009c0a4808d0346067c058408d86320afa013c3bb06c20ee410b82bd213e0ba4177835710b60cfc259808d1f1202d40418027003e0c541cc80bf05ea1a1467181d3198502fe00f83488163066c1ca83a102b501ce31e832080db01b4100850501dd01c64ba89570142251a036c699008b0114038806d046501c6022821700e23dbc8e9815c80e3085c0228071094e07f47f0926d00e603aa056c0391b1d01ce253821724da45e41ad83fb0a021132038c0712046474c062815c808b0114036c1ff1fc1) (ReplayFast.packedGroup 6 0x3b32028c0471ad600f409380611cb638a40fa801f0c16184430c86150cb6194c24b8e831da2022c23d8ff11d9a015c7dc80a905d63b8406d8edd07fe018a023c0011dc638a422e80611cb607d400f80330e921844023860e807b38a40008ee308ba018472d81f5003e00f46b587490c22183c2ed86a300a23b541ae830e80a3018472d823b1d0608e40e0403d80c2396c11d8e83011600f467f822f234d00f671480611cb63fc4766817b0c1e1a8c308865b007608ec741823900023b8c22e801f1e8a3b547b2868509ea096c0ec803d01c60fe40a38361015604d48df403d803e08bc44c400180c2396c000803d047208ec1198e82807b018472d803d19fe012428284651c520144766803b08c607d400f81b708e2123201ece2900c2396c0288ecd02f6182c30a800103ea039c01e842f1d0608ec24b80571da1014679b80019c5235ac01980611cb607d400f805100023b34231817b0506184474185db0136057c03e85fb117d00060288e290066018472d801f08da1b547a08faf19fe40546e38ee100920dec0c58edd00020b3407a85d500fe14147418231228d014671480611cb6034c67f86d51d9a05ec308865b03ea007c08f8361019a02ec76e83c50cf2058c8828ee100a2014c0cc40bb9c52018472d80d319fe1b54766817b0c22176c23181f5003e060c0bf904301823a0c03e8ed5094e0c242fd83c90175060e71480611cb6034c67f86d51d9a07d400f811f06c206140c18dc706e23b842cb90da830700fc0b185d082e73714059406180c23b34234886682d3183c315818680c302d467f82f500c23b420afcd6b1c520c3c76a415b803e28ca0a1c8e1064e2ec2096c45d0441046e003800d002a1834200410b952a2b3c12d8898818300cc87480c081f7119c2c484cb09fe06840c740b7842a02da07cc21d066103b62e085bd15f903ae29e805481933d3c1c88fa4806b032401a40e984ba197206dc363053d030e44c8ad1034e2b32060c03303c502a6214821d2281029604e826a812f34840208ca280f318a40b7405d9cc221d47444055801e017c02e91d323523dbc09680c100aa0ae415e800f07260acc108869915462b4456980a11569015602e91a923a604b40608f6f00aa01e4086800f0726084434c825d001e2a8c4d88acf12522b4409981c70b7e161203cc05d2352474c09680c11ede003c1c981b880bf11940d8405d80aa09740cf8129090203e415d8205033e09743cf80fb01fe046c0f3800f1fe21b747dc826500be05bc0c18d1a80ab0154007805d05763dbc15a80e905320e4c19e815f041e030c34c8fb908a6003c077831704ba3dcc1d581d715a200941058aa3152a2b3c11d8f4a80bb015407791d32352003c17f8f6f01d20a641c980c1037205cc34c868304be2b4456982671545015602a8079001e222c15a827500b901e6007833d07263fc412e8079052e415455480ed1ca6036c9368fb90dba09e413b80eb048a34042c08f8f24ee0a0413840799fe2003c03c80970856394c0d186070c7a0c042294097801e222c071810100bb01e47f8845280ab3fc411780a5015207fc12e800f0b4a222c158827500aa0ee40a1829720aa03b420d83f280ab003c4458275057616948d880ab0152181c02e9055155203b421583f302160de414e805480bb003c2d291b101c6003c30380a5015602a404b825d054a0edc02e814304aa056c4b4816916a634744fb42a5801e222c13a83ab10d2114a14ec353081101560d282d100a9097e494825d801e097204cc0991599085612f845682ab11742bf8748812302440aa84af0429091e1238f8c85372d6c0508b84842743347da82130aea0f4a14cc00f0d390a5e0078330851f067c23b4287912a229c2a388491146442445341cb90ee072c4fe406d80da1abc66381f519a9094e5688acd23a224a20f7c2530729017e02f83d481cb11ac07241919a3e36040698ebc81bf037c4734011880e07bc0084161803e05820a7c01f029d036e0c880da81d703ac716420d81f608320eec1dd081d01e623d807880c700240314073895601ca142c00f230904de2d6813684ef24d457e8ab3206a2bda0e5c1cf039509c6558893308422bd2136c3bf11c9065e64d8c990502329a0c0c197030101761d0839f00b909ae74f811f1c2d0986757885919f506c61c981b080470aec1c9802284bb0a4c24a425984b2097447f425f83f207d466641bf8b1206fa12ec879120e41fc46d425984b2097481a88b4827b0a3409e866884a309446db425d9202232405088d684b3213442e884f0142217a12ac42900e1094e7b8802484a332ec0698d34849f22c419a424b8f7e0d9c3e34039805e00e465441998332092a07cc79f08ee03e407d815a849b034c6a5412b82ca04aa0ccc1990259092e004834082bf09d40af8174849311141b5836d1ae9090e1d1886883073c1c17a8ef0811f023c14340eb830603ac663418385e60be46644173a4da05ca0a0c14101c20bbc0098182847b0bac1768441225908d61b78581044908b6097850684530ff42cc41e5873e0792111c389044508961128684844f003c44241d1893a10ca0e5c1d10396211a112cf610491088e0d08824844343840f14101820209da10ec00f066500c623d803080bb0174096418f831e0cfa10dc47d110d04c6098825f0a99086667c8cc30456)))) (q (q (ReplayFast.packedGroup 6 0x7d419b40319be607246cf402d801e141c7b6822d04e60092001c01b05760ad415e8005001e0c5c2818175004a007c4d88897114e225413780030a5e22741d88083114622842e090770d8a109200dc02d00363dcc1d880f88037059401685030526003c018817502ba0c0402881890542006c00a8059019500c6016850300660524012829311ee00c41e18f3308f600f40234031852606f441188ab08f6001400783ad00620bb4098854d01220aac2bd8a4b02f2048a023c01f062e0a4c00782eb075e011c035889d0562112a023c88914ae29fc54080d91f2900f647b847b04060d84175839d03e204f41e2855d04f6008a019c02d0a0605240b38452805b059c14980050a0e05b4275800f1046124c7f78469005a12a40268165056217aa016c60501c20ebc151802d05ca180a016c0b700da0be40f44005852613fc2828823000a23ec7d1816702ca05742ac4027870e10aa011c02300fe378a011cd9d016a32fc03d8dd100b60bd46ea847b0046376c897848c8047008c6f680b5197e01ec6e88027005a34e46dd8033003e0bd46ea847b074a03c430786a3023e0d840718f470afa00f4214819d081500f603d803d1ba100b601380cd016a32fc019807b1ba2008c6f6845b050636b4016804e8067016c0fb8032804f01ec6e880b5197e016c17a8dd508f643e4013803d03e6125201ec11f00e20e74175402d804637b405a802c80671d8c6d2402380b6008c01e8dbb0066056a01ecd9d1b7607ec01e40339b7604bc03d8dd11b3a118c01d801f03e6078c30885db0102033402a81fd008e22c46f180e71a7236746dd801f00660c3c031408180b601fc6f181731a7236ec097801f00b6226456780d304b632fc54a81fd049d01fe03d80471ba101ee2348f39001636747f88d3905b6016c03f8ded062602040f983871bd60e4c03d408180b61252016ccbf005a36ea03fc46900b606c203dd13300f302043a48195093608ac06083e902a9016e05a8cbf1b76016c69c80d300f237b427a8d9d03f605a43af405b80b63fc46e8405b816a32fc00782f51baa11ec7dc83a500b6066c3e840799b7601e40f980b5197e07e46d2847d1fb501e603c8d391e6e374402385051bc501e600880b5197e36ec069822680c736b421e8dda809f3d146ed404785f200f605a8cbe804f007c6dd40118022009c00782688023009c08880271f7e1194008803d229a028a01ec011004e3efc27f803d034206241014011804e0044023804e807b009c27f8505001e001c04f80630079011e10b801f008e34ac69e82811ac9013e0278011004e3efc27f81f300c606940d081890492047c19b404f8022009c2828d451a620a047d08d808023009c27f8505001e001c0088597044600f404f81891b2900f6232803d0b2e088c44c8ad115a614b444d8190807b45341834011804e122423284ff001e001c0088217003e076c02380bb067e07742528161018a3d6c32a8f43050238546ff804f0616090c7094011804e3efc244846509fe14140f9800f00c606940d0818900f2226479d82f305f200441e183f11a150046007889907ba001c2a5815300220eac47083d103e200f41464011800e0ae4008407981ae0092031c505001e001c04f8057a432226201ec0f10c22176c23180d7118a23ac47688d110e248b2013c07f001e4614007800709fe122403f80270a0a027c79d846500ae06840c48d95001e001c0b283b90a960a4415c816e804f00f400584651e72004c03f84890a0a07cc007800700c6015c013833f03ba05dc25283d902de07ac2a1807901260c1c043807b0335024e04c80a480f3007c5698ad10a5a030a013c4ff001e001c244915b00fe009c04d4063801e01fc8c2403d80fe003c055803d00f2018c8c2915b001e02cc2828057012610fc183409393623dfc566406388ca01e4049800f000e018a03cc03d091201fc2828177050a015c0b7807905262fa205dc01f0312009201ec0ab00fe122427f8505001e001c01e83b30176046c01380e5050a03d205dc07f007a05941dd403d801e001c2328489015600f403f850501760cfc0ee8177094a403c07d810d033e04848c28057060e037c4948acd01da432a07dc07f001e001c2328489015600f405d80fb02b205dc27f814b1fde113a03dc3a700f503ee03f838d050a119479c800d09fe141407ac3011b2902ee05582bd22b502ae15c80930a0a003c003809f00fe1194007800700c6141427f8f3b001e05bc8c2805681370a4c1dc4093949e01fe282842a80f31224232800f000e0cfc0bb807880af13fc00780070126015c03f409389fe052403fcf1b1bbe01fc720827d0a823b5a03fc1a103123c6c76b827d1c81018e2218f79012606ba030c01f070a35841158ec480af11ac07d81be80a718dc2338517075101460c48100806700cc10f90fa808f16441c4915b21fd00f625183e0800b11941654003800602d467f400380023b6c00182f91d99000e00184690591000e0008edb1da20bcc76690e305ee33fa000ce9900c2396c714801f03ea0004771845d0006182c0bd92271d9a3d046e34003808e3b5401e8e2900023b8c22e80611cb607d400f86190c2a19c424b8ed110fe3d147668e830076127484e82091ad6000c0028f89036e0ef411e8431072e0d1c1ce8edc808f011c6b58e2900c2396c028817b1fe2) (q (ReplayFast.packedGroup 6 0x1c11488eb11da237c42888e30b72136a000c02910fa0b3c79e8ff10402025c7a08001013b245c12882811a8e034c70d40019fe2004443e8061004e0c5c0078007059e08a4000800f050e0ae41588258804f3dcc013809b801e02668c2803481270604092409183120cfa01ac201003a385c008800f0122085c05f8351235e010c01a81148123007467980111d76385c0f984f5021e126c24e8eb11e8a39e2047c48b10cd022e04591608113007c10c4087806e04ec1128080806b004424483651c2e36cc01a81b4808b011470b408588be0212041c2b521bd020674b8e1d04f636e201bc037015a384201bc03b006e36c203fc24b020a1efa03cc01d1d3901de23383c680e70e741db407188ce219a037c10307ad01b645d800280ab003c07480550929019e6f88e191a7a385470780f71985018e183915706a101361b8804c80b70a1436e401d803e0074551805b159e019c494806302660af456889b10a8e16fc0e386bd0eea2b34563806d1b25018e00f801d15a22b4c55180a1156a018c15989b080c7007400f805b159e2b4c2dd807100c5016e007801d00b6007c033806f013a094a035c1d310e50076158806700d6003c15d801d057201cc5e98b8917aa2d7c2df834a80e70aec0398063003a01dc5a48083170d01de007807716ba2f4437885bb210601e42718ba880ef044c0e385b914da0284296808916b101ce4eb8a0113d20284501406b80ce01ac15d82b9056201fc047807700e6460c05c9035010d01de15882b90576019c035808f00fe01dc040408f91da2e245ea8b5f085a280a03bc0670b7601dc4608b5d13ae0734296811300c6022688183ab16a901de0338133010623ac5c38a010226018c067841300ed01fe02d84f500de01fc03940678526019a035c2bb00d501fe03f8b5d16be021e53689d680ff01fc5c38bd514021ae4378407f80ce016c81a81bb062e13b4001407396b2239c4fe8bcd085a2e0a034c3290636237a033c29500e601a4033825d015e0ac415d807f010e02845c2826311a1021e476826317a501fe5ad8263118101ce033801f14660aec1588a7914a6028452f406980e6007c51982b91346019c0348a75057629b453c407380b601a4276800f230a03e479a8fd1202602da034c06f00b5019e0338a7703da2f5400f8ad100b623ac1318bd100de000415882b9179a1ae45c38a01039616f405c831701ae1b447b64067803e0aec568405b80ce016c007801f00d201cc44c8ad3057a26c456882b5154610b455a40738576016c15c806900ce003c4768a03040e2f52034c06700b6000400f8975057624a2033c05b0002007c034807300fe24a415c891100ce000c18b907f0562255a03fc05b00fe021c15c8069039e01cc0338a0100060c5c0b889d6810f01cc034841d00b6000400f812f00060c5c129407f803e016c034807f02260fbc844817d01ae064a03fc00f11320ae44358a6d11d501ce034805b001e01cc15c807f010e1e8c4354087810e01a403f81130b7a432a03fc05b000201fc490408780e60ae44e28257134501a602d8001001e007c0348899125207345688aa30b7214b42a38133069901a603482b1014e2f32034c05b0572003c1588069118223ac05088d080d315f402d8001003a01a45ae8a01170e2ea40998113135d01a62be801d00d207342dc852d0b4e020c4eb8b550756018a041c0a1048227a203fc05b0002003c49d825710a101ce02d800f003e29c202dc07300b601fc040cbd317a20ac414d407f857601ca02dc07300b601fc15d8b2880ff016c039807f05622c4a03fcb2701422c0202dc07300b6096c15882bb11a223b447580a1118101ce02d801f0215016e00f805b00e626c415e8ad315a20acc55a80a1154501ce02d82bb0572280c02d8a01056227a405089d680b7097403982bb00b601ae158801c80b701cc15d818500d6071c02d8b2717aa2f4427281130b7601e435c8bcd1f861a2c7c182b11fbe2e1a03cc2bb17aa0ac45c38b5d0ac241c403bc3ab177d016e0e38073057601ac03b8bd30b72044c2968a6d2206016c5e5407780e60aec03585bf00ee0ac403c8b8906962d7a03cc5bf038e0eac0898241137e2d5203bc2bb00ee18cc5e74077857629b435e8b5e80e701ac12e801f159e2b442df806d15a601c649481c715a2044c2968a6d220628c4566406d803e097449481c715a20ad45518113156a1af41378acd1a9a0eac32085f3020d01ae12e801f00da01ac4948acf158e2b442df888f154501ae03682bb00d501b603881b3057201b2038c01f00e20af407480ea80e309744d8891113ee280415d8a030a5604a429e8119004501b604489a280c70614031406b830a0974031c12900c614f4316802280c70614089811d12d1016e1d58bbc80b30aec05940519102108a027c001052901361b78022808f148c2a0403d8a06052201ac51903be119c11f853a8067117403c40318b620c02016c2d70069006e2218140800b079415740038022141a000c16505260004233801b0b160b2a000c01b05760ad40028293005a140c000828b011e031c09f8073041d000600d82bd05760ad4002802d0a0605d401280030afa0a4c00784f50436082c05980310046000413d833701a623dc1e14031803e01dc22c849d09821a8435286190c5e00cc018827f04fa362a019c875031a) (ReplayFast.packedGroup 5 0x240f9811f0002000c002801d0da5001600281f3001203c430786a30c22196c000820109ea0594009811f0646036c00e836104c201cc76140138006004c00e8ec6802713d40f9800901e2183c3518005023e14cc26240058022000c002801d1d8900160f9800901e2184432d803b010a004c00880090006122c24481f3001e001c76480231176047c1b08363000a3c82009c1f30012000c0008011011a047a004c00300020804245848903e6003c00384f50012004c013801b003a3a8c7088ced1aba06b422e810f031600cc24c849d245a01e419f8e7501aa144c28a85171f1601bc74f401b8002004400d402181060082013c01d001200040d6802700020024086803700223a94708801303e6003c27a857d057a04b40ab849d1ce9009e08680210275004e00480010022003c10b801f029e02c4306810d022e012c09d40098002004400780130012085c00f814f0162022c6d840138002007470840098006000410080110026023c0b28fa70012006e00e8ea4800b03fc0024009848e07cc27a801b193e078c305860f0c321a8c0048f450621002627a8027003a0022013cea300ba35c200dc00f051d004e000801d1b6100360078165051d00261918ea6800702a40368001040212a4244800323fa026a001c00d08520004001853d00da0804244800f006a12a47dc82eb073a038400483af041a0a34470831d1741000e00782bd00b20004006842900da00441fa8035057a122c007800700060ea47b68201091212a47dc82eb01c2006c009835905121a6402b400d801e03e404c4005800a0abc0f082ad073e0bf2000cf410402122c008848903e6003c0038f3d1fe200a443e82cf045200040208097001a009c00e88ed1d8616047604027801e001c0158f4506fe009c136807b0b0223b203dce3d05023762015c2370d322262013c07b0356062c013801d1d91009e00e831f1c3d00360f9801104023d0479e8ff100520b3c0008041012e009c281800d0056122c24480911b12004479e800d1fe2122c24481f309ea024403d81ab1aca352c22e8169244d024604e8281028a0242020c1970082007467a40978002009c2818ff11e82080401582cf0916004424481f3012e01ec0a2809f1b1e034c694409f89ea11840f1860f0d46024406983231b710246007800709ea34dc2c0812d04fa12640488d2c812f009c2818011059e3cf40068ff11e82122c24481f3012e027c050801d1ac90286007800709ea034c764816b09320244012409f849a387a04bc281012e02761808336812f034c0e240019fe23d0410082cf10fa00a479e8097013a3dcc00083ab0762004443e82cf001e))) (q (q (ReplayFast.packedGroup 4 0x1841b8801b0a0600f403b857d0932021a00dc08905f20d4200bc01b000a00840ff8013001a00240018001040200440f9800f000e13d408488bb00a601fc00b401b800a00840ff8009001a004c0018201002207cc27a836106fa005e08f802d003a386c70e8d8f1c1e3864342806703a2144432a8dff0ce20142009c005002600f400180350856016a009c00f057a0cb42be8009002e004c0f984f51ed603c200bc0050002080400e80170212140c02240178402007466181ff1be201240ea8009001a00e46c780050042383c07982c70026116c0018e1b06e20b6432a85c500fa19c41be8e19224614441a28e15077a0c12009c00d000a0044010801d010100367d38005800600440078005003e003403081a91c363b1c82c86ca801b1224008848b000a004c0068503002e007c10b800f000e006c012860d0062054c0e1401b801e483a00bc01f03560a0413e814507963a5c1158016801b00140088009040200d400682f9011100360008003000a007c01a8009001e10ac006804d03de050a009c005003e085c008800f000e000c00482010916122427a8cc31c3a387c01782350932126c24e833f1c2a37fc21e84ed012a06941098304800b13d4008820100120014009801d1986387470f802f06463d840424013800a000c00e8e1a800b) (ReplayFast.packedGroup 3 0x385c0a8800500323adc0028ebd1e823a7c1b4800d001607cc0b28294801b010c095400b9d3e385c08f821700c6002c09540098456047a002c0091d6e3e9c6d9836700090026003800900e202da004c0091f4e36ca004c10d002211bc70b827b212a3a52003c00701a2385c004800d02a2004674f8e171b6609ec74a851901063e8c467811f042e0d448a780be801b001c6d980091d3e0dd475e8fa10f9500260038db31c2e0b840a6400781d2058c01f807502c6005401f8092800b3e8475c40038006385c13d80211d29000e05e8ebc80030024000800d00260014001820100221224007800709ea008400b801f028a)) (q (ReplayFast.packedGroup 2 0x4e40354003803a000c0038ebd06fa385c0028db304f614f40418e94800f0374002c00302ca03240238018800700140038ebd0722000c6d94007800a385c003838f0619001e70b8527000a05440038cf31c2e059474f852706c2006407e8065026e00c46af80ef00163aec1a180088017056402f4005800a) (ReplayFast.packedGroup 1 0x8007000500060008004800f00040038008800300040278494800b001402a8334801301a45d3831d11d1001e0078055000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25055 : (runProg 6 (evenMask 217) (s25055,get4 s25055 0) p25055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h82 h88 h90 h91 h92 h94 h96 h100 h102 h103 h108 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u124 := (R u116 (R u108 (R u92 Z3117 92) 108) 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4596 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u92 Z1016 92) 116),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u116 (R u92 Z1016 92) 116),(R u116 (R u92 Z1016 92) 116)⟩,⟨Z2390,Z6025,Z2390,Z2390⟩,⟨Z3458,(R Z7189 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z201 1),(R Z4771 u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1308 26),(R Z5296 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2633 113),Z6628,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3722,Z7421,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z446 65),Z4900,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1896 u38 38),(R (R (R Z5434 u38 38) u91 91) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2888,Z6839,Z2888,Z2888⟩,⟨(R Z4020 u103 103),Z7768,(R Z4020 u103 103),(R Z4020 u103 103)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5035 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2168,(R (R (R Z5672 u38 38) u102 102) u103 103),Z2168,Z2168⟩,⟨Z3194,Z7021,Z3194,Z3194⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z5183,Z1083,Z1083⟩,⟨(R Z2476 u44 44),Z6112,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3538,(R Z7217 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R Z273 u38 38),Z4794,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u94 Z1478 94),(R Z5340 u91 91),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2727 113),Z6724,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3810,(R Z7525 u88 88),Z3810,Z3810⟩⟩,⟨⟨Z498,(R (R Z4928 u38 38) u102 102),Z498,Z498⟩,⟨Z2039,(R (R Z5476 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u113 Z2956 113),Z6870,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4074,Z7842,Z4074,Z4074⟩⟩,⟨⟨(R u94 Z716 94),Z5061,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u108 Z2219 108),(R (R (R Z5789 u38 38) u102 102) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3237 63),Z7058,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4724 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z5210,Z1155,Z1155⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3578,(R Z7274 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4829 u38 38) u91 91) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5361 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2775,(R Z6749 u82 82),Z2775,Z2775⟩,⟨Z3864,(R Z7555 u88 88),Z3864,Z3864⟩⟩,⟨⟨(R u79 Z551 79),Z4963,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2105,Z5505,Z2105,Z2105⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6907 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,Z4128⟩,⟨⟨(R u79 Z751 79),(R Z5089 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2301,(R (R Z5806 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u63 Z3270 63),Z7100,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4751,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1198,(R Z5250 u103 103),Z1198,Z1198⟩,⟨(R u49 Z2550 49),Z6420,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3665,Z7358,Z3665,Z3665⟩⟩,⟨⟨Z378,(R (R Z4869 u38 38) u102 102),Z378,Z378⟩,⟨(R Z1762 u100 100),Z5399,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2806,Z6778,Z2806,Z2806⟩,⟨Z3895,Z7629,Z3895,Z3895⟩⟩,⟨⟨(R u92 Z605 92),Z4999,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z2136,(R (R Z5626 u91 91) u103 103),Z2136,Z2136⟩,⟨(R u63 Z3128 63),(R Z6955 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4174⟩,⟨⟨(R u26 Z875 26),(R Z5123 u91 91),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2351,(R Z5834 u103 103),Z2351,Z2351⟩,⟨Z3393,Z7156,Z3393,Z3393⟩,(R Z4482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4610 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5167 u103 103),Z1046,Z1046⟩,⟨(R Z2399 u102 102),Z6032,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3467,(R Z7198 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z225 65),Z4777,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5306,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u116 Z2680 116),Z6649,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3758,Z7449,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z452 65),Z4905,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1922 u102 102),(R Z5438 u91 91),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6844,Z2912,Z2912⟩,⟨Z4036,Z7780,Z4036,Z4036⟩⟩,⟨⟨Z684,Z5046,Z684,Z684⟩,⟨(R u108 Z2174 108),(R (R Z5679 u38 38) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3208,Z7036,Z3208,Z3208⟩,(R Z4264 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4688 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1092,Z5191,Z1092,Z1092⟩,⟨(R u108 Z2491 108),Z6136,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3546,(R Z7226 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z285,Z4798,Z285,Z285⟩,⟨(R u94 Z1482 94),(R Z5346 u91 91),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2738 113),(R Z6731 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3827,(R Z7532 u88 88),Z3827,Z3827⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4943 u38 38) u102 102),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u36 Z2049 36),(R (R Z5480 u38 38) u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u26 Z2972 26),(R Z6884 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z4092 u103 103)⟩,⟨⟨(R u15 Z727 15),Z5072,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2241,(R (R (R (R Z5794 u38 38) u102 102) u103 103) u124 124),Z2241,Z2241⟩,⟨(R u63 Z3247 63),Z7069,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5218,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u113 Z2534 113),(R Z6212 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,(R Z7282 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z343 79),(R Z4834 u91 91),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5384 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2779 u38 38),(R Z6755 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3874,(R Z7566 u88 88),Z3874,Z3874⟩⟩,⟨⟨Z567,(R (R Z4983 u91 91) u103 103),Z567,Z567⟩,⟨Z2110,(R (R (R Z5589 u38 38) u91 91) u102 102),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z6915 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4141⟩,⟨⟨(R u15 Z760 15),Z5095,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2326,(R (R Z5810 u38 38) u102 102),Z2326,Z2326⟩,⟨Z3323,Z7130,Z3323,Z3323⟩,(R (R (R Z4436 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4756,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1206 u32 32),(R Z5256 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6448,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3684,Z7369,Z3684,Z3684⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4873 u38 38) u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u36 Z1771 36),Z5405,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2834 127),Z6791,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3980,Z7739,Z3980,Z3980⟩⟩,⟨⟨Z618,(R (R Z5022 u38 38) u102 102),Z618,Z618⟩,⟨Z2144,(R Z5635 u91 91),Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z6969,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4182 u124 124)⟩,⟨⟨Z940,(R (R Z5129 u38 38) u102 102),Z940,Z940⟩,⟨Z2358,Z5851,Z2358,Z2358⟩,⟨Z3399,Z7168,Z3399,Z3399⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4620 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R Z5171 u103 103),Z1072,Z1072⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6072,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,(R (R Z7205 u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z237 65),Z4783,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1366 u28 28),(R Z5314 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6672,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3762,Z7488,Z3762,Z3762⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4912 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1990,(R Z5442 u91 91),Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z6850,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4046,Z7793,Z4046,Z4046⟩⟩,⟨⟨(R Z695 u30 30),(R Z5052 u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 Z2178 108),Z5695,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3220,(R Z7043 u82 82),Z3220,Z3220⟩,(R (R Z4280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4706,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1111 94),Z5196,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3563,(R Z7253 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R Z296 u102 102),(R Z4805 u103 103),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z5350 u91 91) u124 124),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2745 113),Z6735,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3831,(R Z7539 u88 88),Z3831,Z3831⟩⟩,⟨⟨Z512,Z4949,Z512,Z512⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5492 u124 124),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u26 Z2983 26),Z6894,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4108⟩,⟨⟨(R u15 Z732 15),(R (R Z5079 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z2281 108),(R (R Z5798 u38 38) u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3257 127),(R Z7085 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4742 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R Z5235 u91 91),Z1183,Z1183⟩,⟨(R u113 Z2538 113),(R Z6232 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R Z7310 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z359,(R (R Z4840 u38 38) u102 102),Z359,Z359⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2792,(R Z6762 u82 82),Z2792,Z2792⟩,⟨Z3879,Z7604,Z3879,Z3879⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4988 u91 91),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2121,(R Z5594 u91 91),Z2121,Z2121⟩,⟨(R (R Z3093 u28 28) u52 52),(R Z6932 u88 88),(R (R Z3093 u28 28) u52 52),(R (R Z3093 u28 28) u52 52)⟩,(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z5100 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2340,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2340,Z2340⟩,⟨Z3352,Z7136,Z3352,Z3352⟩,(R Z4452 u91 91)⟩⟩,⟨⟨⟨Z184,Z4762,Z184,Z184⟩,⟨(R u26 Z1241 26),(R (R Z5279 u38 38) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2594,Z6568,Z2594,Z2594⟩,⟨Z3697,Z7394,Z3697,Z3697⟩⟩,⟨⟨(R u1 Z411 1),(R Z4882 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1817 u103 103),Z5411,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z2850 127),(R Z6798 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3988,Z7750,Z3988,Z3988⟩⟩,⟨⟨Z643,(R (R Z5026 u38 38) u102 102),Z643,Z643⟩,⟨Z2154,(R Z5642 u91 91),Z2154,Z2154⟩,⟨(R u127 Z3162 127),Z6997,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4190⟩,⟨⟨(R Z967 u91 91),(R Z5136 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨Z3434,(R (R Z7174 u82 82) u88 88),Z3434,Z3434⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4638 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5177,Z1077,Z1077⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6096,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,(R (R Z7209 u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z261,(R (R Z4790 u38 38) u102 102),Z261,Z261⟩,⟨(R Z1468 u30 30),Z5323,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2700,Z6713,Z2700,Z2700⟩,⟨Z3769,(R Z7500 u88 88),Z3769,Z3769⟩⟩,⟨⟨(R u26 Z475 26),Z4917,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u36 Z2035 36),(R Z5452 u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2947 113),Z6862,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4060,Z7817,Z4060,Z4060⟩⟩,⟨⟨Z704,(R Z5056 u124 124),Z704,Z704⟩,⟨(R Z2212 u44 44),Z5702,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3224 u128 128),(R Z7049 u82 82),(R Z3224 u128 128),(R Z3224 u128 128)⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4714 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z5205,Z1129,Z1129⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3570,(R Z7263 u82 82),Z3570,Z3570⟩⟩,⟨⟨Z300,Z4810,Z300,Z300⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5357,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2762,Z6742,Z2762,Z2762⟩,⟨Z3859,(R Z7548 u88 88),Z3859,Z3859⟩⟩,⟨⟨Z536,Z4954,Z536,Z536⟩,⟨(R (R Z2081 u100 100) u103 103),Z5499,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z3012 u124 124),Z6900,(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z4118⟩,⟨⟨(R u15 Z741 15),Z5084,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R Z5802 u38 38) u102 102),(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,⟨(R u63 Z3265 63),(R Z7093 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1189,(R Z5243 u91 91),Z1189,Z1189⟩,⟨(R u49 Z2546 49),Z6347,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,Z7325,Z3637,Z3637⟩⟩,⟨⟨Z370,Z4846,Z370,Z370⟩,⟨(R Z1737 u38 38),(R (R Z5395 u103 103) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2802 u102 102),Z6771,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3883,Z7616,Z3883,Z3883⟩⟩,⟨⟨(R u92 Z594 92),(R Z4994 u103 103),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z2131,(R (R (R Z5621 u38 38) u91 91) u102 102),Z2131,Z2131⟩,⟨(R (R (R Z3097 u28 28) u44 44) u52 52),Z6944,(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R (R Z3097 u28 28) u44 44) u52 52)⟩,Z4166⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5119 u91 91) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2345,(R Z5823 u103 103),Z2345,Z2345⟩,⟨Z3375,Z7150,Z3375,Z3375⟩,(R (R Z4464 u91 91) u124 124)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4766 u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1286 u90 90),(R (R Z5284 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6604,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3706,(R Z7404 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R u65 Z434 65),(R Z4892 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u36 Z1831 36),(R Z5415 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2880 u52 52),(R Z6804 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z4004,Z7757,Z4004,Z4004⟩⟩,⟨⟨(R u79 Z648 79),(R Z5030 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 Z2163 108),(R Z5649 u91 91),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3166 127),Z7007,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4208⟩,⟨⟨Z976,(R (R Z5159 u38 38) u102 102),Z976,Z976⟩,⟨Z2381,Z5878,Z2381,Z2381⟩,⟨Z3452,(R Z7184 u82 82),Z3452,Z3452⟩,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4600 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5164 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z2395 u102 102),Z6027,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3460,(R Z7192 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z212 1),Z4772,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5297,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2634 113),Z6632,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3735,Z7422,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z447 65),(R Z4901 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z5435 u91 91) u103 103),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u116 Z2891 116),Z6840,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z4030,Z7775,Z4030,Z4030⟩⟩,⟨⟨Z669,(R Z5040 u124 124),Z669,Z669⟩,⟨Z2169,(R (R Z5676 u38 38) u102 102),Z2169,Z2169⟩,⟨(R Z3200 u30 30),Z7026,(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4668 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,Z5184,Z1086,Z1086⟩,⟨(R Z2477 u44 44),(R Z6116 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3540,(R Z7218 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z275,Z4795,Z275,Z275⟩,⟨(R u94 Z1479 94),(R (R (R Z5343 u38 38) u91 91) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2731 113),Z6727,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3813,(R Z7527 u88 88),Z3813,Z3813⟩⟩,⟨⟨Z503,Z4937,Z503,Z503⟩,⟨Z2040,(R (R Z5477 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z6873,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4076,Z7851,Z4076,Z4076⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5064 u38 38) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 Z2223 108),(R (R (R Z5791 u38 38) u102 102) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3238 63),Z7062,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5213 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u113 Z2531 113),(R Z6196 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3579,(R Z7276 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z331 79),(R Z4831 u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5362,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u38 38),(R (R Z6750 u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3866,(R Z7556 u88 88),Z3866,Z3866⟩⟩,⟨⟨(R u79 Z556 79),(R Z4964 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2107,(R Z5506 u124 124),Z2107,Z2107⟩,⟨Z3018,(R Z6908 u82 82),Z3018,Z3018⟩,Z4132⟩,⟨⟨(R u79 Z755 79),Z5090,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2312,(R (R Z5807 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u63 Z3272 63),Z7101,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4422 u91 91)⟩⟩,⟨⟨⟨Z139,Z4752,Z139,Z139⟩,⟨Z1201,Z5251,Z1201,Z1201⟩,⟨(R u49 Z2551 49),Z6428,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3680,Z7360,Z3680,Z3680⟩⟩,⟨⟨Z383,(R (R Z4870 u38 38) u102 102),Z383,Z383⟩,⟨(R Z1763 u102 102),Z5400,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6779 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3911,Z7632,Z3911,Z3911⟩⟩,⟨⟨(R u108 Z606 108),(R Z5000 u124 124),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2141,(R (R Z5628 u91 91) u103 103),Z2141,Z2141⟩,⟨(R u63 Z3137 63),(R Z6957 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4175⟩,⟨⟨Z887,(R Z5124 u91 91),Z887,Z887⟩,⟨Z2352,(R (R Z5837 u103 103) u124 124),Z2352,Z2352⟩,⟨Z3394,Z7157,Z3394,Z3394⟩,(R Z4484 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4612 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1048,(R Z5168 u103 103),Z1048,Z1048⟩,⟨(R Z2400 u102 102),(R Z6036 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3488,(R Z7200 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z226 65),Z4780,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1362 u28 28),(R Z5308 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u116 Z2686 116),Z6660,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3759,Z7454,Z3759,Z3759⟩⟩,⟨⟨Z455,Z4906,Z455,Z455⟩,⟨Z1978,(R Z5439 u91 91),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6846,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4038,Z7781,Z4038,Z4038⟩⟩,⟨⟨Z689,Z5047,Z689,Z689⟩,⟨(R u108 Z2175 108),(R Z5683 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u94 Z3210 94),(R Z7037 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z5192 u124 124),Z1095,Z1095⟩,⟨(R (R Z2504 u80 80) u128 128),Z6140,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3547,(R Z7248 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z287,(R Z4800 u91 91),Z287,Z287⟩,⟨(R u94 Z1483 94),(R Z5347 u91 91),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2739 113),Z6732,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3828,(R Z7535 u88 88),Z3828,Z3828⟩⟩,⟨⟨(R Z509 u90 90),(R Z4944 u103 103),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z2050,(R Z5484 u103 103),Z2050,Z2050⟩,⟨Z2977,(R Z6887 u88 88),Z2977,Z2977⟩,Z4098⟩,⟨⟨(R u15 Z728 15),Z5073,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z2269 108),(R (R (R Z5795 u38 38) u102 102) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3253 127),Z7080,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4736,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5219,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u113 Z2535 113),(R Z6220 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3594,(R Z7288 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R Z349 u103 103),(R Z4835 u91 91),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5385 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,(R Z6756 u82 82),Z2781,Z2781⟩,⟨Z3875,Z7588,Z3875,Z3875⟩⟩,⟨⟨Z576,(R Z4984 u91 91),Z576,Z576⟩,⟨Z2112,(R (R Z5590 u91 91) u103 103),Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z6916 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4142⟩,⟨⟨(R u15 Z762 15),Z5096,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2327,(R (R Z5811 u38 38) u102 102),Z2327,Z2327⟩,⟨Z3324,Z7131,Z3324,Z3324⟩,(R (R Z4440 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4759 u38 38) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1208 u32 32),Z5257,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u113 Z2572 113),Z6548,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3686,Z7382,Z3686,Z3686⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4874 u38 38) u102 102) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5406 u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u127 Z2837 127),Z6792,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3982,Z7740,Z3982,Z3982⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5023 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2145,(R Z5639 u91 91),Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z6970,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4184 u124 124)⟩,⟨⟨Z949,(R Z5130 u103 103),Z949,Z949⟩,⟨Z2360,Z5856,Z2360,Z2360⟩,⟨Z3424,Z7169,Z3424,Z3424⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4628 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1074,Z5174,Z1074,Z1074⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6076,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,(R (R Z7206 u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z238 65),Z4784,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z5315,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6696,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3763,(R Z7491 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u26 Z471 26),(R Z4913 u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z2001,(R (R Z5445 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z6852,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4048,Z7796,Z4048,Z4048⟩⟩,⟨⟨(R Z696 u30 30),Z5053,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2182,Z5697,Z2182,Z2182⟩,⟨(R u94 Z3221 94),(R Z7044 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4282 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z5199 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3564,(R Z7255 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R Z297 u102 102),Z4806,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5351 u91 91),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2750,Z6738,Z2750,Z2750⟩,⟨Z3832,(R Z7544 u88 88),Z3832,Z3832⟩⟩,⟨⟨(R u15 Z518 15),(R Z4950 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z5493,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u26 Z2984 26),Z6895,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4112⟩,⟨⟨(R u15 Z734 15),(R Z5080 u103 103),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R Z5799 u38 38) u102 102),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u127 Z3258 127),(R Z7088 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4743 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1185,(R (R (R Z5238 u38 38) u91 91) u102 102),Z1185,Z1185⟩,⟨(R u113 Z2539 113),Z6280,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3620,(R Z7313 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z365,Z4842,Z365,Z365⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5389 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2794,(R Z6763 u82 82),Z2794,Z2794⟩,⟨Z3880,Z7608,Z3880,Z3880⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4989 u91 91) u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z2122,(R (R (R Z5618 u38 38) u91 91) u102 102),Z2122,Z2122⟩,⟨(R (R Z3094 u28 28) u44 44),Z6936,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5101,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2342,(R (R Z5815 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3357,Z7139,Z3357,Z3357⟩,(R Z4454 u91 91)⟩⟩,⟨⟨⟨Z188,Z4763,Z188,Z188⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5280 u38 38) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u49 Z2608 49),Z6588,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3699,(R Z7398 u88 88),Z3699,Z3699⟩⟩,⟨⟨(R u1 Z414 1),(R Z4887 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u36 Z1819 36),Z5412,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2855 u103 103),(R Z6799 u88 88),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨(R Z3998 u91 91),Z7752,(R Z3998 u91 91),(R Z3998 u91 91)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5027 u38 38) u102 102) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2155,(R Z5643 u91 91),Z2155,Z2155⟩,⟨(R u127 Z3163 127),Z6999,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4192⟩,⟨⟨Z970,Z5137,Z970,Z970⟩,⟨Z2375,(R Z5869 u124 124),Z2375,Z2375⟩,⟨Z3437,(R Z7175 u82 82),Z3437,Z3437⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4640 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5179,Z1079,Z1079⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6099,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3525,(R (R Z7211 u82 82) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R Z270 u38 38),(R Z4791 u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1469 u30 30),Z5324,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2706 49),(R Z6714 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3771,(R Z7522 u88 88),Z3771,Z3771⟩⟩,⟨⟨(R u26 Z476 26),Z4918,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u36 Z2036 36),Z5453,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),Z6865,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4064,Z7829,Z4064,Z4064⟩⟩,⟨⟨(R u94 Z705 94),Z5057,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2214 u44 44),Z5704,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3232 63),(R Z7051 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4716 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,(R Z5206 u124 124),Z1130,Z1130⟩,⟨(R u113 Z2527 113),(R Z6172 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,(R Z7264 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z308 15),(R Z4811 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5358,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2768,Z6744,Z2768,Z2768⟩,⟨Z3860,(R Z7550 u88 88),Z3860,Z3860⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4957 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5502,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6902 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4120⟩,⟨⟨(R u79 Z747 79),Z5085,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R Z5803 u38 38) u102 102),(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,⟨(R u63 Z3266 63),(R Z7094 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4748,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R (R Z5245 u91 91) u124 124),Z1192,Z1192⟩,⟨(R u49 Z2547 49),(R Z6372 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,Z7331,Z3639,Z3639⟩⟩,⟨⟨Z372,(R Z4847 u124 124),Z372,Z372⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5396 u103 103),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2803 u102 102),Z6772,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3884,Z7617,Z3884,Z3884⟩⟩,⟨⟨(R u92 Z599 92),Z4995,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z2133,(R (R (R Z5622 u38 38) u91 91) u102 102),Z2133,Z2133⟩,⟨Z3124,(R Z6946 u88 88),Z3124,Z3124⟩,Z4170⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5120 u91 91),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2347,(R Z5828 u103 103),Z2347,Z2347⟩,⟨Z3378,Z7151,Z3378,Z3378⟩,(R Z4468 u91 91)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4767,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u26 Z1296 26),(R (R Z5290 u103 103) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6608,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3708,(R Z7407 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z437 65),Z4893,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1871,Z5416,Z1871,Z1871⟩,⟨Z2883,(R Z6805 u88 88),Z2883,Z2883⟩,⟨(R (R Z4014 u38 38) u102 102),Z7758,(R (R Z4014 u38 38) u102 102),(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5031 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 Z2164 108),(R (R Z5650 u91 91) u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3175,Z7015,Z3175,Z3175⟩,(R (R Z4220 u38 38) u102 102)⟩,⟨⟨Z982,(R (R Z5160 u38 38) u102 102),Z982,Z982⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨Z3454,(R Z7186 u82 82),Z3454,Z3454⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4604 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,(R Z5165 u103 103),Z1025,Z1025⟩,⟨(R Z2396 u102 102),Z6028,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3463,(R Z7193 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4775 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5301 u124 124),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u113 Z2635 113),Z6640,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,Z7444,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z449 65),Z4902,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5436 u91 91),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u116 Z2897 116),Z6841,(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z4032,Z7776,Z4032,Z4032⟩⟩,⟨⟨Z671,Z5041,Z671,Z671⟩,⟨Z2172,(R (R Z5677 u38 38) u102 102),Z2172,Z2172⟩,⟨(R Z3201 u30 30),Z7032,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5187,Z1088,Z1088⟩,⟨Z2478,Z6120,Z2478,Z2478⟩,⟨Z3542,(R Z7220 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z276,Z4796,Z276,Z276⟩,⟨(R u94 Z1480 94),(R (R Z5344 u91 91) u103 103),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2732 113),Z6729,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3817,(R Z7529 u88 88),Z3817,Z3817⟩⟩,⟨⟨(R Z506 u90 90),(R Z4939 u91 91),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u36 Z2047 36),(R (R Z5478 u38 38) u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2961,Z6880,Z2961,Z2961⟩,(R (R Z4086 u38 38) u102 102)⟩,⟨⟨(R Z719 u80 80),Z5066,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u108 Z2224 108),(R (R (R Z5792 u38 38) u102 102) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3239 63),Z7067,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4732 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z5214 u103 103),Z1168,Z1168⟩,⟨(R u113 Z2532 113),(R Z6200 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,(R Z7277 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z334 79),(R Z4832 u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5382 u38 38) u102 102) u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2777 u38 38),(R Z6751 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3868,(R Z7562 u88 88),Z3868,Z3868⟩⟩,⟨⟨(R Z562 u91 91),Z4965,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z2108,Z5507,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6910 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4138 u91 91)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5093 u38 38) u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2318,(R (R Z5808 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3317,Z7105,Z3317,Z3317⟩,(R Z4424 u91 91)⟩⟩,⟨⟨⟨Z141,Z4753,Z141,Z141⟩,⟨(R Z1203 u32 32),Z5252,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6436,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3682,Z7361,Z3682,Z3682⟩⟩,⟨⟨Z386,(R (R Z4871 u38 38) u102 102),Z386,Z386⟩,⟨Z1765,(R Z5401 u124 124),Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6784,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3974,Z7733,Z3974,Z3974⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5001,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z2142,(R (R (R Z5630 u91 91) u103 103) u124 124),Z2142,Z2142⟩,⟨(R u63 Z3139 63),(R Z6958 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4176⟩,⟨⟨Z917,(R (R Z5125 u91 91) u124 124),Z917,Z917⟩,⟨Z2354,Z5849,Z2354,Z2354⟩,⟨Z3395,Z7159,Z3395,Z3395⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5169 u103 103),Z1070,Z1070⟩,⟨Z2401,Z6044,Z2401,Z2401⟩,⟨Z3489,(R Z7201 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z227 65),Z4781,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1363 u28 28),Z5309,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6668,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3760,Z7460,Z3760,Z3760⟩⟩,⟨⟨Z459,(R Z4908 u91 91),Z459,Z459⟩,⟨Z1980,(R Z5440 u91 91),Z1980,Z1980⟩,⟨(R u49 Z2921 49),Z6847,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z4042 u124 124),Z7783,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R Z692 u30 30),Z5050,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u108 Z2176 108),(R (R Z5685 u103 103) u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3211,(R Z7038 u82 82),Z3211,Z3211⟩,Z4268⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5193,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u49 Z2510 49),Z6144,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3550,(R Z7250 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z294,Z4801,Z294,Z294⟩,⟨Z1493,(R Z5348 u91 91),Z1493,Z1493⟩,⟨(R u113 Z2743 113),Z6733,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3829,(R Z7537 u88 88),Z3829,Z3829⟩⟩,⟨⟨(R Z510 u90 90),Z4946,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z2054 u38 38),(R (R Z5486 u103 103) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u26 Z2978 26),Z6888,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4100⟩,⟨⟨(R u15 Z730 15),(R Z5075 u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z2272 108),(R (R Z5796 u38 38) u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3254 127),Z7081,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4738 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5220 u124 124),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u113 Z2536 113),(R Z6228 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3595,(R Z7289 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z353,(R (R Z4836 u91 91) u124 124),Z353,Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5386 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2783,(R Z6757 u82 82),Z2783,Z2783⟩,⟨Z3876,Z7596,Z3876,Z3876⟩⟩,⟨⟨(R Z586 u28 28),(R Z4985 u91 91),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2113,(R Z5592 u91 91),Z2113,Z2113⟩,⟨(R (R Z3068 u91 91) u124 124),Z6925,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,Z4143⟩,⟨⟨(R u15 Z763 15),Z5098,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2331,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2331,Z2331⟩,⟨Z3325,Z7133,Z3325,Z3325⟩,(R Z4444 u91 91)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4760 u103 103),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1235,(R (R (R Z5277 u38 38) u102 102) u103 103),Z1235,Z1235⟩,⟨(R u113 Z2573 113),Z6556,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3688,Z7387,Z3688,Z3688⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4875 u38 38) u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5407,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u127 Z2841 127),(R Z6796 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3984,Z7744,Z3984,Z3984⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5024 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2146,(R Z5640 u91 91),Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z6994,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4186⟩,⟨⟨(R Z965 u91 91),Z5134,(R Z965 u91 91),(R Z965 u91 91)⟩,⟨Z2361,Z5859,Z2361,Z2361⟩,⟨Z3432,Z7172,Z3432,Z3432⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4634 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z5175,Z1075,Z1075⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6080,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,(R (R Z7207 u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z239 65),(R Z4786 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u92 (R (R Z1444 u90 90) u91 91) 92) u124 124),(R (R Z5318 u38 38) u102 102),(R (R u92 (R (R Z1444 u90 90) u91 91) 92) u124 124),(R (R u92 (R (R Z1444 u90 90) u91 91) 92) u124 124)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6697,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3764,(R Z7494 u88 88),Z3764,Z3764⟩⟩,⟨⟨Z472,Z4915,Z472,Z472⟩,⟨Z2002,Z5450,Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z6854,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4052,Z7802,Z4052,Z4052⟩⟩,⟨⟨(R Z697 u30 30),(R Z5054 u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2187,Z5698,Z2187,Z2187⟩,⟨(R u94 Z3222 94),(R Z7046 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1122 94),Z5201,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u49 Z2524 49),Z6165,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R Z7256 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R Z298 u102 102),Z4808,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5354 u38 38) u102 102),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2753,Z6740,Z2753,Z2753⟩,⟨Z3854,(R Z7545 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R u15 Z519 15),Z4951,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5497 u124 124),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2997,Z6897,Z2997,Z2997⟩,(R Z4114 u124 124)⟩,⟨⟨(R u15 Z735 15),Z5081,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R (R Z5800 u38 38) u102 102) u124 124),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u127 Z3260 127),(R Z7089 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4744,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5239 u91 91) u103 103),Z1186,Z1186⟩,⟨(R u113 Z2540 113),Z6336,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3632,(R Z7316 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z366,Z4844,Z366,Z366⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5390 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),Z6769,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3881,Z7611,Z3881,Z3881⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4990 u91 91),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2125,(R (R (R Z5619 u38 38) u91 91) u102 102),Z2125,Z2125⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),Z6937,(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩,(R Z4158 u103 103)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5115 u91 91),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2343,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2343,Z2343⟩,⟨Z3372,Z7144,Z3372,Z3372⟩,(R Z4456 u91 91)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4764,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z5281 u38 38) u102 102),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u49 Z2610 49),Z6599,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3701,(R Z7401 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u1 Z415 1),Z4888,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u36 Z1822 36),(R Z5413 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2859,(R Z6800 u88 88),Z2859,Z2859⟩,⟨(R Z4000 u91 91),Z7753,(R Z4000 u91 91),(R Z4000 u91 91)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5028 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2156,(R Z5647 u91 91),Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z7000,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4201 u91 91)⟩,⟨⟨Z971,(R (R (R Z5157 u38 38) u102 102) u103 103),Z971,Z971⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨Z3445,(R Z7178 u82 82),Z3445,Z3445⟩,(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4644 u103 103) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1080,Z5180,Z1080,Z1080⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3530,(R (R Z7213 u82 82) u88 88),Z3530,Z3530⟩⟩,⟨⟨(R Z271 u38 38),Z4792,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1470 u30 30),(R Z5325 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2707 49),(R Z6717 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3773,(R Z7523 u88 88),Z3773,Z3773⟩⟩,⟨⟨(R u26 Z478 26),(R Z4919 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u36 Z2037 36),(R (R (R Z5473 u38 38) u102 102) u103 103),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),Z6867,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4070 u91 91),Z7832,(R Z4070 u91 91),(R Z4070 u91 91)⟩⟩,⟨⟨Z706,Z5058,Z706,Z706⟩,⟨(R u108 Z2217 108),Z5706,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3233 63),(R Z7052 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,Z5207,Z1135,Z1135⟩,⟨(R u113 Z2528 113),(R Z6176 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3574,(R Z7270 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z309 15),Z4812,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5359,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2771,Z6746,Z2771,Z2771⟩,⟨Z3861,(R Z7551 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u79 Z543 79),Z4960,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2083,Z5503,Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6903 u82 82) u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z4124⟩,⟨⟨(R u79 Z748 79),(R Z5086 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2295,(R (R Z5804 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3267 63),Z7097,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4749 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R Z5246 u91 91),Z1194,Z1194⟩,⟨(R u49 Z2548 49),(R Z6380 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,Z7353,Z3641,Z3641⟩⟩,⟨⟨Z375,Z4848,Z375,Z375⟩,⟨(R (R Z1760 u100 100) u102 102),Z5397,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2804 u102 102),Z6775,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3885,Z7622,Z3885,Z3885⟩⟩,⟨⟨(R u108 Z600 108),Z4996,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z2134,(R (R (R (R Z5623 u38 38) u91 91) u102 102) u124 124),Z2134,Z2134⟩,⟨(R u63 Z3125 63),(R Z6949 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4172⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5121 u91 91),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2348,(R Z5831 u103 103),Z2348,Z2348⟩,⟨Z3380,Z7152,Z3380,Z3380⟩,(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,Z4768,Z194,Z194⟩,⟨(R u26 Z1297 26),(R Z5291 u103 103),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6616,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3716,(R Z7409 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z440 65),Z4897,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1886,(R Z5417 u124 124),Z1886,Z1886⟩,⟨(R Z2884 u52 52),Z6808,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨(R (R Z4016 u38 38) u102 102),Z7764,(R (R Z4016 u38 38) u102 102),(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5032 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 Z2165 108),(R Z5651 u91 91),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3177,Z7016,Z3177,Z3177⟩,(R Z4224 u103 103)⟩,⟨⟨(R u92 Z1004 92),(R (R Z5161 u38 38) u102 102),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2386,(R Z5964 u82 82),Z2386,Z2386⟩,⟨Z3455,(R Z7187 u82 82),Z3455,Z3455⟩,(R (R (R Z4590 u38 38) u102 102) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4608 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5166 u103 103),Z1044,Z1044⟩,⟨(R Z2398 u102 102),Z6031,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3465,(R Z7195 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z221 65),(R Z4776 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z5302,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u113 Z2636 113),Z6648,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3756,Z7446,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z450 65),(R Z4903 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5437 u91 91),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6842,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z4034,Z7778,Z4034,Z4034⟩⟩,⟨⟨Z680,(R Z5045 u124 124),Z680,Z680⟩,⟨(R u108 Z2173 108),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3203 u30 30),Z7033,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4262 u91 91)⟩⟩,⟨⟨⟨Z35,Z4680,Z35,Z35⟩,⟨Z1089,Z5189,Z1089,Z1089⟩,⟨(R Z2479 u44 44),Z6132,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3545,(R Z7225 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z284,(R Z4797 u124 124),Z284,Z284⟩,⟨(R u94 Z1481 94),(R Z5345 u91 91),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2733 113),Z6730,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3826,(R Z7530 u88 88),Z3826,Z3826⟩⟩,⟨⟨Z507,Z4940,Z507,Z507⟩,⟨(R u36 Z2048 36),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2965,Z6883,Z2965,Z2965⟩,(R (R Z4088 u38 38) u102 102)⟩,⟨⟨(R u15 Z726 15),(R Z5071 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z2225 108),(R (R (R Z5793 u38 38) u102 102) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3242 63),(R Z7068 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,Z5215,Z1171,Z1171⟩,⟨(R u113 Z2533 113),(R Z6204 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,(R Z7279 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z340 79),(R Z4833 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5383 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2778 u38 38),(R Z6754 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3873,(R Z7563 u88 88),Z3873,Z3873⟩⟩,⟨⟨Z565,(R (R (R Z4982 u38 38) u91 91) u102 102),Z565,Z565⟩,⟨Z2109,(R Z5508 u124 124),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6913 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4140 u91 91)⟩,⟨⟨(R u15 Z759 15),(R Z5094 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2319,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2319,Z2319⟩,⟨Z3321,Z7106,Z3321,Z3321⟩,(R (R (R Z4434 u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z4755 u91 91),Z146,Z146⟩,⟨(R Z1204 u32 32),Z5254,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6447,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3683,Z7368,Z3683,Z3683⟩⟩,⟨⟨Z392,(R (R Z4872 u38 38) u102 102),Z392,Z392⟩,⟨(R u36 Z1770 36),Z5402,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),Z6786,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3978,Z7735,Z3978,Z3978⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R (R (R Z5021 u38 38) u102 102) u103 103),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z2143,(R (R Z5631 u91 91) u103 103),Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z6964,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4178⟩,⟨⟨Z922,(R Z5126 u91 91),Z922,Z922⟩,⟨Z2355,(R Z5850 u124 124),Z2355,Z2355⟩,⟨Z3397,Z7162,Z3397,Z3397⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4618 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1071,(R (R Z5170 u103 103) u124 124),Z1071,Z1071⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3491,(R (R Z7202 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z232 65),(R Z4782 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1364 u28 28),(R Z5312 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6671,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3761,Z7472,Z3761,Z3761⟩⟩,⟨⟨(R u26 Z462 26),Z4909,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1989,(R (R Z5441 u91 91) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2926 49),Z6848,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨(R Z4044 u124 124),Z7792,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨(R Z694 u30 30),Z5051,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 Z2177 108),Z5690,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u94 Z3212 94),(R (R Z7039 u82 82) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R (R Z4278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4700,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1110 94),(R Z5195 u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3551,(R Z7251 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4804 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1499 u95 95),(R Z5349 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2744 113),(R Z6734 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3830,(R Z7538 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z511 u90 90),Z4948,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z2076,(R Z5487 u103 103),Z2076,Z2076⟩,⟨(R u26 Z2981 26),Z6891,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4104⟩,⟨⟨(R u15 Z731 15),Z5076,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z2275 108),(R (R Z5797 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3255 127),(R Z7082 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5221,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u113 Z2537 113),(R Z6231 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R Z7292 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z356,(R Z4837 u91 91),Z356,Z356⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5387 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2790,(R Z6760 u82 82),Z2790,Z2790⟩,⟨Z3878,Z7601,Z3878,Z3878⟩⟩,⟨⟨(R Z587 u44 44),(R Z4987 u91 91),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2115,(R Z5593 u91 91),Z2115,Z2115⟩,⟨(R (R Z3092 u44 44) u52 52),Z6928,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,Z4144⟩,⟨⟨(R u15 Z765 15),Z5099,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2338,(R (R Z5813 u38 38) u102 102),Z2338,Z2338⟩,⟨Z3328,Z7135,Z3328,Z3328⟩,(R Z4448 u91 91)⟩⟩,⟨⟨⟨Z162,Z4761,Z162,Z162⟩,⟨(R u26 Z1236 26),(R (R Z5278 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2575 113),Z6567,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3690,Z7393,Z3690,Z3690⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4881 u103 103) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5410 u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u127 Z2847 127),(R Z6797 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3986,Z7747,Z3986,Z3986⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5025 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2153,(R (R Z5641 u91 91) u124 124),Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z6995,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4188⟩,⟨⟨Z966,Z5135,Z966,Z966⟩,⟨Z2364,(R Z5862 u124 124),Z2364,Z2364⟩,⟨Z3433,(R Z7173 u82 82),Z3433,Z3433⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4636 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5176 u124 124),Z1076,Z1076⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,(R (R Z7208 u82 82) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z247,Z4787,Z247,Z247⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6700,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3767,(R Z7499 u88 88),Z3767,Z3767⟩⟩,⟨⟨(R u26 Z473 26),Z4916,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z2030,Z5451,Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6855,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4058,Z7814,Z4058,Z4058⟩⟩,⟨⟨(R u94 Z703 94),Z5055,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2189,(R Z5700 u124 124),Z2189,Z2189⟩,⟨(R u94 Z3223 94),(R Z7047 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5204,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u113 Z2525 113),Z6167,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3569,(R Z7258 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R Z299 u102 102),Z4809,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u94 Z1536 94),Z5356,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2755,Z6741,Z2755,Z2755⟩,⟨Z3858,(R Z7546 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u15 Z531 15),(R Z4953 u91 91),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z2080 u102 102) u103 103),Z5498,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z3008,Z6899,Z3008,Z3008⟩,(R Z4116 u124 124)⟩,⟨⟨(R u15 Z737 15),Z5082,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R Z5801 u38 38) u102 102),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7091 u88 88),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1188,(R Z5240 u91 91),Z1188,Z1188⟩,⟨Z2541,Z6344,Z2541,Z2541⟩,⟨Z3635,(R Z7319 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z369,Z4845,Z369,Z369⟩,⟨Z1712,(R Z5393 u103 103),Z1712,Z1712⟩,⟨Z2801,Z6770,Z2801,Z2801⟩,⟨Z3882,Z7614,Z3882,Z3882⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4993 u38 38) u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z2130,(R (R (R Z5620 u38 38) u91 91) u102 102),Z2130,Z2130⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),Z6939,(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5118 u38 38) u91 91) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2344,(R Z5818 u103 103),Z2344,Z2344⟩,⟨Z3373,Z7146,Z3373,Z3373⟩,(R Z4460 u91 91)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4765,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R (R Z5283 u38 38) u102 102) u124 124),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6600,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3703,(R Z7402 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z426 1),Z4891,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1825 36),Z5414,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2875,(R Z6802 u88 88),Z2875,Z2875⟩,⟨Z4002,Z7755,Z4002,Z4002⟩⟩,⟨⟨(R u79 Z647 79),(R Z5029 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2159 u44 44),(R (R Z5648 u91 91) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3165 127),Z7002,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4203 u91 91)⟩,⟨⟨Z973,(R (R Z5158 u38 38) u102 102),Z973,Z973⟩,⟨Z2380,(R Z5872 u124 124),Z2380,Z2380⟩,⟨Z3451,(R Z7181 u82 82),Z3451,Z3451⟩,(R Z4508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4648 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5182,Z1082,Z1082⟩,⟨(R Z2475 u44 44),(R Z6104 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3536,(R (R Z7214 u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z272 u38 38),Z4793,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1471 u30 30),Z5326,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3774,(R Z7524 u88 88),Z3774,Z3774⟩⟩,⟨⟨Z492,Z4920,Z492,Z492⟩,⟨Z2038,(R (R Z5474 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z6868,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4072 u91 91),Z7839,(R Z4072 u91 91),(R Z4072 u91 91)⟩⟩,⟨⟨(R u94 Z714 94),(R Z5060 u91 91),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u108 Z2218 108),(R Z5707 u124 124),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3235 63),Z7055,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4297⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4720,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1153,(R Z5209 u91 91),Z1153,Z1153⟩,⟨(R u113 Z2529 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,(R Z7271 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z320 15),(R Z4826 u91 91),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5360,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R Z2774 u38 38),Z6747,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3863,(R Z7553 u88 88),Z3863,Z3863⟩⟩,⟨⟨(R u79 Z545 79),Z4962,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2084,(R Z5504 u124 124),Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6904 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4126⟩,⟨⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2300,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2300,Z2300⟩,⟨(R u63 Z3269 63),Z7098,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,(R (R Z5249 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u49 Z2549 49),(R Z6388 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,Z7356,Z3661,Z3661⟩⟩,⟨⟨Z377,(R (R (R Z4868 u38 38) u102 102) u103 103),Z377,Z377⟩,⟨(R (R Z1761 u100 100) u102 102),Z5398,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2805 u102 102),Z6777,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3886,Z7628,Z3886,Z3886⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4998,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z2135,(R (R (R Z5624 u38 38) u91 91) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z6952 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4173⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5122 u91 91),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2349,(R (R Z5833 u103 103) u124 124),Z2349,Z2349⟩,⟨Z3392,Z7154,Z3392,Z3392⟩,(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4769,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1298 26),Z5294,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2632 113),Z6624,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3719,(R Z7410 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z441 65),(R Z4899 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1894 u38 38),(R Z5431 u91 91),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2886 116),Z6817,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨(R Z4018 u103 103),Z7765,(R Z4018 u103 103),(R Z4018 u103 103)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5033 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 Z2166 108),(R (R Z5652 u91 91) u124 124),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3185,Z7020,Z3185,Z3185⟩,Z4236⟩,⟨⟨(R u116 (R u92 Z1005 92) 116),(R (R Z5162 u38 38) u102 102),(R u116 (R u92 Z1005 92) 116),(R u116 (R u92 Z1005 92) 116)⟩,⟨Z2387,Z6016,Z2387,Z2387⟩,⟨Z3456,(R (R Z7188 u82 82) u88 88),Z3456,Z3456⟩,(R (R (R Z4592 u38 38) u102 102) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25055 ok25055)
