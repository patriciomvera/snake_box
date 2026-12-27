import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s33726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 7969732104954111623176) (lf 57349)) (node (lf 270361) (lf 1116994973108994106) (lf 1062947375842623538) (lf 270361)) (node (lf 57730333745221) (lf 1080949679992438812) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1117002666804363336) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174032212100) (lf 3342673) (lf 7453232280287582666764) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 1135026965952036954) (lf 1062968266563846232) (lf 1053937981793255562)) (node (lf 647241) (lf 1116992771199516716) (lf 647241) (lf 647241)) (node (lf 7584210991) (lf 860277697908342792) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 107212047581200) (lf 8117369114535909539860) (lf 10035172900632860393480)) (node (lf 12148170917) (lf 8855337954478412857360) (lf 12148170917) (lf 12148170917)) (node (lf 135804116164807) (lf 1135002771931168814) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 909832139095752740) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644179) (lf 963877533110681628) (lf 1098968476817063972) (lf 3959644179)) (node (lf 16980123805) (lf 900819985864507416) (lf 16980123805) (lf 16980123805)) (node (lf 51133398229021) (lf 9150503894947532996662) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224653533) (lf 1004418178912763974) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335431) (lf 3326245) (lf 8707628889501600137224) (lf 1335431)) (node (lf 1351717) (lf 1135014321366990912) (lf 1062958370958917700) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 864776895597117468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 1135019264605536332) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3408225) (lf 76972793823244) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1116971880478343184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 981894675969933356) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 1004423672310235144) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 981874338628845584) (lf 8117477200926966628372) (lf 14161191059)) (node (lf 135801968418967) (lf 9298140877041540218896) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385289) (lf 7896071253637961613364) (lf 5973385289) (lf 5973385289)) (node (lf 8121131113) (lf 860285396503117862) (lf 8121131113) (lf 8121131113))) (node (node (lf 18143888187405) (lf 878300895061114926) (lf 9002983975657512042532) (lf 18143888187405)) (node (lf 1564847) (lf 918839882200645656) (lf 1564847) (lf 1564847)) (node (lf 138553297944780) (lf 7527172404258653405242) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056431) (lf 1099000918181838922) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 972852293282758664) (lf 4630683653)) (node (lf 56628540137479) (lf 1080976073842098252) (lf 1098997064119550020) (lf 56628540137479)) (node (lf 42336231399437) (lf 9298077833243826683932) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1080981565829988430) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 3244397) (lf 9002983962463372509196) (lf 42334217707533)) (node (lf 16107552912) (lf 918813493921415184) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369477) (lf 117653516222508) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 972882532268441612) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 107214597963800) (lf 6272640672762163413028) (lf 83418980732527781374738436)) (node (lf 8120623129) (lf 98959536521240) (lf 8120623129) (lf 8120623129)) (node (lf 67626206978131) (lf 1080962874132250676) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 891817740988891178) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 98966985883700) (lf 891803992664358950) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 112155823800344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843811) (lf 8855337980866691924032) (lf 843811) (lf 843811)) (node (lf 8658034753) (lf 1062972122370768988) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 9002677717688710758412) (lf 10134560903)) (node (lf 303113) (lf 138551552344142) (lf 7969939306820854759498) (lf 303113)) (node (lf 130305886871693) (lf 819754091852234796) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824868412175078228012) (lf 9298276023513268551766) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918820095555379332) (lf 3449251) (lf 6567788569145960087572) (lf 918820095555379332)) (node (lf 6863008549520194945170) (lf 9150395787665754980368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995510293) (lf 7084369475098456277038) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320629) (lf 972882532805312532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 131954482479128) (lf 8117333094534983532580) (lf 12282159251)) (node (lf 12550824091) (lf 963865983540641816) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855771) (lf 8855274924974350483510) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 1004423675128807474) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269911) (lf 107214598209590) (lf 945849385739649066) (lf 1269911)) (node (lf 8486466154191170060422) (lf 138546787287064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1116998268757901376) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 630578721601978376) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3490077) (lf 9002749773083725561864) (lf 90119)) (node (lf 12953329821) (lf 900827140743299136) (lf 9002956961756329164850) (lf 12953329821)) (node (lf 7047028745) (lf 9150368772665060474908) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 1080973869248577608) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960827576454) (lf 3293523) (lf 7305676342096147333132) (lf 109960827576454)) (node (lf 59926403964965) (lf 1135043458626453624) (lf 1098999263142936668) (lf 59926403964965)) (node (lf 7583948817) (lf 900825483422728236) (lf 7583948817) (lf 7583948817)) (node (lf 16175194343) (lf 1004396184519131144) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 891794094777991188) (lf 9731940489)) (node (lf 134702322573477) (lf 918813494458548240) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 7379517383576880857140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 972882533879054372) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 891802893152731172) (lf 10537361555)) (node (lf 1135012671697354908) (lf 963870381587218456) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6241820701) (lf 1116992771199713334) (lf 6241820701) (lf 6241820701)) (node (lf 16980549853) (lf 108864469794886) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597579) (lf 3375405) (lf 891787497708224520) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 963880277192015907) (lf 990902974870536260) (lf 88255274414894044026257412)) (node (lf 1053962173263995074) (lf 9150449837458353291292) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584161865) (lf 1117004865827668044) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 3514795) (lf 891789699013197836) (lf 11476787339)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 112155421147180) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 1062972116733624328) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 945837292588253204) (lf 14161240211)) (node (lf 1107989974220161174) (lf 783712100156669976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 900818886755680308) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 1004411579695415334) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164982626875818004) (lf 878307492130979886) (lf 1062939679261524004) (lf 10478164982626875818004)) (node (lf 2105537) (lf 981890277923356696) (lf 2105537) (lf 2105537)) (node (lf 1135028616763637916) (lf 918836584202731578) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023647) (lf 122609640210514) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 9003001974662858768392) (lf 11074084997)) (node (lf 127005875298439) (lf 5637783587) (lf 129749620686916) (lf 127005875298439)) (node (lf 6241755205) (lf 1080949679992717340) (lf 6241755205) (lf 6241755205)) (node (lf 16846250187) (lf 1135043453861691470) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 1098955282677825548) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1116971880478507024) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 138546787287084) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 1062972117002059788) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 107215269134360) (lf 7453232293481722200100) (lf 83418980840616371656237060)) (node (lf 434201) (lf 109955994976280) (lf 434201) (lf 434201)) (node (lf 50033349713947) (lf 1080962874132299828) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 1004421475568648234) (lf 16980599027) (lf 16980599027))) (node (node (lf 270363) (lf 981891933230809140) (lf 972868785957175334) (lf 270363)) (node (lf 1630279) (lf 1117004865827602456) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 918839882737614912) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 134153237332072) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 738667309266403340) (lf 13355835527)) (node (lf 1333122666856742920) (lf 119859854393428) (lf 8707854105766852788298) (lf 1333122666856742920)) (node (lf 129756131049612) (lf 98961684070444) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104396091621) (lf 122605479125012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154239495) (lf 3391869) (lf 8117315071340380995604) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 837748701165731856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 837765193840148526) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205941) (lf 1062972117538930708) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 107212853051420) (lf 801730898189238308) (lf 14429905047)) (node (lf 16845856923) (lf 837768490630152216) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 864791189650931766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1099000916571226162) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 1080971125167358006) (lf 1098971775351947306) (lf 1237135)) (node (lf 48933166964805) (lf 1135024762163740696) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 9150666030031676768320) (lf 7315726437) (lf 7315726437)) (node (lf 3457291) (lf 666607516205088776) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8117315064743311228936) (lf 77978150488493595035746308)) (node (lf 303139) (lf 107215269249088) (lf 9003001997752602951730) (lf 303139)) (node (lf 13490503816) (lf 9150395794262824747036) (lf 13490503816) (lf 13490503816)) (node (lf 7449927719) (lf 8855401035659521736776) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3539287) (lf 9002776796880513089548) (lf 2885787659)) (node (lf 1351139264859291684) (lf 819734300642705424) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 925773) (lf 981890277923356716) (lf 925773) (lf 925773)) (node (lf 1080995317913796782) (lf 122604673859592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 900799095143424016) (lf 81370840334356) (lf 1204243)) (node (lf 16443154581) (lf 981863889644404752) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 7896026217641687826484) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 105014367158308) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 100066497314860) (lf 7969939285930133831716) (lf 12550627475)) (node (lf 1564735) (lf 1135007169977434136) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1116992771199762486) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3522861) (lf 74773770567688) (lf 1089541)) (node (lf 1026919682161262724) (lf 1117002671837872200) (lf 972892974139195460) (lf 1026919682161262724)) (node (lf 1053962173196812426) (lf 900805693018800156) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 9298140910026889052236) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3260771) (lf 8707773006888699510796) (lf 13624500363)) (node (lf 131403384938639) (lf 8043483056850111528976) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 1080976068271767596) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 1004392886252634124) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496403) (lf 107212852920344) (lf 972858890352525332) (lf 15944596496403)) (node (lf 450613) (lf 864776894657298456) (lf 450613) (lf 450613)) (node (lf 136354006221000) (lf 918833285667848244) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754200477940) (lf 1004423674323501094) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537361557) (lf 963877534318641198) (lf 765703203097755686) (lf 10537361557)) (node (lf 614467) (lf 918844280247222296) (lf 614467) (lf 614467)) (node (lf 1056861) (lf 1080966172667183162) (lf 1056861) (lf 1056861)) (node (lf 1827007) (lf 1004423677678944344) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1105927) (lf 3375425) (lf 6051198665889813790732) (lf 1105927)) (node (lf 1035927981061849222) (lf 119857706909774) (lf 9002920943954426413126) (lf 1035927981061849222)) (node (lf 6241755149) (lf 1116978477548601372) (lf 6241755149) (lf 6241755149)) (node (lf 1941613) (lf 1135024762163740756) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 3482023) (lf 6567779561946705330196) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 7084360451406527102992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1135026961187029036) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 860278798225293332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966046916740) (lf 10939383832) (lf 747687705076613156) (lf 98966046916740)) (node (lf 991297) (lf 117653515894808) (lf 991297) (lf 991297)) (node (lf 121510733439179) (lf 8855419039062914973748) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1099000916034355242) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 1135014320561684532) (lf 1062940778773151782) (lf 221199)) (node (lf 98531217821735768226848834) (lf 119852807864344) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 105558754050112) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 6051162634893771505672) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7969732107153134878732) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 136352529055828) (lf 8117540285406610391122) (lf 32438747488267)) (node (lf 5302214727) (lf 1135006070465789996) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007368016167116) (lf 122608834625599) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956871) (lf 3539325) (lf 6567806583544469602324) (lf 9731956871)) (node (lf 7852171315) (lf 7527136352371890192400) (lf 7852171315) (lf 7852171315)) (node (lf 12618104419557713788950) (lf 900815588220796974) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135043461982863540) (lf 860280998322323492) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1677893641) (lf 878307490923020316) (lf 9002812838871671652388) (lf 1677893641)) (node (lf 12953542837) (lf 98961281417240) (lf 12953542837) (lf 12953542837)) (node (lf 6241869909) (lf 9298023804341949300790) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025498824900700) (lf 122610042732612) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1826959) (lf 878307492936286266) (lf 972870984980430890) (lf 1826959)) (node (lf 7047028807) (lf 1117024657037197336) (lf 7047028807) (lf 7047028807)) (node (lf 7852630117) (lf 8043699260418551283784) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 666607518621007880) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 765686708007419912) (lf 1335429)) (node (lf 1351843) (lf 981891934036115520) (lf 945864778902454340) (lf 1351843)) (node (lf 1663051) (lf 9150404801462079504412) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 112155823816780) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3490139) (lf 909804095509397516) (lf 2885902347)) (node (lf 25841409253391) (lf 79170474541072) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583899665) (lf 918844280247222316) (lf 7583899665) (lf 7583899665)) (node (lf 70926084186217) (lf 1004413776705437704) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570453523) (lf 107212048023568) (lf 7969885233938512265236) (lf 5570453523)) (node (lf 3691405351) (lf 981863889644453904) (lf 3691405351) (lf 3691405351)) (node (lf 8120901719) (lf 7379562419573154644020) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 1098983323445657636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698373275) (lf 112163272884268) (lf 9002956954059747770404) (lf 14698373275)) (node (lf 516143) (lf 963872580610506776) (lf 516143) (lf 516143)) (node (lf 139103053766861) (lf 9298276005921082507318) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105583) (lf 111063493050442) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 891787499989942280) (lf 1409392645)) (node (lf 3154436103) (lf 112163272949836) (lf 1098993765584617540) (lf 3154436103)) (node (lf 7315497035) (lf 918820091528314908) (lf 7315497035) (lf 7315497035)) (node (lf 8255266891) (lf 119852807913550) (lf 8255266891) (lf 8255266891))) (node (node (lf 24740957888523) (lf 3211625) (lf 8707809035685718540300) (lf 24740957888523)) (node (lf 16174669969) (lf 810727101253910544) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 119852807864364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 122604942295052) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 107214061027352) (lf 9003001981259928535060) (lf 46730922074117)) (node (lf 4362526745) (lf 1080949679992307736) (lf 4362526745) (lf 4362526745)) (node (lf 136354006221000) (lf 9298077846437966217268) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754200461528) (lf 1062972118746890278) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10805813397) (lf 1135014320159031342) (lf 972868784883269670) (lf 10805813397)) (node (lf 1728707) (lf 1080973869248479256) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 9298239979323086733370) (lf 942181) (lf 942181)) (node (lf 1056893) (lf 1062972122102333528) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 7748299120674179547148) (lf 4764852231)) (node (lf 7046750245) (lf 131954482479182) (lf 8707854103567829532742) (lf 7046750245)) (node (lf 59928551661581) (lf 9150666010240467468316) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1117024657037197396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702640716170477700) (lf 3277173) (lf 8117306064141126238228) (lf 702640716170477700)) (node (lf 100617462112403) (lf 810727103401459728) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610181) (lf 6715425586424339398702) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 122605479165972) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1677910023) (lf 117658683621400) (lf 765702101170208804) (lf 1677910023)) (node (lf 67623924949035) (lf 138546786959384) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733373595) (lf 9298239976024551850036) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 1004413779524010034) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 878307492667850806) (lf 801734199140040746) (lf 1319063)) (node (lf 118210990497927) (lf 117653516222488) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 1135012667535769664) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 630578719186059272) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899151881) (lf 3178833) (lf 9002749775282748817420) (lf 4899151881)) (node (lf 129205167055019) (lf 1135024766928781398) (lf 9003002015344788996178) (lf 129205167055019)) (node (lf 5302181903) (lf 100060793061420) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413930598604) (lf 860264503768612872) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783705509597364358) (lf 3441023) (lf 9002776801278559600660) (lf 783705509597364358)) (node (lf 3557072917) (lf 7527172381168909221904) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 95663149400110) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 105014366863396) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 89620667285532) (lf 972867685371641892) (lf 84628054144109948558278664)) (node (lf 16980074677) (lf 1080962874132037656) (lf 16980074677) (lf 16980074677)) (node (lf 51133398294605) (lf 9150485880549023481910) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180253) (lf 129757338239044) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346525) (lf 107214866595898) (lf 9003001993354556440618) (lf 4362346525)) (node (lf 57729259986953) (lf 900805692213264412) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 109956800561224) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 6272631650169745866760) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 8117306057544056471560) (lf 90117)) (node (lf 270353) (lf 1116999922454822970) (lf 1098976173398458418) (lf 270353)) (node (lf 48933166948361) (lf 1134992876326191132) (lf 48933166948361) (lf 48933166948361)) (node (lf 134156258156708) (lf 1135017065582280776) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 900799099506311300) (lf 3162451) (lf 747674510937079820) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 1117024657037197347) (lf 1098997064119681112) (lf 1053944578863022218)) (node (lf 5302198289) (lf 1135007169977434156) (lf 5302198289) (lf 5302198289)) (node (lf 7449960527) (lf 1004392885984198664) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 878287698908119056) (lf 801722104512135188) (lf 9731956877)) (node (lf 12148170901) (lf 9150485859658302554128) (lf 12148170901) (lf 12148170901)) (node (lf 118211661586583) (lf 9150666020136072118318) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1004413778584485924) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 981874339434151964) (lf 7453376408669798318116) (lf 3959644171)) (node (lf 16980025501) (lf 918834384642424856) (lf 16980025501) (lf 16980025501)) (node (lf 68725718605853) (lf 9298077847537477845046) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050861) (lf 972886383981690950) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1597575) (lf 3162407) (lf 7969795155348894924808) (lf 1597575)) (node (lf 3557138469) (lf 109964249645128) (lf 1098987168514752580) (lf 3557138469)) (node (lf 99740291179273090748661770) (lf 864776895999770652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161895) (lf 963882476215369804) (lf 7584161895) (lf 7584161895))) (node (node (lf 10403029131) (lf 3440993) (lf 1062926485121695756) (lf 10403029131)) (node (lf 11745452199) (lf 1134986279256260624) (lf 11745452199) (lf 11745452199)) (node (lf 63227757764691) (lf 1080973869248479276) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194349) (lf 105012488110088) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 981891930814890000) (lf 9002920916466635718676) (lf 12013723795)) (node (lf 135801968320663) (lf 9150666003643397701648) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 8855301945472603127860) (lf 8120901717) (lf 8120901717)) (node (lf 8121131097) (lf 1004400584578973734) (lf 8121131097) (lf 8121131097))) (node (node (lf 51129237020685) (lf 819750800632234030) (lf 990882084955062308) (lf 51129237020685)) (node (lf 1581121) (lf 105558351282200) (lf 1581121) (lf 1581121)) (node (lf 121510666272924) (lf 900822185290563642) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056415) (lf 972892981051457618) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 8707836055084459556872) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1117004870861127756) (lf 120953259130948) (lf 88859811120685952352403462)) (node (lf 59929625469003) (lf 85767544750108) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 1135026961187029070) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888517) (lf 3260781) (lf 990868890815528972) (lf 24740957888517)) (node (lf 131954281660560) (lf 79170072051728) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610195) (lf 119852807913516) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 1004423672578670604) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371656237074) (lf 102265520603160) (lf 6567788577942053109796) (lf 83418980840616371656237074)) (node (lf 532533) (lf 100059182366744) (lf 532533) (lf 532533)) (node (lf 51133398278171) (lf 1116991671688085556) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255332443) (lf 1004413778987139114) (lf 8255332443) (lf 8255332443))) (node (node (lf 14832345237) (lf 107214463942708) (lf 8707755006783841157158) (lf 14832345237)) (node (lf 97926681079912863791333380) (lf 963882476215304216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 9150485886046581620800) (lf 942187) (lf 942187)) (node (lf 1056881) (lf 1099000919389798492) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 6125057699778824273932) (lf 11208302727)) (node (lf 860197) (lf 117660831105108) (lf 8117513259410799607882) (lf 860197)) (node (lf 130306960629901) (lf 864790088797028396) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 9150666044325327929434) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3187075) (lf 747678906567671828) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 7084369458605781860368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045589) (lf 7527091332868290822190) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576181) (lf 1004421474092253204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642899) (lf 136350381572120) (lf 765702103586127908) (lf 14429642899)) (node (lf 16845856947) (lf 1080959575597105176) (lf 16845856947) (lf 16845856947)) (node (lf 138003407790235) (lf 7379562420672666271798) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 122607492726834) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269903) (lf 963870386754863158) (lf 972870983906525226) (lf 1269903)) (node (lf 1035945575395639430) (lf 981902372551442456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1135012667535818816) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8707493781512778776584) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 6272640657369000624136) (lf 155655)) (node (lf 12953329809) (lf 918839888039215168) (lf 972875383026942002) (lf 12953329809)) (node (lf 57730333745161) (lf 7527082315773431414812) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1117002666804412488) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960827576452) (lf 3408215) (lf 7969759128750899150860) (lf 109960827576452)) (node (lf 59926403964941) (lf 702640708586242064) (lf 9003074078436385194076) (lf 59926403964941)) (node (lf 630857) (lf 918839882200645676) (lf 630857) (lf 630857)) (node (lf 16175194287) (lf 860285394489851912) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 837759150552727568) (lf 945837291111743508) (lf 10805715085)) (node (lf 134702322573461) (lf 8855355968876922372112) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 7527091336166825705524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1004421475165995044) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 8707755005684329529380) (lf 10537361547)) (node (lf 138551351525532) (lf 981884780365135896) (lf 138551351525532) (lf 138551351525532)) (node (lf 8389369933) (lf 1135007169977630774) (lf 8389369933) (lf 8389369933)) (node (lf 16980484317) (lf 122608834904134) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3391789) (lf 945830694041976840) (lf 1335443)) (node (lf 98967120789636) (lf 1080973872671359048) (lf 111057654333508) (lf 98967120789636)) (node (lf 981896882577490058) (lf 9298023790048298139676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121032777) (lf 1135019264605585484) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624270987) (lf 3539297) (lf 8707754992490189996044) (lf 13624270987)) (node (lf 16040452263) (lf 7526974222785304559632) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 112155823800364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 1099000913752653832) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 8707809040083765051412) (lf 14161436819)) (node (lf 1107989974220062870) (lf 810733698323546136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 8855337974269622157364) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 1004413778718703654) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164982626875817996) (lf 918841538044854318) (lf 1098968476817358884) (lf 10478164982626875817996)) (node (lf 1597507) (lf 1080969471201902616) (lf 1597507) (lf 1597507)) (node (lf 138553297830044) (lf 9298077849736501100602) (lf 138553297830044) (lf 138553297830044)) (node (lf 2023615) (lf 1062972121699680338) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 1062924286098735112) (lf 10000375941)) (node (lf 819750800901554310) (lf 10939433038) (lf 134148204068932) (lf 819750800901554310)) (node (lf 7315497029) (lf 963856087936303132) (lf 7315497029) (lf 7315497029)) (node (lf 16846250155) (lf 981902372551442516) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 9003074034455920082956) (lf 81000834017453136196747268)) (node (lf 32439150206995) (lf 1134986279256424464) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995624981) (lf 1080981565829988396) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415253) (lf 1099000914021089292) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 109964249595928) (lf 7748380198661611896868) (lf 810733704834072708)) (node (lf 991285) (lf 112155286667288) (lf 991285) (lf 991285)) (node (lf 12765561280206010400794) (lf 1116991671688134708) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599019) (lf 1004423674591936554) (lf 16980599019) (lf 16980599019))) (node (node (lf 270359) (lf 1080962877555081268) (lf 9002983976757023670310) (lf 270359)) (node (lf 56630687948871) (lf 1135019264605519896) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925349) (lf 8855355995265201438784) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 134155384815720) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 7305649320498383061004) (lf 11208417415)) (node (lf 1400875) (lf 131948912214051) (lf 9003002010946742485066) (lf 1400875)) (node (lf 1062970472097464460) (lf 981883680853491756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 122606552866852) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301723143) (lf 3416479) (lf 747678908983590932) (lf 5301723143)) (node (lf 1482805) (lf 8855274904083629555728) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 864786791604420654) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 1099000914557960212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 878297595318222876) (lf 8117369123332002562084) (lf 963870385950048390)) (node (lf 102816351084699) (lf 864790088797028376) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 8043645207327418089526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 122608834625604) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1564823) (lf 1116999922186387510) (lf 891806191687614506) (lf 1564823)) (node (lf 57729259987013) (lf 1080983764853276696) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 918844280381472840) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 7748299118475156291592) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 747672311913824264) (lf 1106053)) (node (lf 319523) (lf 107215269298240) (lf 1062947375842918450) (lf 319523)) (node (lf 118760746303624) (lf 7084369465202851627036) (lf 118760746303624) (lf 118760746303624)) (node (lf 6912794663) (lf 9150548940839411433544) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3277145) (lf 801717706465624076) (lf 5033271307)) (node (lf 1351139264859291660) (lf 864770297587499024) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 630801) (lf 1080969471201902636) (lf 630801) (lf 630801)) (node (lf 1974385) (lf 891817738707189768) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 918823943845543952) (lf 1062930883168206868) (lf 1812111379)) (node (lf 134702322458773) (lf 1080943082922950672) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 8855256909476329340980) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 122606553202724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 107215269134380) (lf 8117513238520078680100) (lf 14698111123)) (node (lf 532543) (lf 864793387331960856) (lf 532543) (lf 532543)) (node (lf 51132995575837) (lf 1135007169977679926) (lf 51132995575837) (lf 51132995575837)) (node (lf 14093889000144529899582) (lf 972888583004946506) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1062924286098440200) (lf 1409359877)) (node (lf 1026919682161262724) (lf 112161125417036) (lf 990907372917112900) (lf 1026919682161262724)) (node (lf 1679437) (lf 8855337961075482624028) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 9150666036628746534988) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 9002920912068589207564) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8855139796094808195088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 1117004865827602476) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 860278797688422412) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 10939105304) (lf 8707836061681529323540) (lf 46730922074131)) (node (lf 3691421721) (lf 85767141687320) (lf 3691421721) (lf 3691421721)) (node (lf 14564376776) (lf 8043699249423435006004) (lf 14564376776) (lf 14564376776)) (node (lf 1153058410315284696) (lf 105014501376038) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361549) (lf 981891932828155950) (lf 9002776811174164250662) (lf 10537361549)) (node (lf 680003) (lf 109956397858840) (lf 680003) (lf 680003)) (node (lf 761889) (lf 1135009369000935482) (lf 761889) (lf 761889)) (node (lf 9445859000902036996286) (lf 118760074444888) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 6272559594774731063308) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 119859854393422) (lf 9002956972751445442630) (lf 8486322024707295297670)) (node (lf 7315496973) (lf 1134992876326518812) (lf 7315496973) (lf 7315496973)) (node (lf 68726792478765) (lf 1080983764853276756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720901) (lf 3506545) (lf 738671707312914452) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 7379508356586416799760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076869) (lf 1117024657037197356) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 1004393986301149204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 13086867480) (lf 8707610890496253411364) (lf 810733704834072708)) (node (lf 8120705049) (lf 119852807585816) (lf 8120705049) (lf 8120705049)) (node (lf 138003542139091) (lf 9150566944242804670516) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 105015306387506) (lf 16846315707) (lf 16846315707))) (node (node (lf 516111) (lf 837769597188259894) (lf 1098969576328986662) (lf 516111)) (node (lf 98531217785703672605851654) (lf 131948912164888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 981890277923471424) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 6124949611188743929864) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3260747) (lf 8117306059743079727116) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 138551552344148) (lf 8707836095766389784658) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 837769590141796396) (lf 7449731147) (lf 7449731147)) (node (lf 1135039063399416036) (lf 122609103093823) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745239183) (lf 3359103) (lf 7969759133148945661972) (lf 11745239183)) (node (lf 29140480991253) (lf 864770298527350800) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713690646) (lf 900815588623450158) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1117027414004498612) (lf 1004396186398179364) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 48929945329673) (lf 900809546141335580) (lf 891802890871013412) (lf 48929945329673)) (node (lf 12953542813) (lf 98961684070424) (lf 12953542813) (lf 12953542813)) (node (lf 6241869901) (lf 7527172402059630149686) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245805) (lf 122610311200836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 900827140340645946) (lf 8707836073776157229098) (lf 8191210140627507527822)) (node (lf 4899528713) (lf 1135039055815114776) (lf 4899528713) (lf 4899528713)) (node (lf 7315693637) (lf 8855355999663247949896) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 8707529810309797806088) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7305676339897124077576) (lf 1597573)) (node (lf 1368227) (lf 1080969474624847936) (lf 972886377069330500) (lf 1368227)) (node (lf 50033081294923) (lf 9297978754052024352796) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 981896874993238092) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033385995) (lf 3539291) (lf 945832893065232396) (lf 5033385995)) (node (lf 11142112669538808283150) (lf 963849490866044944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 925713) (lf 109956397858860) (lf 925713) (lf 925713)) (node (lf 7584194665) (lf 1004418174752014344) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 89619862028304) (lf 8117459186528457113620) (lf 10134659219)) (node (lf 7986405427) (lf 1080943082922999824) (lf 7986405427) (lf 7986405427)) (node (lf 5973401625) (lf 7527136372163099492404) (lf 5973401625) (lf 5973401625)) (node (lf 8121147497) (lf 1099000915631702052) (lf 8121147497) (lf 8121147497))) (node (node (lf 8043618171440365453450) (lf 13086916652) (lf 8117540260117842952228) (lf 8043618171440365453450)) (node (lf 1581247) (lf 1080966172666970136) (lf 1581247) (lf 1581247)) (node (lf 121510733389981) (lf 7527136375461634375738) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105567) (lf 122609103339594) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 8707754990291166740488) (lf 2483134469)) (node (lf 6912598055) (lf 963882483530252364) (lf 990910671452045380) (lf 6912598055)) (node (lf 5167996941) (lf 8043699236229295472668) (lf 5167996941) (lf 5167996941)) (node (lf 7181262891) (lf 131948912214094) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740152582149) (lf 3228009) (lf 9002956940865608237068) (lf 24740152582149)) (node (lf 16174817425) (lf 837748699420786704) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 131948912164908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 1004411577950584844) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 98966985670680) (lf 1062930883168501780) (lf 46732801155093)) (node (lf 8120705079) (lf 1116978477548142616) (lf 8120705079) (lf 8120705079)) (node (lf 16644776136) (lf 98961684283444) (lf 16644776136) (lf 16644776136)) (node (lf 2056315) (lf 1098983323579875366) (lf 2056315) (lf 2056315))) (node (node (lf 10805813389) (lf 819754099167117364) (lf 91266444984358) (lf 10805813389)) (node (lf 55531042086981) (lf 1117002666804314136) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 7527172407557188288576) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 1098997069152944216) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 7969660049559096819724) (lf 4764917767)) (node (lf 319497) (lf 136350381572174) (lf 9003002008747719229510) (lf 319497)) (node (lf 59929625468941) (lf 9298239962830412316700) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792233005) (lf 1135039055815114836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918813498284261508) (lf 3309941) (lf 738671709728833556) (lf 918813498284261508)) (node (lf 133602945179827) (lf 7896017190651223769104) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972254741) (lf 810743596075876398) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676543674628493180980) (lf 1004411578487455764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 117660831105048) (lf 7305676355290286866468) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 810743593928343576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003542139035) (lf 9298276004821570879540) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 1004418177570586674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 918841538581725238) (lf 8707664936990316838954) (lf 1319055)) (node (lf 1035945575462789314) (lf 119852807913496) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 963875879145603136) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7305541231908302716936) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 6272640659568023879692) (lf 79791760533807327459983364)) (node (lf 129204361715851) (lf 1080983768276009050) (lf 1098993765584797778) (lf 129204361715851)) (node (lf 647245) (lf 100061195714604) (lf 647245) (lf 647245)) (node (lf 1135039063399366860) (lf 1004379691844468744) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1187857) (lf 3506559) (lf 801722102096216084) (lf 1187857)) (node (lf 7852171301) (lf 900799095546380304) (lf 7852171301) (lf 7852171301)) (node (lf 135804250415303) (lf 981880382318870574) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 122606552907812) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 107212853329948) (lf 990882084149559332) (lf 1269787)) (node (lf 16980074653) (lf 1116991671687872536) (lf 16980074653) (lf 16980074653)) (node (lf 68725718605909) (lf 9298059833138968330294) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599021) (lf 134153237332036) (lf 16980599021) (lf 16980599021))) (node (node (lf 270365) (lf 107214866645050) (lf 1062942977796407338) (lf 270365)) (node (lf 5973286981) (lf 85767141818396) (lf 5973286981) (lf 5973286981)) (node (lf 6778560549) (lf 963880277192065096) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 738665110243147784) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 738665112659066888) (lf 155653)) (node (lf 532513) (lf 1135014320964337722) (lf 9002902918560800620594) (lf 532513)) (node (lf 57729259970569) (lf 7527055294175667142684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 963880277192114248) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3227987) (lf 8707610877302113878028) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 1117024662070427760) (lf 9003074076237361938520) (lf 8633913991695749628042)) (node (lf 925775) (lf 102260219002924) (lf 925775) (lf 925775)) (node (lf 7449731119) (lf 1004393985495842824) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956873) (lf 878297594512916496) (lf 8707664924895688933396) (lf 9731956873)) (node (lf 16443154611) (lf 9298059812248247402512) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 6863008549512073887796) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 945860936114782244) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127819) (lf 981891931620196380) (lf 7969885242734605287460) (lf 6107127819)) (node (lf 105565599989916) (lf 100060793061400) (lf 105565599989916) (lf 105565599989916)) (node (lf 6241820749) (lf 100061195911222) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 1004421477447696454) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204363) (lf 3424553) (lf 8707664918298619166728) (lf 1204363)) (node (lf 3020201989) (lf 109962102210632) (lf 945866977925742660) (lf 3020201989)) (node (lf 99740291233316286277107722) (lf 8043645193033766928412) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584161893) (lf 981896874993287244) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476770955) (lf 3473761) (lf 1098955282677530636) (lf 11476770955)) (node (lf 11745452175) (lf 702640709660016656) (lf 11745452175) (lf 11745452175)) (node (lf 63228026200147) (lf 1117002666804314156) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 122604674154504) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 7969939277134040809492) (lf 14161207443)) (node (lf 855784546461073558) (lf 9298239956233342550032) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385241) (lf 9150449850652492824628) (lf 5973385241) (lf 5973385241)) (node (lf 70926621024345) (lf 105014501081126) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10477894764999764770828) (lf 878301994572759086) (lf 8707854084876131860516) (lf 10477894764999764770828)) (node (lf 1441222253865320480) (lf 105558753935384) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 138553297944732) (lf 8043681238323460374586) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 1004421478253002834) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9002983960264349253640) (lf 9463472261)) (node (lf 100617059360903) (lf 1135019264605519907) (lf 1062970465587003460) (lf 100617059360903)) (node (lf 51132458688525) (lf 963856087936253980) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 1117024657037197390) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 3309933) (lf 8707854071681992327180) (lf 42334217805837)) (node (lf 131954281660560) (lf 79170474704912) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369429) (lf 131948912214060) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 105012756545548) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 107214866432024) (lf 747687702660694052) (lf 83418980840614172431630340)) (node (lf 4362510361) (lf 102258474057752) (lf 4362510361) (lf 4362510361)) (node (lf 67626206978123) (lf 963869282075836468) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 1004418177033715754) (lf 8255266907) (lf 8255266907))) (node (node (lf 14832345229) (lf 107214463991860) (lf 909818391173873702) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 981896874993221656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876579) (lf 9298059838636526469184) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 129755190755432) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 6272631652368769122316) (lf 13355786375)) (node (lf 7046733833) (lf 119852807913507) (lf 9002956974950468698186) (lf 7046733833)) (node (lf 129757137707210) (lf 900818886352863276) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057873101) (lf 9298276025712291807322) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301739535) (lf 3219847) (lf 7748380189865518874644) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 819734302656217104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 819750795330633774) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 1004423673115541524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 136352529055768) (lf 8707628904894762926116) (lf 12282159239)) (node (lf 12550758555) (lf 1116988373152940056) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029675210) (lf 7527136373262611120182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 1062972119552196658) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564827) (lf 963877534855512118) (lf 93465468239914) (lf 1564827)) (node (lf 1646665) (lf 1080981565829988376) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 8855401031261475225664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 9002641686692668473352) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 747672309497905160) (lf 155659)) (node (lf 105563922071696) (lf 918841539252813888) (lf 8707836078174203740210) (lf 105563922071696)) (node (lf 119310502125705) (lf 810733700471226396) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 1135017065582329928) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3424599) (lf 8117333081340843999244) (lf 1138699)) (node (lf 59926403915789) (lf 79167790186512) (lf 1099008059235991656) (lf 59926403915789)) (node (lf 7583932489) (lf 105558351282220) (lf 7583932489) (lf 7583932489)) (node (lf 16040943791) (lf 1004400582565707784) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 864780748316999696) (lf 972858889278619668) (lf 10805715081)) (node (lf 12148056213) (lf 9150503874056812068880) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061472918) (lf 819754093462863924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 990896932388569124) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 909817291662245924) (lf 12550643867)) (node (lf 138550948823196) (lf 1080963973643681816) (lf 138550948823196) (lf 138550948823196)) (node (lf 6241755165) (lf 963870381587464246) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 1062972120894373958) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3457325) (lf 972852292208853000) (lf 1597587)) (node (lf 125356406513826) (lf 1080973874818842696) (lf 1062960569982206020) (lf 125356406513826)) (node (lf 1053954476615417994) (lf 7527172387765978988572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751488355205487820872) (lf 8855401037858544992332) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3162467) (lf 9002902897670079692812) (lf 11476885643)) (node (lf 96218744414351) (lf 702640711941718032) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 963882476215304236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1004384090159480844) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 9002956945263654748180) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 819740897712504856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048106303450790821912) (lf 9150485879449511854132) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141303956283609) (lf 1004418176765280294) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164980977407000588) (lf 107214061289518) (lf 9003074047650059616292) (lf 10478164980977407000588)) (node (lf 565315) (lf 1116998268757737496) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 1116994970222968890) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 1099000918718709842) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 1098953083654569992) (lf 11074117765)) (node (lf 1035927981531652258) (lf 13086916686) (lf 1099008059235991620) (lf 1035927981531652258)) (node (lf 5167947789) (lf 981870486714220572) (lf 5167947789) (lf 5167947789)) (node (lf 15772246187) (lf 1080981565829988436) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3408241) (lf 6125057704176870785044) (lf 86321394720907)) (node (lf 63225878454323) (lf 783705505637187600) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158341) (lf 1080983764853276716) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 860277698713649172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 112161125400600) (lf 7969741127546529169444) (lf 85771907383428)) (node (lf 8120606745) (lf 5234851864) (lf 8120606745) (lf 8120606745)) (node (lf 12765696388745191374874) (lf 1135006070466052148) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599003) (lf 105014769811498) (lf 16980599003) (lf 16980599003))) (node (node (lf 270351) (lf 1116991671687872547) (lf 990883184466690086) (lf 270351)) (node (lf 47834057990151) (lf 5637783576) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 9150503900445091135552) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 1099008066416705644) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 7453223273088327909388) (lf 13355901063)) (node (lf 32438747504683) (lf 131952334995540) (lf 1062960569982451786) (lf 32438747504683)) (node (lf 1062970472097464460) (lf 1080962874132037676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 122607492390962) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5301985295) (lf 3473789) (lf 8707610881700160389140) (lf 5301985295)) (node (lf 3557187621) (lf 9297996761853464100880) (lf 3557187621) (lf 3557187621)) (node (lf 47834326425623) (lf 9150449847353957941294) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 860278799299035172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910037) (lf 878300893853155356) (lf 801730900605157412) (lf 1677910037)) (node (lf 138001260044443) (lf 900818886352863256) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 8855301946572114755638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 122609103093828) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 8707755008982864412714) (lf 1826967)) (node (lf 40136939708425) (lf 1117012562409111576) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 918844280784126024) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 7969660047360073564168) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 8707610875103090622472) (lf 1138821)) (node (lf 352291) (lf 963875884313002048) (lf 1098976173398753330) (lf 352291)) (node (lf 118760746303624) (lf 7527091322972686172188) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911047) (lf 9150666034429723279432) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3359067) (lf 9002812825677532119052) (lf 2885804043)) (node (lf 1351139264859242508) (lf 918813493921251344) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 925769) (lf 1116998268757737516) (lf 925769) (lf 925769)) (node (lf 62129856946281) (lf 1004411577682149384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 918841536031588368) (lf 1098959680724041748) (lf 3422724115)) (node (lf 1098977826827436180) (lf 1116971880478785552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603545) (lf 9150404814656219037748) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 1062954526426628132) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 109962102112300) (lf 945846088681275428) (lf 12550627467)) (node (lf 516155) (lf 102259816349720) (lf 516155) (lf 516155)) (node (lf 68725718556701) (lf 8855419040162426601526) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 1004421477716131914) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 1098953083654275080) (lf 2483101701)) (node (lf 1368103) (lf 112163272900684) (lf 115455700910148) (lf 1368103)) (node (lf 5167996997) (lf 9298059818845317169180) (lf 5167996997) (lf 5167996997)) (node (lf 7449960523) (lf 9298276018015710412876) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3342691) (lf 7969939272735994298380) (lf 1155085)) (node (lf 12953444497) (lf 9150287701274697891856) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 1135019264605519916) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1004393985764278284) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 13086588952) (lf 9002983966861419020308) (lf 29139004497941)) (node (lf 8120623157) (lf 85767544340504) (lf 8120623157) (lf 8120623157)) (node (lf 16644776150) (lf 8855355988668131672116) (lf 16644776150) (lf 16644776150)) (node (lf 136905708437720) (lf 122606687420454) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506572230797) (lf 1080971124630487086) (lf 9002812839971183280166) (lf 121506572230797)) (node (lf 1630403) (lf 109956800512024) (lf 1630403) (lf 1630403)) (node (lf 1585337443753328672) (lf 9150566947541339553850) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067577) (lf 122610042863704) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 6567707499954620760076) (lf 4764803079)) (node (lf 319525) (lf 131948912164899) (lf 8117540278809540624454) (lf 319525)) (node (lf 59929625468997) (lf 8855419025868775440412) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 1117012562409111636) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 3539313) (lf 7748371182666264117268) (lf 112709673787525)) (node (lf 92487031319406406267060242) (lf 7527082309176361648144) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672078421) (lf 1135039055815114796) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187077582389332) (lf 1004396185324437524) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 98966516703364) (lf 10939432984) (lf 9002758795676143108132) (lf 98966516703364)) (node (lf 991257) (lf 131948911886360) (lf 991257) (lf 991257)) (node (lf 121510733439131) (lf 9298140896832749518900) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 122607492431922) (lf 16846250203) (lf 16846250203))) (node (node (lf 10551816850932691550222) (lf 878304194132918326) (lf 9003074048749571244070) (lf 10551816850932691550222)) (node (lf 98531217821732469624815622) (lf 136347495546904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1080969471202017344) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 6272523563778688778248) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677860873) (lf 3293515) (lf 738667311682322444) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 981902379597906006) (lf 9002984000946279481426) (lf 90068884532266470469812234)) (node (lf 5302214671) (lf 864791188308672556) (lf 5302214671) (lf 5302214671)) (node (lf 1080994218402152652) (lf 14966128703) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745222795) (lf 3383707) (lf 765693307493105684) (lf 11745222795)) (node (lf 64324987412517) (lf 8855301925681393827856) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 8855355985369596788782) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 860285396368900132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972893717) (lf 900827138327379996) (lf 909817289648930852) (lf 5972893717)) (node (lf 16980123835) (lf 963869282075574296) (lf 16980123835) (lf 16980123835)) (node (lf 8389369947) (lf 900819986267308086) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 12818645060) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830105) (lf 918841538850160698) (lf 990885383489945642) (lf 2214830105)) (node (lf 57730333745223) (lf 1135043453861691416) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 9150503904843137646664) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 9002677715489687502856) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 7969759126551875895304) (lf 1138823)) (node (lf 1400995) (lf 1080971125838446656) (lf 990900775847247940) (lf 1400995)) (node (lf 58829979639883) (lf 8855274910680699322396) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1080976068271784012) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3318163) (lf 972854491232108556) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 981863889643962384) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716463577138528272) (lf 109956800512044) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8657969261) (lf 972882532000006152) (lf 8657969261) (lf 8657969261))) (node (node (lf 10403094675) (lf 107212048072720) (lf 9002902902068126203924) (lf 10403094675)) (node (lf 100617327796375) (lf 1116971880478834704) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 864790089736650804) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926621122665) (lf 860280998456541222) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1286173) (lf 117660831105068) (lf 972867686445547556) (lf 1286173)) (node (lf 1564859) (lf 1116994970222805016) (lf 1564859) (lf 1564859)) (node (lf 139103053766813) (lf 8855301948771138011194) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 1062972121162809418) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 8117513223126915891208) (lf 4630618117)) (node (lf 30239724199943) (lf 981896882039767116) (lf 118754235842628) (lf 30239724199943)) (node (lf 51132458688581) (lf 8855355975473992138780) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 136347495596110) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 3309929) (lf 972854492306014220) (lf 24740957921293)) (node (lf 12886327440) (lf 864770297587662864) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 136347495546924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1004413776973873164) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 107214463729688) (lf 1098959680724336660) (lf 46732801187861)) (node (lf 450585) (lf 1134992876326060056) (lf 450585) (lf 450585)) (node (lf 1794139) (lf 963869282075787316) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1099000915765919782) (lf 8389615731) (lf 8389615731))) (node (node (lf 14832378013) (lf 878301994975412276) (lf 1062940778772856870) (lf 14832378013)) (node (lf 46734412128261) (lf 1135017065582231576) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 900825483825446976) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1099000919121363032) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 666609717644263436) (lf 4765048839)) (node (lf 860199) (lf 136352529055822) (lf 1062958370959196230) (lf 860199)) (node (lf 130306960629963) (lf 9298275991627431346204) (lf 130306960629963) (lf 130306960629963)) (node (lf 110016824881924623630630988) (lf 1135043453861691476) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095555379338) (lf 3252619) (lf 8707601874500905631764) (lf 918820095555379338)) (node (lf 102816619585683) (lf 8043591143241168617488) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 9150395804158429397038) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187076642734132) (lf 1004413777510744084) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838675991) (lf 119859854393368) (lf 7748398213060121411620) (lf 5838675991)) (node (lf 11585104751532957843482) (lf 819750793317302296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407855819) (lf 7527109351664846848054) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 972882534818578482) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 107214598160438) (lf 9002812842170206535722) (lf 1564833)) (node (lf 963880284776317062) (lf 131948912214040) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 981890277923520576) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 7453115184498247565320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 747674508521160716) (lf 110510650499207)) (node (lf 837765199679471754) (lf 1080983770423492698) (lf 990910672257384536) (lf 837765199679471754)) (node (lf 7583948877) (lf 981884780365135916) (lf 7583948877) (lf 7583948877)) (node (lf 1957999) (lf 860268901815189512) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3539327) (lf 7305712375291212873748) (lf 1140957193)) (node (lf 7852171285) (lf 900799095949033488) (lf 7852171285) (lf 7852171285)) (node (lf 119311441649815) (lf 1080959575597416494) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 891817740586237988) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 89620667334684) (lf 90166933356580) (lf 3959660571)) (node (lf 12953493661) (lf 1135006070465789976) (lf 12953493661) (lf 12953493661)) (node (lf 51133398294557) (lf 918834384776822838) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 134155384815684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797329) (lf 963872585778118714) (lf 1098971775352242218) (lf 2214797329)) (node (lf 7047028805) (lf 85767544471580) (lf 7047028805) (lf 7047028805)) (node (lf 16443613413) (lf 981894675969982536) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 7305649318299359805448) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 8707601867903835865096) (lf 548869)) (node (lf 10805813393) (lf 900825489529700416) (lf 9002920932959310135346) (lf 10805813393)) (node (lf 7047159881) (lf 783712102706954268) (lf 7047159881) (lf 7047159881)) (node (lf 7449944167) (lf 981894675970031688) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 3277139) (lf 765688907030675468) (lf 109960357789828)) (node (lf 24741897609229) (lf 1135039058432458864) (lf 1062970465587101788) (lf 24741897609229)) (node (lf 647185) (lf 1080966172666970156) (lf 647185) (lf 647185)) (node (lf 16175194347) (lf 860280996443275272) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520417976457) (lf 878300893047848976) (lf 9002812830075578630164) (lf 88520417976457)) (node (lf 99517816152213) (lf 918813494055895056) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 7084369478396991160372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 1004418176631062564) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 8117459195324550135844) (lf 6107389979)) (node (lf 138551351525556) (lf 100061195714584) (lf 138551351525556) (lf 138551351525556)) (node (lf 8389369941) (lf 1080963973643878454) (lf 8389369941) (lf 8389369941)) (node (lf 16980549869) (lf 1004423676470984774) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3162411) (lf 9002812823478508863496) (lf 1335435)) (node (lf 6778363941) (lf 109964249694280) (lf 972888576092618820) (lf 6778363941)) (node (lf 120410282221707) (lf 8855301932278463594524) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121098345) (lf 1080976068271833164) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624254603) (lf 3490145) (lf 7969885229540465754124) (lf 13624254603)) (node (lf 16040452267) (lf 6641530507245635469328) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 1135017065582231596) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 1062954524547579912) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 8117513229723985657876) (lf 12013756563)) (node (lf 1107989974220161190) (lf 85764859985944) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 7527172400960118521908) (lf 8120901705) (lf 8120901705)) (node (lf 8121032793) (lf 122606687125542) (lf 8121032793) (lf 8121032793))) (node (node (lf 85837127537679366701088780) (lf 878304193596047406) (lf 9003001990056021557284) (lf 85837127537679366701088780)) (node (lf 1581217) (lf 963875879145439256) (lf 1581217) (lf 1581217)) (node (lf 1135028616763637916) (lf 8855337977568157040698) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 1004423677276291154) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 990866691792273416) (lf 10000343173)) (node (lf 127005875364007) (lf 1135019269370642508) (lf 1098999263142838340) (lf 127005875364007)) (node (lf 59928551710733) (lf 981870486714171420) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 1135039055815114830) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 3342701) (lf 1062926485121990668) (lf 81000833945388945089052676)) (node (lf 16107700368) (lf 1080943082922672144) (lf 16107700368) (lf 16107700368)) (node (lf 51132995625029) (lf 136347495596076) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 122604942589964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 105564055535640) (lf 7305658340891777351716) (lf 83418980840616371454885892)) (node (lf 8120705077) (lf 105557411594264) (lf 8120705077) (lf 8120705077)) (node (lf 67626072694859) (lf 981883680853753908) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 972882534281707562) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 963877534721294388) (lf 9002956955159259398182) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 1080976068271767576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 918839882334961728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056833) (lf 129757338239080) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 6567779557548658819084) (lf 11208351879)) (node (lf 860169) (lf 119857706909780) (lf 9002983996548232970314) (lf 860169)) (node (lf 120960038027404) (lf 918833285130780716) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104127639757) (lf 9298276037806919712880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301723147) (lf 3375485) (lf 7969741118750436147220) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 837748700763078672) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 9297978763947629002798) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 122605479460884) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642887) (lf 138551552344088) (lf 9002776810074652622884) (lf 14429642887)) (node (lf 16845856939) (lf 819754091852234776) (lf 16845856939) (lf 16845856939)) (node (lf 8191345281055680184474) (lf 864791189248278582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1098983324385181746) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 981891933365026870) (lf 1062942977796112426) (lf 1826971)) (node (lf 4899528773) (lf 1117010363385823256) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 8855419045659984740416) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 6051198663690790535176) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 7969741112153366380552) (lf 286739)) (node (lf 1335331) (lf 105564055650368) (lf 9002983983354093436978) (lf 1335331)) (node (lf 14497161414) (lf 8855247889082935050268) (lf 14497161414) (lf 14497161414)) (node (lf 7449927751) (lf 8043744296414825070664) (lf 7449927751) (lf 7449927751))) (node (node (lf 1812045835) (lf 3490135) (lf 765688909446594572) (lf 1812045835)) (node (lf 1351104630041640972) (lf 810727101253746704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5167980561) (lf 105558753935404) (lf 5167980561) (lf 5167980561)) (node (lf 16040911023) (lf 105012487815176) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 990873288056537108) (lf 720655664502898824)) (node (lf 16443154597) (lf 79170474983440) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 819754093865517108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1004423674189283364) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 107214463729708) (lf 8707773020082839044132) (lf 14698127515)) (node (lf 138551351476380) (lf 1116992771199516696) (lf 138551351476380) (lf 138551351476380)) (node (lf 8389369885) (lf 1080963973643927606) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 1099000917913403462) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 990866690986770440) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1117002669690388552) (lf 1098989367538040900) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 900805692616146972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 8855419052257054507084) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3228003) (lf 8117477196528920117260) (lf 13624369291)) (node (lf 131403384971431) (lf 702640712344371216) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 981896874993221676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 860277698176778252) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 1135014318145765392) (lf 8117540251321749930004) (lf 1220629)) (node (lf 4362526773) (lf 837755296490422296) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043081) (lf 918833285265195060) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284696) (lf 1004421475300212774) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164982626875768844) (lf 107214061338670) (lf 765703200681836582) (lf 10478164982626875768844)) (node (lf 581699) (lf 1135012667535654936) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 981886979388637242) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 990910678095855704) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9003074032256896827400) (lf 11074183301)) (node (lf 1035923583015338118) (lf 117660831105102) (lf 8707773038774536716358) (lf 1035923583015338118)) (node (lf 7315628109) (lf 1080949679992766492) (lf 7315628109) (lf 7315628109)) (node (lf 9224444023324234301610) (lf 1117010363385823316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 3457393) (lf 6272631656766815633428) (lf 112709673787531)) (node (lf 92484965266054652776169490) (lf 6862999522521609830416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 1117012562409111596) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 1004392886789505044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966516703378) (lf 112163272884248) (lf 8117315080136474017828) (lf 98966516703378)) (node (lf 532505) (lf 5637505048) (lf 532505) (lf 532505)) (node (lf 12765696388745191309338) (lf 8855401024664405458996) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980598971) (lf 122606955855914) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 1116991671687995444) (lf 9003001991155533185062) (lf 221207)) (node (lf 56630687883271) (lf 117653516173336) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876163) (lf 9298077853035035983936) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 5460866824533992112136) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 7748371178268217606156) (lf 13356032135)) (node (lf 58827026571307) (lf 131954482479188) (lf 9003074068540780544074) (lf 58827026571307)) (node (lf 129757137707148) (lf 1116991671687872556) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590605) (lf 14965833791) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956875) (lf 3506557) (lf 9002758786880050085908) (lf 9731956875)) (node (lf 3557187605) (lf 7379562399781945344016) (lf 3557187605) (lf 3557187605)) (node (lf 12618104419557713788998) (lf 7527172397661583638574) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298276040563618513076) (lf 1004393987374891044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2214797333) (lf 878301993364799516) (lf 8707664933691781955620) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 918833285130780696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 9150449851752004452406) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 122609640030276) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 945849387216158762) (lf 1564815)) (node (lf 5973286983) (lf 1135026961187029016) (lf 5973286983) (lf 5973286983)) (node (lf 7047258149) (lf 7896125307828606435400) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 8117233999950018412552) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 9002758780282980319240) (lf 1204357)) (node (lf 417827) (lf 963877535526600768) (lf 9003074055346641010738) (lf 417827)) (node (lf 14497161352) (lf 8855256896282189807644) (lf 14497161352) (lf 14497161352)) (node (lf 16040911015) (lf 9298239987019668127816) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3391835) (lf 891789696731480076) (lf 5033287691)) (node (lf 1433647) (lf 79170071887888) (lf 1433647) (lf 1433647)) (node (lf 598033) (lf 1135012667535654956) (lf 598033) (lf 598033)) (node (lf 7584211053) (lf 909832137216704520) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570207763) (lf 89619861979152) (lf 7748524305053594992660) (lf 5570207763)) (node (lf 1499191) (lf 1134986279256702992) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 9150422829054728552500) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393833) (lf 1062972118612672548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 109964249595948) (lf 8707809048879858073636) (lf 14698111115)) (node (lf 516151) (lf 102260219002904) (lf 516151) (lf 516151)) (node (lf 68725718491165) (lf 9150666024534118629430) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 1004423676739420234) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3440943) (lf 7969885227341442498568) (lf 4630585349)) (node (lf 3691372583) (lf 112155823800355) (lf 1062964968028782660) (lf 3691372583)) (node (lf 6241755211) (lf 918820091125661724) (lf 6241755211) (lf 6241755211)) (node (lf 7449960491) (lf 117653516222542) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740152582155) (lf 3178857) (lf 945832894541742092) (lf 24740152582155)) (node (lf 16174817455) (lf 9297861653864642740240) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 5637783596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 1004396184787566604) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 95668450738200) (lf 990873288862040084) (lf 46731190542357)) (node (lf 532535) (lf 981870486713761816) (lf 532535) (lf 532535)) (node (lf 136354006221000) (lf 9150503893848021368884) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754200477912) (lf 1062954526560845862) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14832345243) (lf 1116988376039227438) (lf 945847186716393510) (lf 14832345243)) (node (lf 1663171) (lf 963880277192015896) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 9150666026733141884986) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1062968272133914712) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 666609715228344332) (lf 2617368583)) (node (lf 2617548809) (lf 131952334995534) (lf 972886378143219782) (lf 2617548809)) (node (lf 51132458639373) (lf 9298140883638609985564) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 1135026961187029076) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479126669) (lf 3178869) (lf 7969732111551181389844) (lf 112710479126669)) (node (lf 102816619602099) (lf 810727102998806544) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076821) (lf 1135043453861691436) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187077582389300) (lf 1004400583371014164) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237015) (lf 13086916632) (lf 6567806592340562624548) (lf 1237015)) (node (lf 1531963) (lf 136347495268376) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 9150666023434607001652) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 1004411580500721714) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 864791194952532022) (lf 801734196724121642) (lf 1319067)) (node (lf 127008023060679) (lf 138546787237912) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1116998268757852224) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 6567671468958578475016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 3342667) (lf 8707601870102859120652) (lf 4899086345)) (node (lf 102816082649227) (lf 1080981571400237142) (lf 990907373722501202) (lf 102816082649227)) (node (lf 7449731143) (lf 918834384642424876) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399416012) (lf 134155384815679) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11745222791) (lf 3408255) (lf 8707628896098669903892) (lf 11745222791)) (node (lf 64324987412501) (lf 9150449830861283524624) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 9298077843139431333934) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982748852) (lf 1004400584444756004) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5972893705) (lf 918841536836894748) (lf 945846087204765732) (lf 5972893705)) (node (lf 12550840477) (lf 981883680853491736) (lf 12550840477) (lf 12550840477)) (node (lf 6241869853) (lf 8855337975369133785142) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 14966128708) (lf 16980599029) (lf 16980599029))) (node (node (lf 2214830097) (lf 102265520767034) (lf 8707854088174666743850) (lf 2214830097)) (node (lf 48933166964745) (lf 810733698323677212) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 9298077857433082495048) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 6125057697579801018376) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 765686710423339016) (lf 1204359)) (node (lf 1466531) (lf 1116999922857476160) (lf 108858631045188) (lf 1466531)) (node (lf 50033081278475) (lf 9150422815860589019164) (lf 50033081278475) (lf 50033081278475)) (node (lf 1108016365720617126) (lf 1117004865827618892) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 990868890010025996) (lf 80396297311661228071944203)) (node (lf 11142328850567594852366) (lf 1080943082922508304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 963880277192015916) (lf 1728595) (lf 1728595)) (node (lf 8657969257) (lf 1004421473286946824) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 7748542319452104507412) (lf 12013707411)) (node (lf 135801968418983) (lf 1134986279256752144) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882073) (lf 864790090139303988) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 1004396186532397094) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944730714125) (lf 136350381572140) (lf 8707836070477622345764) (lf 15944730714125)) (node (lf 1564855) (lf 900825483422728216) (lf 1564855) (lf 1564855)) (node (lf 139103053652125) (lf 9150449853951027707962) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 1098989367538040895) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 9002956938666584981512) (lf 2483200005)) (node (lf 56628003266567) (lf 1080976071694614604) (lf 1062968266563715140) (lf 56628003266567)) (node (lf 59928551710789) (lf 9150503880653881835548) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 138546787287118) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 3178861) (lf 8707836057283482812428) (lf 42333143965709)) (node (lf 16107700398) (lf 900799095143497744) (lf 16107700398) (lf 16107700398)) (node (lf 51133264076883) (lf 138546787237932) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 1004418175020449804) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 100066497314840) (lf 9003074038853966594068) (lf 83417800140907063963435012)) (node (lf 991287) (lf 95660598984728) (lf 991287) (lf 991287)) (node (lf 51133398278219) (lf 981883680853704756) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 122606955561002) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312397) (lf 918841538447507508) (lf 1098969576328691750) (lf 10537312397)) (node (lf 97926681115943860034904130) (lf 112155421147160) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 900825484228100160) (lf 843843) (lf 843843)) (node (lf 1056889) (lf 122610311299164) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 8707529812508821061644) (lf 9597689991)) (node (lf 7046750217) (lf 138549404860494) (lf 1098987168515031110) (lf 7046750217)) (node (lf 121509793849485) (lf 95663149137964) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016382146554406048989228) (lf 9150666042126304673878) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918820095354028164) (lf 3424633) (lf 9002749779680795328532) (lf 918820095354028164)) (node (lf 133603213631667) (lf 8855247882485865283600) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 6863008546213539004462) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 1004418175557320724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 131952334995480) (lf 7969759141945038684196) (lf 5838659603)) (node (lf 12550824107) (lf 837765192095219736) (lf 12550824107) (lf 12550824107)) (node (lf 120410684874907) (lf 837769591886659638) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 1004421476105519154) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826977) (lf 100066497560630) (lf 891806189405896746) (lf 1826977)) (node (lf 1035937878814244998) (lf 136347495596056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1080969471202066496) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 7969624018563054534664) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110510650499205) (lf 3293521) (lf 7305658327697637818380) (lf 110510650499205)) (node (lf 1053944579064422562) (lf 1117012567442522202) (lf 9003002018643323879512) (lf 1053944579064422562)) (node (lf 5302231057) (lf 1080963973643681836) (lf 5302231057) (lf 5302231057)) (node (lf 7584211023) (lf 1004384089891045384) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 10939383875) (lf 7748434233061047418900) (lf 2214731789)) (node (lf 64324987297813) (lf 8043681215233716191248) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1116988373153251374) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1004411579561197604) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 107212853379100) (lf 1062939679261229092) (lf 6107144219)) (node (lf 16980123829) (lf 864791188308672536) (lf 16980123829) (lf 16980123829)) (node (lf 68725718605901) (lf 8855355989767643299894) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050869) (lf 1004413780866187334) (lf 17249050869) (lf 17249050869))) (node (node (lf 4362346521) (lf 981891933633462330) (lf 9003074050948594499626) (lf 4362346521)) (node (lf 4899512329) (lf 981870486713892892) (lf 4899512329) (lf 4899512329)) (node (lf 15906676901) (lf 1080973869248528456) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 7453223270889304653832) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p33726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4549be50e5a1ca471a9dfcd5705762b829dec2a501520a029ddc7fb11b54ee630d8730a76f198c33485e485631ecc15881f2a76b01bc30e83e281ef03dc07a802e878b0eb41e253b38036173c11753b18bae008c98753af8f8e16d298bc491262d32f62428cbca74f1f1c2928589026e4e4c98993a6a6c7237c3535125a24a130c26e84d92215449689284d1099a4432892d12509ca48c28dbd1b7069e4d8a8dcc34f066e2cb28dbcb9f067a358a25cc3b90971439e8db91b909ca439a8dbc4dd09b2438a872d3af21ca13948db53af89a2133487153ad8b124c229d5c21900924dbc9d4c5c9045d4e9e0fc93a582fa06a29d1c4d124654e8627284d124694e7e0cb80ef03e54e763df93990942225444b88f511d6227c4459337039613c29cdc7bf0a4616249c981fb115606a4405c85b10154c261029308a733061c3a39397894215329b3d36722ee434c265917aa72b48f489884e124f9237e34486870bc91ca63df93370e52228c47088dea72707ec2c485b4a7230d5419f835116fd4e3e1aa8351129137966ef8de50942379a9c6c0632717011c0405389854609fa9c3d1152482131491c5385a272491c2679278a6fb0eb4020814520920f1225cc6c5097135be6b7937ca38f43bc8e384cf237d12e609584b8987f16242c28c3ea7071f2c980936b0bc94e0650f834f12c94c263e385b526124a829bfc04900c602026b7c34f067a35ba9becb8f066e2eb29bdc12109754de600d802301014dde9b5936ea6eb011c0a69373803e02029b8c5af0a694dbe0318250a6db16b42d784b4a6d7186c30b87b285a3085c16853698772048425c5367a6ce435426390d8a6cf13842679192a6031f2c9805365877212e29b1cb81066e2e7a9b0c5ff045d4d7e0238086a1670cac0b28086a15b42b423890b2a6bb488c238922ea6b719340588282a6b31a3c34685e48a5b13a429643c1875a0f0213ac215012209d29abcaf9185a02f464c5355a6aa48f41fc921a904f0a2c4135355880a0fb492b505b82ee05c482d5353a6a64d5484f843f21894d569a99355087a428a9aac44326a742c4857845521314d46228844d087648a294fd29f26a24d4c68383531a294d4e19c83411a494d4694f8b7b16ce0cec5b5534f809e052a9a6c79f0f2a1cda9a5c39d0d6e1aec1b75349888a11049225347807a4d12119c21904654d162f983c6904f11642f98633075a0854048803d04ea209c1e34865913a21929a1c6010ddd1fee44e87fa84570134115534186aa1b62119c04d04654cfe3c486f0a093219c3fec84f0ff940f62ff86a6a05f40f482484cd205d4cf62e985d50eb54cee2e585cd0eb54a9630e92a4a67304f40d453378a4616d21d2c7b9072608141d2423184320c4c1185335875a112c2f983c2a66717d4319821501224b941399331a5722062997c83f0fed4cb698887c90f654cae1da85af07c54ca604e8272907f238c41f4231809e08c2993c12b09791f9601b83c300f61f9442f53258a26146c5e05323806e0f0a990c3b500d20f8a127c21b00de0aac127531f8a26146c5f0531d83f60814610531b814e10aa98cc5af0cf600bc0c481f2a62f126c2428b06a62b2144419c8f5106507be0ee81ef021d4c4e450880591d62012988c74b0e921792070c6450d21037606e801501c14c3e10d824ea61b029c21652a584364a92985c0a7085d4c2642b88a79152229a983c04d045d4c163a3818706b54c0e1ce875726031a1c3d952ff8b5a0e743ac87b2a5fb1b1409582e4a5cf171c9738660a5f70bdc2728115028d35961a7833d1ac94be6309805d07a91f9647287e4a5ef042404052f5823e1ce2979c75d0b511ce602581bf02951cd639c87970e694bc63e5878ca5df1d9c22d8660a5db1f5c42e52eb8c660a2c96952e98b8e4b9e45f88e311594b96108803b051a08a2971c0450212036a970c6330516197a96fc36503e54b761e192db8cc24b6643088c191ba2302083c1bb020e036296ac5d10b960a02413d2d5104d4b5e3888169065121b643692d591c62172969c69b0cbd4b462fb804109ca0f1a967c4d1022e051a966c5f905fe08a2965c71102d2142a964c1fb03aa16d440688f5113d1fe646487f8a58f153c0ea889711d6203a962c86d11c61faa0aac74d0ad1053e0aa8017029d022e05280d88113022c0098088a57f0edc95f52c38236052a960c6310886198295fc64d016210b208ec0a505460a0208dc11d023607ca95ec83f11c6235a95bc06d005d4a6e10f830b2535001e0038003256d21ae44e886a90d3238c43647d78fae21a295cc8e3104d221e10c92b88fbb1f7444348b98c160f4a3ecc7d911714aee10c803125730c3411552b78c62108a95ac87111ba2212959c5ff24914ac610c822a90eb047c0a947e18fc221d2117c219045d208e4718822a55f086411952ad8242054a955c8a50fe723443f9467b82c6059c01746778cf6172c33b52a982ca058401752a78e9a063c2b452a580de09420e9c1d303a21d041ae876f2547211447a88e6a5430e4c1d246f7817a0402378c6f70b9a1bc294fd29f25420d3419a8b7ea5434a7c6b7833317594a7e1a3832f068a2e3a156c21b055a09f294ec5250a46144c5f3529b823e1aec17252998316063c21752978bd61c8436a529589362be2949c49316014a4626084d3224d4a3e1d684db0781) (ReplayFast.packedGroup 6 0x466c9c0cd3708f6350a8cdc56f03f616646a98d4b02fe04dc29281a92612201469288a10b6a1f0c15d8d569a5b216446a4d158faa21720e8c1d106b902de5bd80b7270d233e0bf873f272d02de05b8495092e4efa39ec685054102de5bd93871a2a0dcc6378d17016e08b4958822b119d02de68a80b71ab62dec8cd8201237e1cf268ac38f1822356c05b8d2d1a2a07ec2c793810e7b1ee439e85110b6a352c45086cb278d22d646c88b4a71f16d43b7938991b2228205bcb7b016e4e1e1a78d24a707035c0e35381a562012420b4ff390ca204a0c0c5251a9502de6ad80b703020dcc637822d256208ac68b88cf8b9617fc00a804f119d273e457889e919f08246ad88cf0ade15d40e3818f1aa5233e9c08ae1092634dc2e3c46f08d2166c21841819a5a3044637822d256208ac2ff8049009e1ee42c781fb082e14442da88a1114a20ac46c88cf16f6171c57093c50301171e15d85c71aae04dc4e6c6570ca73fcc133913a830301d405e8fce816f34546ad8b7b233646fc05b40bb80be01840f940b78a220dcc68b874118de273c4e6938115c207f403a87b90b6a227c45088a51066211446c87f325ba1dbc32b86531aae0adc66e80e304da0a7c14d810106ba184411c80b7017606043efc7df10254e0615d93810f6e355a8cdcb7b1ab646fc10087b906e6345c3a08c6f27022b846a58525233616d40e2889f114241c442288d901821dbc69b828b0b360d740c38d52a7031d0415a82bb19ba355c136865705221dbc41888f0a6930754459533783f631bc05e81af100e1fcc37b849b01c6355c15b8cdc9a2b4cdc1d38c111ab6163c9a48b7b18220e6c378814f26e2352c09b90df21b2434c86d833d099a097468a90d5219a018c29a85a502d21c442aa855326d60ac4987537798de02f437b81d103554d265bd8c11029e352c09b852521ad4d1e02280d9268b0074040533796f630440a78d4b026e3f9c13390daa667195c86e53298bee4f022e3c9cf139a0ad415d8cdd1aae31bc340865705221dc4350826f0bd61b6431188c90b8d4c8e02492b0a6031ee42c785b4909b213445552fb82561b1417352ef8026007c0a952dd8eda17c43b752cd84364e0a158c3a105614a3e1d692dca1671bec9ce47298a461ca26b7c39f216523f610d93768fcb0eb43f248fba24a4e1a47cc7bf266d23de2f892ee8def07dc37b48f58b5a4e7a479c447269123ae22c93468e971d2c98048e9a71e4e02472c21b2711238e9c88d6e91c30eb49a248dd851a4cca468c3ad264522e631d932891530ebc45c489d807e4b32083c045020d226602092fa823b087408e42cf842e0b3a14fc399053d09ce10a827287a30ebc1e843d5875e0f52121c21304850a861cc82a085370e6414d44238762108a14ec399053908a6108822885ab085c16a42d3842e0b4a1e1c3ad0785216e020928e877f0eb41df43c7875a0f1a256c3b309590f4e1d783d289570ecc255480d90b6203242cc85b10b1213642d884c907b216c41e483190b620c20eac8a903a920264548808909f22a444c47f591521fd2008c84f0021208642788208fe3213c3f847e7909e1f9a421c84f10851f7e44e87de90ff227443f47ef913a1fba444c89d1111027e468809e919f2344467483991a220e2416c8d110592236470888c91b323ac474489791d6225a423c8eb108d20ae475882a915f23d445747e391ea1f8a44ac8f51129211647a88449193232446c48939192224a43ec8dd10f921c646e88708fdb23743f6487b91ca21ea40bc8e3102d1f5647187d49107238c441479391fa1e4a45ac8f70f2522ce47d8792916323e43c948af91e61e4a2e3c8b10b8d22b645785c6902f22b42e34815916a171a409c8b30b8d075640a81d49023204c0ea480d902e07523f4c81103a91f8e40681d4813f1fa404f40118fc600423efc7df00211f6e3ed80108fab1f54008435b872a0d6a1aec39506b910861d88420884b0ec421244af876612ba948c4db25214ef610e93bca75f08149d741558b5a05529b7c21b26dd4dee1dc937a84570864115531b876e4c6a993c6c5264d4c2e1db930aa5a30eb496852e58bea4b92982c39526094c361db930ca5f30ebc97c52a78b3a4a9a159c3a1056508b610c822c84fb087413e4281843a0a0213fc21d04fd15962d6856488630edc218442b876e10aa214c3b708510c9e1cf832686570e7c195432d873e0cb225ac3b909690dbe1ce836e84a3086c128424d84360932129c21b04a50a0e10e8282855b02a415642e1843e0b82172c21f05c912f61dc84bc896f0ee425b424b8436092a1f0c3b507c1143e2d7850e8a1b16bc286450b8b5e142a192c39f06490ca61cf832885d3087c17442e3843e0b8a173c21f05cd0a1610e828487c70ed41f143df876a0f7a1edc3b507b50f761da83dc885b0edc216442f876e10ba25dc3b90975141e2d785068a1316bc284456d8b5a15b22b4c5ad0ad1159e2d685668ad716b42b55299876e4a629dac3b527694f262ff9306a6db0ee49b6535b843a4d6a118c60104614b2e2d792caa5fb087c97e52d7873e4b5a9e3c8eb11d21db2997c2d1265e051a9e2c1371a95472e0e1814e9003238440051bf8b0e352a127c61d049d203e40781d4a1cf439c87791cb09b646fa9e1d049078920964708824911f22a444753c18db20f1443288daa38f)) (q (ReplayFast.packedGroup 6 0x1394792547b98c20c3c79d839f28f652747998721066e3202a4ec39f0736526e64a833f18e951ee630830f28f5526664a83391901525e3d7879d07420e6c15f93c90d4d52561ce83a126ed523e3568115291e0cec19c9494a6831ab408a949705a2210441f87fb11ae4d040a25497867a0cfca4ac14527761b62a49c1bf0709524635d82e2a91317fc11954878122032aa3fc7ed103551e61ce839b070d51d6052827c9e6f13d49b44cd98d6604642564c6199b23c84a3a8c609a0b08a436c88c910393366a3f8eed05da31861cf83a128f233641ce8d0528fe3bb4630826d1e3a09fc13e8643014a3cdc1468eb2a9030e741cd866101961d740ce8388a8ff4faca468f211e4a521ca3c839f07363ceca3f8ed12902010427294891a0e1ab4a47c2d1108220fc3fd88d7028a0d4c36c548d873a0e7ca45c2e305c2173400b92aea91351d417b8f20a8ff3cec1ce839f282a51fc1788f20a90f3ccc2f68f24a90b1ab436c54838f0e0e1aa40c39d073e044408a82e11e4151e6a3c839b29014dee35c937aa9030cdc19e8b6aa8ff3cec799947b28fb1c8405b547b8f3a1eac3985479a8ea3c84a3c82ed1dd951e6a3a8f2128f20bc479d5479a8ea3c8411882ef1da151de0248601255d51d61ce839f05c60b84a0a85cd0d76005c76892af1e760bfc7765473873e0e84a38c06304952c061ca8741115d2bee580849b090a2bea580cb01090e37fa259c5d507be12cc28746bf8d861afaa37c7410edd51b63ea87f7028951ae05580a108d14ade0f9944f256d51a60cc87590ad1503e3dc940ea8cf03bc078802e86b705f43a0835aa8cb09b49c054638b1e06aa5a6c48516995186a27802e9cc314ac28d8e60a8bf4aa401782d9065150dea1b8495090a3802a2ec49509023122a2dc4851865516628885270a5614642838bb6a8af07ec0bf8577266f4cdc2da54518e4e1c8c9465443a8862f7c2908bba9c2751447094bff97fe33442bb8c0297ff15d42c78bfe9b4b1d046d254518a525142a2ac1690a1d514e2ba8b3c9c27514c709852b176d514e28c851b17755146293851717cd49a69a988f324521164934544f825204940f9544d97ea14645f4544b8cb2195466b458d8b1616342b98c56a8932d6432a8b54a88f19645f954458a52149470554438a4e148c5da5441808e0532a1fc58b0b1a1614629543d8c4e4e5258ac49308f62c52a1dc39d031a07caa1cc5870a4a4c22a1bce1509023912a1ad4351646121c72254358936121458a543384da2b82a18c307278d50be0dc811aa85750ac950542d840a4e7e1368747030e4e7c1ae942b908e214aa14c0a5053f190c14041cd8d0209b41498829105a20cc42a829f039a4f2aa13c205273d509623d849309162beaa11c17f0afa4ce2a10c04501b1505ea0b819305c1505e97e941705c5507e2e68232a83b192c141541b826a07d40d454198e7e1dbaa0bc6c30ad150462c382012821505608f82e0a82705a428654118a4a503e2da93890ed9074e13681d2a81b0ee41db8566a817109c0cb856aa813064c0f94db58e821cfc6da5407830206aa3f4c8010fd1501602580d8a80705fc2a654018fe2219a9ffc7d910bd4ff629293aea7f7046c0a853f9808e02ec01753f7817602029fad3890b694fce33686a6a7e34a9420a53ef808e05429f6c5cb0bb61bca9f5c60104593376140827d0c9a337296ad2b1045a005496a53e9826e069a9f3c89711414f9695081ab1012215a9f1cd4b078906260c4818b005d4f8635c9368a7bf07cc18e82b28e131c243d946bf8d7e1eca9eec685053d4f1e02792aea78b1ab440b53878fc2204a9c0c17d0e820d729bbc64304fd46fe3dd908ba5421dbc6adc8d910a5355e136835c916322c444684f29a9720844334d438e8e106c2a74d37a5520caa692c7590ad9345e44a880299bb06642b54c6f900a203a0c0c80b11e102de6a18181270202dc1c0859f0cda1f2c9e28c1181ae11ba570c1870e8e0d723f9d08b051a47ca05bcc111a6e2b849c381fb016e34949cf88570fea20249e39376816f07ec6a181810f9602dc1ba82b718de345c66e80bd02fa038c13681ab1006201c41987f30536095c0804d3798224e1c6a182bb1aad22960c3854e830306046ad91bf1aad06066a187d3016e356c9ee8ae1056e06041b991bf18de337468b826d092634dc10188a51a96098c8fa4d5380c64c3a6a5c27f04fa4d6c33280d108d522963a087b90b36354c6a5818706ba212c42288a7109e239c2da854d09861db20c0cd4318de4f745708c111ab6163c15b8cdd01c6080c3dc93c70dee1fcc45281810b694f7615d8d42a7b71eec95053d98bfe08b29ebc61d07c14f560f1810ea7a705fc2c193d18e7e153a6abcd2503024c220e8c8cb106621140e8829e83a71d043b781d311ce20cc14f4d439aae12146a153cf83321d642b54b7b826e06a20c0c18116f54f360fc93cb8f8a4a829e3c07516f54f1615e919b8d161a9a05bc0b723360e04692834f16f54efe9508295105a21529cfc7c725414e7602492aea66f4c4c0d5519b98224e1c6088b7b23362b8403a8d4b026e14949d693371a494e5e0be81aaa33730448cd93878b12352a8cdd19b016e4e045bd938718de0dd415a8d1719ba09b49cb846f0cce19bc13f822d22c14e5e11580cf04fa45829c8c0a701bd466e5bd8c11016e) (ReplayFast.packedGroup 6 0xf1c1cf848f15c9027e1778041022a0b1418c8eaf02de05d40b681711e123a0402281831d0e103477e805d013d060e02880651dfa027e1628613075a084c1c883e7078a21743eb8823107e1f541e98243059e060c238847904e2027c40847b19cf23e2475787b10ff60c1478c4ef1858a042412d8e809d0f05c40418e809b5f219496847fb9cf23c947c48f4d1d5e1ec41758ef91b5e5394766839d073e0ba400b8111004a3c1426686ab0ff652d436c47fb8082133446d87fb10ca051c968819d0866037a6d7cf251e0a133435582eb075a176c7438ef11b5e3c547e292b525821b6c46b8883095e14f49858f010c763f22960cf251e0a1aac26685db1d0e3bc496092b58866118c2308f0d1e02027431d853f095e4ad421252c18eba3a2a7e4c2c50426205c3068f109b5f36bc7e2d4f71f8936be6d78fc586063b326d7c5db1e4a3c1426686ab05d63f1446d86db0eba36ba7e2c6ab1f8936be1ce839b0ece33eea478f0c8f633c941ce839f07420e6c170941505c600942ed86bb050a3bc41c38f051df23b3426787a5073a1ec43ce83a107360e140e292a71e1a1e346788f010a7e36bc67d826d19853f164328fc508664b427e2c4cf1112219425792d10a7a10fc9858f009f130c04a464f7b873a0e7c35d830905c53d4e1ce839f060e50527a6cf4d0bd617dc7ba4f4d9cf23d342f68fc90bda0e741cf86bb05c60c247884f4d85923be47a983091ef539e673c94a69d8b005c01280da9d4f18cc32f4ea3803a036a74bc3c725b2197a73cce791d8a3a4e162825702123a8a745c5cd0bb619e2743c39d0742533a73ec7210db139e612c82c499e31184a5448f78c6623da630c53f08490b1667882c529763184132947329a63a2a6d1c0cb0b064b02678cc611cf2368c7c48cf118c253b4a5d82872989368ea5d82c504ca39e46d194bb058a17bca61843318c252b41ce839f074239f41148e9705d6092c126947319e200742e98e8f29e20a141e18e8710ce218431980910fe22304a404e7d9b4652ec16285ef298610cc63094ad103e219475394cb18c139e66308e7929760b141328e931b4652ec16285ef18c20e741cd8f4d04520bac1799473292639f27a6d4bb058a17bca61843318c252b440f88651d4f531c1e14e97a9760b142f7822118c208a4a4194c89d273184a398da31e9a3184a7694bb058a17bca618433295a53c41e1885d10d23e247498e8705123a9c2308e97013a18ec7ccc47108453e26a5d826505893d366308e79a97653541624da3a97631840218035299533c6a398e78858b3184a398c61295a3e24a5d822129861e941ce81e507420e6c7518035058a53ac7a68fc508c61184a418f750ad63e641ff841129d211c46788dfd1b7a368c433820510424e7c1144f4da9763184a6082891e99530675194eb1eea53a443088c12982530c21983a10736197c34982be858b53ac76282c5297631841438f4da9da3d32a75d4bb044253aa162c2c51f8a52ec751803504423184a7c9483045153e640f88651eea53a6a5d8035298610cc1ff83c2858b194416254c18c6618c47a694c11f3152eea7f94e9297653e477c54bba97653fc77c42c58f5e1e741d0839b03de1a9c16254bb98c253f4a5d8f10a9ff52ec63054fd874231841cf824d0c0a17b4a618433295a51cca7883c310be1f64a7e86930c5a52d638a94b4a9fb0e841cd82bea9f71ae49b254f9808600dc74054f7822a045c77a8f251e09530e63094bb298521ae4358812a9eb0d041a98c74a9770e7c1d094baa9e30fac2028e92a97752eca7854f38ba619e2a78c39f0742092ca77c013045d53b61ce839f074252ae13f94ab04f953aea7585ef0bda3be2a75cf750bf63c42a61cc61298651cca568f891eea3a8c1f6839f0742092c126801d0ba610b42088f9908e210d46f554c398c2098ca6154e9a8e63182a73c5c90ba619d2a72c39d073e047c17454e3882214daa70c3371b21537e320930ca9af17f43c286eca9a3232436c54c39e22099ca6151c789ca471a377c5db0ddd520e17594d129ae3bd4175839d07360bc4a418f18a9af0bac17d82ed29ad537600994db803e0542a6cc7870de9535ea688f67073a0e6ca4154d5a8e6099474754d3873a0e7c1d0824b003e0ba42ea824ca9a30e741cf83a105c60b842ea801f04a53d4e1ce839f1ef652447a954c787d61014a6354cf814a0a12a66c0910191532ea398e8ea99351cc75354c7a8e63a4aa62d4731d0d530ea398e80a9830e741d094bf8c9a02c414254bd911e22caa5dc5c9049952e621c865ea96f18cc40b54b5873e0e6c47154b38c76108aa57c5eb05ee52baa58c0ed03a952be3568f32a95b0e7c1d0861d00de094aa55c5d3003a094aa54c6412615529e1d0839b057952960328086a947206440f881b10d21fbc46084230192122432f54a18aa24c2aa4fc4f5293b01941f0548f838a0e2aa3fc1c5073a0e6c3c4838a9e671c7c26e86d89ddb1a9c15f4c6198c23bb41318f32a8f70e741cd838a9e771ae43764f25873a0e7c790c12b0d8a0ba278ed47f01913ace6f483411ad93186a4b8c609b3f18041174ced873a0e84a3a4c6198c20e743ce87ab07420e6c1878f3b28f63acc79987310e42367c676826d1e3a3b4613f827d0b9600541174eb39e663acc630830d1da200e41878f3b06023c8417585eb291e))) (q (q (ReplayFast.packedGroup 6 0x2fba5e8cbcf027e3ea42388bc18b5a2f442508bcc8ff304fc7d485ad166a2f043ae85a5038254747bb84cf1dcd04fea678ee7027e3b1ca88951c827f16b49b685af096e533c77386b91f9612e47b182f702222cd45e0875d0b4a06745e28433007204fc3fc886325a23ddaa86c5110f361ea439b950caa3b2f1459a87ad0f36118c35380eaaa371d74a625519a99e3ea2a85c5af07ca100c1ee80651d492fbe2428bea978b2f043ae8b350b5a16825e0cbef2a162cd45e785af0b5a168c2d09519178a2f042508fa926da12e4a6786b91ec63b9c7e582f707062dbaa8ccfc71eee545ea76843f1f3554563d6879b0d4e544ea89847b090a2f1aa89cbbf09222f4a5f7d50b0f5a1e6c5f78ee70d4e03aca88d4eb1eed03ae5e6848517b9039e07380eb0fa9543e46486d497df2f3c2d694cf1f52543c5f784a117c1543ea868b350b3e053c373950eaa1b2f3c2d785351f6a4a74a86550fa99e3ea43cd85af0f523f2c39885351f6a130c3918bdeaa1716b4a8594b51f36543c5f78bd708362f2aa87c78b1669543628c8bdeaa172cd43c58b3508ba3e6c2318bcf03e2077c5eb8471090e12047c58aa3177a043c206931f1f6954262d785ad2991541e2d785ad07b60f742e9801d086154161af8384aa03115c1e34b77823e054259bd3bb0db52cd67df879b0f5216b459a8731166e2ddc1c1950117da15dc59d55018f361ea459a87311f961c8ca5dd3711f692dde59a87a30f362cdc3c68fcb1f7e2ddc17e94bb1dcd2dde2d68b7716e215cc5b7866d29ff12145bc4b379f7e54047df85ad2a092cd67df85ad166e53fca838b3528a7514c2bb858f17dd2cd62d785ad0dce1b8c9b685351f523ed425f8bdb0aee2cd2a83cb3729fe3efc2d683832a0254165f7858717b554062ba857117c153fe7df85ad16ee15c45b94b379f7e16b41758b3729fe540478982f905da3b9c7b181bf0d76047c76382e706be3d3c1438b530aea2d62a80cfbf166e53fc17586012a0253e2a81c6bb0de954061758601278d53fe17585ad28a653fc789860104663b1c0d193c71dcd53fe1759500966f0bac7df94ff166e3c4ca80c2f9029e3b9a59bc2eb0b5a18041198ec7029e3b9c0d18b370ae22cd29a7cf63269e3c4aa44d4891e2553fe1758fbf179e16b43c383811f8e53fc37294f9037e08c47638f13051a2d4c2b88b4ea9ff07b42d787a90a6a4a7c7da8329065612e49da8fa909d23e2aa7cc1df03ce3b9c0e3823329f14b6e2d6931b08524afc21594b51d8e18bc2e98f4f003a3f1c995828b1f160ebc2f994ed25b623aaa7ec0ed27b953e617c8f12a9771e8c3cd86c90f1a0beca5d8f12a9ef08c478954f1881a529aa76c5ad263652d476384591f8d53ae27284cf1f96534c7d44bcf8b5e2f3c5a894eb090a2f92a75d4f10b5e2f3c2d68be3178653b4a75841b1d8e3f1c7cd828b257e3d3aa78c5af179e16b45f187ad0f361a9c24386510cda2a6c5f482bb0aea2e9c102908aa9d716bc5e785ad17c652d4a7554ed8b5e2f3c2d68be3263653ae5e1841b1f3553a631686930ce539ee73d8ec6a99f16bc2d694cea69f047c9a754e58e624dc2a6ac4cd1d7d534e35c936ca99f048425b54cb8e2a14d2a64c3b9264d531e3c594c58386169273dc26304ce3ac473d94c380924d82a60c71526e13aee75d93b51d6952ee2ff93c6a97317fc18693c6a96b16b4a56c641085152a62d6878b0b41529e03283dca94719dc339864108cd1dc63dc8770a943314ca47c5751899422e3dd873f21153a5e31885f31d2d4f5e03793d6a91b5174a2dd45b185d514ea298b36a9071f3c39b53d5a89e4d920ebc1d727a93cce2f58f3298c3024c2228c60a9030a1c810547f812618c4a5154558bb60a0a444c88910814e7e3d386a6a65f12b400583d4a5d34ba478c52d3893e15bc969530b8e9a1592969c5650a7e111471252c18a7e389295ac6430cf14ab63218674a02f0a8c14f4fc98baa09427e2c64108593e262958bc09e9b0a042e9930e9e33114c9694f1584be4552786c18f0ad93c1629d87050a653c06318869b29713bc604986311de109d6319828b04e93bf612f90629deb096480b4ef1888e108a766c7fd02893abe38894549d270f6c1f18065082d3a1e021822899f70c441ce839b038633ea73cc2c504b23dd204fce79013d3a060fc93e495cb04645724cfb8f120e22572c6b3095d230ea5888b2904717f437a48158c8219e2408c2c507420e6c12c8e9305791fee46488c2891f117ca50418385a6210c40a409f8f62027c77c40578426025402b8010813f3abc0c1809e84870c441c4418383060e741cd82431d9a138467d4243873a0e6c0df838a8307123c782824307061fec18881828ff70c5402585b982420532121c48f1e0a0e741cd82431e1a07141c2424389c23b340258242891f13342638f190f123c3223cc5cb04e3176c3764243837e4ab20c1cecd09ca138478c947f1e19027e77a82c506323abc04f85b90be617dc78a8f1903060bbc1218ecc83070e741cd8787070e0e2c188819d1d9a0454020932e813f3bd416283191d5e0e7c1cd809f1d9a090c0c18d0f1ad20d4c1888ef504860b1418c804b1e321ab436c81bf11ae053441f811105a1090e1ce839b05d6524a0c1c2c506320e7c5c3409f9dea0b1418c8eaf022a01041778ef1013e05149be87f910c6) (ReplayFast.packedGroup 6 0x16b465784a1195915061188f0f051a0a1c7e08f4b0bfa1a720c2c3cb0126534c3d18445149229942f6803d166e15041fe83c310ce21843f881851f5617f42c480cb04623c1c1438f450d3b1e1c95a4541888a534c2a0869d1f552cde26392d294cb1114a6987a30b5a3dbc29f92d30b0e38c43c38f79195e08c41468efa949302d423346b18c8619ca1e5d4d3016a3e447cb8f6d08ae131c1e58f9d08ce1a762d68e250aea1e1c71543cba9a63e447cb8f6d098e115c05a8651079611b4655418590e21fb40c246379c72121c58c460fa9a602d40ef81e70b5a3b9476e81c71dbe14fc3078c4d098e3b62307cedd1dca534c76f853f016a1e8c2d6858925a6163c72b878708d516c62f7803b0451153e29f8ae48a931f64316454188b600f41e3885d10ce218443487f1030b23040c2441f8c0a4cac7c343cf8d76047c18582e687970a341188f02830b024c3188c61084a061414682311e0d06160498da2827f17ec743409b88ba52d204cd4872802238204bc4851c21023e29585af0a36393a008cf77012e534c7d485ad002253ac2638ee71f7e1e24a624011812e023c0088041008653dc773408f8bce17cc2fd8fc71e26025c0f687a9011e3d8c194809b061e026204dc2ef29723b9a04cc13f067a343a047c0970d760c24a6c4011812e534c7d480110222045c08c8ee71ec60c2c0a880472a223a92008cfb5166e0f1442e841f1f16025c2d785111106534c7d483b30b5a004471c8a651c9612bc07383cd0d621f5404781850132026c5e04185812e534c7d485ad0b5e392c275813f02ba38e41008e75101a11dc2d88792811f04fc2d685af1c96057471c82011cea3efc047880d11564ebc24384851bba2c6415d8e52811f16b4047809b1d8e3e6c04ac45f263500467da8b37078a217420f8f8b012e534c7d485ad002202542a185491f7e3e6ca5d92db0eba168204ac5af0a6a11c409f820111061f5c04b94d31f520ecc73a8f9b179e3d3c10a80e7012a12b42de86a90d660f547b181850d62016c9634185812e16bc2b785750aee394462586e50dce0dec6a282e7023e53e204ac3b3094e0f2a008cfb5166e0f1442e841f1f1604fc10080970b5e144443088c110d21f5c43394d31f520ecc73a87ad0f3616b471b8a4902ba13ac1e787d507a602340c285bb0c1e00447cd8bcf086210ac7a78641012202547e386a71d8e075471d845f0d3a3efc2a088b28023061409f8201012e534c7d483b31cea10d42a3853f012600447df8ec7101a54843c98fc70f861ee432e43cf812e534c7d485af1c6e13ac253813f02ba292410083b31cea01641e788170c5e4eec40681d51156226c2a7853f0c623efc2da8fc70f721e1471f454f8e8a39d47cd854f179e16c47a7863711654eee2d685430a923efc7cd94bb08512f065e08f9a9f97017430983d2883f16bc59b8fcb276a103479a825b1d490f2e2d683cd07961f5440b808d083e18bc2188f9a9f6b3ed409f879b0b5e1ea428d852b0e6e393a967c6b309593f2e09f85af0a66381428d8fb4966f16bc1f2950b0a663ed204bc5af0b5a3f2c04b84331eee53b42fb95171f363f1c21e84411f7e3b1ca8c85a30b4206740e0875d1dce0104a448b371f520ee4993936d1ec61aa49dd4b378d562cdc9674097812e3dda9a7ce3f090a396a766c5af0b5a12dc9b6801f0baa4caa3edc7db10e23bc204bcfcb2a32025c7da87dd8f361ea4a724097812e010c78980411dce00f47638fcb0bee1e6c3d485112a161cbc1df886311921c8c3ee81bf269d1f7636c80b70d5a0c1c7b140979f9617dc1e3886311923b3435587dd012e0bf436c54bb8a92061c7cd8bcf08ba117c7a78fc7104e3b1a5e0cbcf1e9d025e09f8fcb1d9a1aac2fb83c710ba220c3ee8117297612b2008c09700b2108c2e280108fbb04fc3ee871526e214ac7da47dd9dce3f2c76686ab0fba17dc1e388631192219c3f886d50db20bac5e091cb1f7d4d3e17582f105f64d3a5e0c5ad0a7e160c3b38f9b1f8e2f3ca5a84610c8210c47a78ec7011a2f040654ecd9f9617dc1e388631192217441f813f0b5e16b47d483b9264e3d8c76686ad0bee0bdc08a86d906820b423eecfcb0bee0f1c43188c910ce1ff42d785ad0fba3ea41dc93271ec61ab4a8e8fbf299e3b9c17b88990b1e1b6aa8ecfcb10c6232443387fd0bee54743ae85af0b5a0ee49938f63299e1694773819d113154767e585af0b5a0ee49938f630d5a1b5438a8e4b0a6a5472a5dc7150a3e52ea3eecfcb0bee0f1c42e88830d5612ac3cd87a929ca5472001c43f0c6222143ee887110c6109400188e0aa53172c141552780ca4caaa8cc4e5099a54647735525838a168aa88c26129ed542ea8583e91f1553ce2e494f2a9130bac17f9488a7770bdc2d684632a2216842d18f770eba06742fb86db27762262a91c4851ca554862d6878508c61682a8fc441078d54762d6879b0f523ed439785191ca954462728f76aa1b0f1c6a58e869d9b533c77348f7851623da5f7cecd10cd2f462d68c530aee395a5e7c5ad016219342184bc58d760b9a5e0c28729723c4a59ac7890b492a763ae85a48ff3007406c413faa1a3ed45e781f10b5e077c2d68533027e3ea43fc8ec7166a3e6c5e88f8b081a043c75280fd153a128454c4b35979e04fc7d48bc1178a2cd43d6879b0b5a117435380eb0942)) (q (ReplayFast.packedGroup 6 0x14ca276c44d078d0b56306860b1dde4ed477f418588820b541e1860f03090b562208401078506167b88f951f7a3e94266951e80a3004476e85410126061476c85ed007a11041f583c310ba1f5c41f886908e20f4c7e584230016014476985c30c5e18ec76a82a311ca092c1ab831705aa0d7c76b44eb86020c3c76b8eeb042e4f12252c049058e0df495841859db2003c76e81850b5e3b6c9da8ed304260ec400885410bda00f4220841d078621942768ee90c62150c409875d0d524db476f84a509d513b62d793b509da3b4a2a1c861118211042f686310d361972276c25904be3b3ca618e7e89d7003c76e8011088200f42f683c710ba21a4049842310ce1fc405a85ad0ca211a43b285a6883b16bc1f2840507ba019473f41859db63b64008879b0f52107473f887100ca06149958eeb0b9217543c487370dd910762d78edb276a097c76941858126110401e80110bda3b8c20083c310ba21a4210885f0fb2150438f8760801f02d400885af03be079c0c2800f1dba071c275841d1db64ed44388ed304be39fa20eceeb1dca3b6426f85eb007a540442e8869088a024c05a81df03ce071c288841d08e2108220ec54109be17ac01e950110c6232442e87d7076239a42d785ad0a7e151476f83b9264e3b5c10b86ad09da1c5c38e88170c6a1074459888f0a8613bc27883eb00b60f4a2a1c5af0aee31122a0c5af0c1a182c76993b51db513b635682f10db113ae7758ee51db2137c008879b0f5216b4771872f0e3e39542bb8c50895316bc299441f8e421c9c7de414b8e3e4dc47ca400f883e061405a80110f461e6c34e94cf001e0eb42f6803d08ae052c2548f911f42131c35583c710ba13ac40b8211042e3c0c7ac85410f1a11b47ce8767148913ae2d7860d0c163cac9da8f7e8953115c01e80110bda024c2758267095113ae22b803d098e318443683c6895300442f694cf1f5a3a6c26f8871078e3e0442e88691f31052e20f81850d3a003c22b803d002217b4a6780b50b5a170c0a58f911f5a18c426f8fab078e218c46484a91d3621c47c0846708e2386c2ba92968953533ca5c82651e0d052e008814b0952099c74c44a9830a052c7d08e73083e1a740078457007a00442f684c7078e218c464885d11061f5c2e285c30b760eb405a86070e8a150c4388f7f07d621cc34188b1095213ac27680e70aea1b5438e88b30b660752458c5c30b764cba442c4a9079a1f52439c8711efe01cc739851107a20f4c276805908ce2efc2d987e98fd205e2438c5af29e1181e22b803d0bda131c1e388631192219c3f8885d110602d42d684af001a044443884671c35052e20f81850d3a003c22b803d002217b426383c710ba220c43480930c6214fc2a7842102963f347b485411e360994755860714ca096479e4607881a11c47c7414b8b86061420f869d001e131c22b803d002217b41e3885d110614fc257811110d2024c210854f0c76218c46488670fe218bc30388730e4209947468e8902960d7c00a828290e7024c43846078b86061420f869d001e131c22b803d002217b41e3885d110614fc257811110d2024c21088631192219c3f8860710e3011c390814b8db20bac0a58765833a121c0634607830a107c34e800f098e115c01e80110bda0f1c42e88830a9e14fc31885ad0c0e1d942028e068ecb3a3475485411d05181e0c2841f0d3a003c2638457007a00442f683c710ba14fc43480930842217c3ec85bb07ca181c3b0c4850c59181e3908010801f00447b68f7d0e42003a255c5af0c1a182c79393b51ed5003e7be94cf1ede0044288800f02bf098c77d400f812611142f588d71eaa132429f86ab076239bc43884ab095e003c0af888518c221cc3f088c910261b5430386090c161d843b288b0910b18c42a08f7890e3221443884250c6252e47bc48d7899214fc355854f110a220c43888d7084a1b6431882f51ef22cdea5c8efa946f4e7412c8efa8d3b107c0c280110f361ea4397869d1eda3df47b8871f09aa28dc29f8a49a99e3dba51bc5ad1ca91a763d481850f361cbc20f8011166e1c8401e85ed1492540442f87d9146e1a725e0c5af1e5e4ed47c24b3780222cdc306860b0db92cde0088fbd007a17b4524950110be1f643d4879b0e5e1c9c34e4a65808e018c0434a4989be134c7de4a37807a17b42d685bd0c1a182c36e84df2a02395443185752a1d1b762d78f3d276a3e3a34ec69d1f423ef426994cf0b5a3eb429f8e548d3b00f42f685ad09be540443188c90d3a39542ba85770daa1b7472e8c510d521ab435582eb06f63d6c08f82e68d3b137c2f685af0b5a0ee49938121097a1aa42ed85cd0daa1b643ae876705d64f1c51b82f51eca1a747af4a378bda3c5c785869d880253a220fc185083d183e2d783e50a71107e20f803d1ee5107e7e194cf1f4e1aac00885eb1f2e024c524869d0c1e3dcc26684410b5e16b47118e251c320f1c254841d083e217234ed4cf1f4e00443d6879b0b5e16b47e084470d4e1a6c7178e2d0942389a307c211042e3c3c7b085418bfe50c2253c5af0c1a182c1e5cf31276a3e1a0c2c0b50022183c1e581851ee6119c253441f90d20ec420f8422894f110401e80110bda534c7d38093076216bc2d685411c46389470c8a37078e129c254841d10ba107e3ea881700a20f3420f45418882534c7d385410b5e) (q (ReplayFast.packedGroup 6 0x171423185a28b8b06142a281c10b5a168c00881850a8a1714a67804d0866183c1fe82310c423eac7e684cd0d560efc43188c90eca4ac2310c0110a8a061430783fd0f5a1e6c35387a90e624dc420fc79b0f521cc42a2804d002216bc20f8621081e4ea474946218d363852307c7ad0f361a9c22f80110b8a533c3d48f7909563dbc7b6869b076618c411887311efa1c843558a831c8a205c24088b70c5917162f485ed1ef116ee1fa83eb1ee115160078ead1cf63b24008879b0f5208c4398869b04623b2c00887211cf61eb43cd86a7299e3afc2d785ad1cc6397c2508e58842b08542f494b6830b18d40c244eb861a08aa0c2cee5030a3ba42758eeb0ece1e8c3cd878d00221ea42a285710e621c8472e45459dd600443cd87a90b5a1cc43908e6489d7003c7568307809a367a0c2c00f29724f24756418382321acc0c1400f8b5a003c3ff81850c8210c400a83070a8a10742d68641086200740468015296a10cc0088b370e8a219c3f884eb018e06742d68641086213b60128015029913ae07d93610b89129e2438cbe883b099c0084307a6c23b3a0c2c00f002216ec18384a7179e3b542f48ed9007a116420e81850785129e183800f179e3b542dd8ee5094e3bac4398ed8894f00442dd8307001e2f3c76a87ff1d9e3b9476c94d31dbe0ecc300845b0c660a2c2a085e9007a10743b084c711d64a3c354885d0eba13ac37a43078b761ffc007830700222f3c77984a71e1e3bec22d8633051602442f483ad007a21cc78d94cf1e0e131c475882710ba219c430835711061fc446083cf0196198477b858315c9129e5e78ef309da3bea183c0110b7617a40078bcf094e533c18386d50022003c2dd84a7060e183ca678bcf0c421a0c2608f448d072f3c1188f510bd200f4200804f0e3e1a0c9e04621802216ec2f4803d08b2003c253860f08020f0c43088c110ce1fc442e92b9075a0c1c288856f0f361ea42d6821501220a2c31982310c4209d4064928f290e197c40b872f072a0d5c6da817d03ee1a5434c86090352202c3c943078c1e533c2f48bcf0b861aa438b803d08b210041e1885d25721fb435586b304623da47a8811f060e09d41ab82e68fdb17a401e8459078621844608bcf1e8a0a2c78c460fa99e2f3c30787170fda13b47a247ed979e1aac11884ed1ea11c5ea678f6f0d561a747be460fa99e17a45e7860f0dab3cfc2558f6f042a0a2c31983b325d1183e5e784ed1e92530430744ed88b200f42f484ed030b18cc145809108b200f40c2460f8bd21fb4a678f45075a16b426688eb10c62324a8d86d4894f00442f48bcf0c1e129c7a58f3f075a533c7a284c711d6218c46488870d561c5a443cbcf0fdb08c47a847178ece1b522d9d3ff0785129e00894cf094e16cc00894cf094e1fb42f487170ec21aa41188fad098e1acc4138f6906ae047c18382e68fdb0044306860b04621b723b0c459007a0eb4319828b042a22b440b92e70fda2174a43859511d51c5e1188fc2894f18cc10a85e90e2e0eb443984a71f4e13343558ff311d51c5e319828b042a17a47b784ab0ec23dca307c0110bd22f3c38b94cf0462183c79f8f6f09563dcc7be8215051618cc3b0c3b308b61d9c35592e68c1f1c545e7860f0ec21c847a8476188b200f414588870ec218cc1458459007a17a494783c310ce1fc42c794868ec31c547e1860f06261d82443c28b08b200f4a67871510e63e9c30786ab0c411c5e5e780110e2e1c7c7a48f711f6221ce1d684df11ee4b644754717979e004438b8f491ee23ef4145803d08b20c4c3b083e507d6541c7c247618c661c542f4928f0c421d7435493428e2f1c9c00846218c6608542f483ad0786217443088171182188432f45bb8ffe00447748f170b7617ac3b045bb8e2e004400787ff0b751d961758e7c8b773ba478b85bb1ef11d861188fcc8b77533c7d585bb04623f3435584cd0e3a0bac39093c08e3b013c95845bb87ca541c1f88f8c883b10741f58eda8a9317f43c39502888f11c47e541858b5a1d82028c54910bd003e008826300a216ec007876510e61c740c28447002217a478088c510ca13b477d48738ffe3c0a40ec40511a11ffe13180108ecb18d4028476190ce21843f888c1019619840ce8a9c8e3b00ec01e92bb1df506160c28717807a3de20c2c7611d521c747ce871701260ec4008818510ba219c3f882651e2e013c3b28153033a032c2208f788ecb044408f87d5042e3d920c2c7611d521c5ca678011030a099478b4185809e08c495785e7030a3de23b0cf9d008e1c5ca6d8011008e024c04080fb087603243f888671ef21d162f684ec8e3b16bc02a80531f1a4ed479c471786220baca678fab00221e6c3d48fcd0e6217ac3558721061a3c5c2d8881d11921b6426193711f71003e2dd8051001e004431a82631e2d1a760e185ad1669003e028828d001e18d4781400f8516003a341c2eb256118d602788868c5f314405e8b1c801f111c2dd800f0ade02d400887ad03e21e6c2d781df0d361a9c2348e2d1c3a11d42438b0b021e01cca8a815d0402146c0bc93090ffe372c41982b527ba33d22ddc0510b76003a303c03b0a8917160408e828b7716b4a6345b384623df22a2c031007a4d8477d45438c860a0a276c3fd0785061627681851f2213347d0418580221e6c2d787a9088206141e1872f07ca) (ReplayFast.packedGroup 6 0x217c3ec88631126219c3fe885d011e0f240b6937d01ce0844316822307ab121464d4211aa121ea4a2c40e791061f5c1d7816d0b5e16b47358f0709d214b41e883d51c1e28a40734111811e0f240a08891081e153c20984a90b7a16ec2f68041078a218c44988670ffa2174088937d05d60844a3b8886842304442de808f04220bcc38c411182221ffc41347199cda220c3eb83af02da16bc2d694d31eb613a429683d107aa383c073c4ad0e32039c02d87430e49221e0478141112212a42de85bb0bda01041e2885d11063bdc08a94d3110d22462a784130b7a12a42f68141011e16ec4488f5f022a4df417582f328ee3c2a448c54f082612a42de8141011e16ec2f69509148a3e94785811705f24df2443c2f31e0e13a49674827822e04547ad47ff8b5e16b435c84bc8a9f12a42de8141011e16ec2f68041078a217c3ec854f02da0d54316454f828216f404785bb0a9e1d862428df8882716f40a0808f0b760f242d784130ec21ffc28d8e048fff05040b88e9e8ec3050404783c9082616f42dd8bb4895312a4a698f6e895312a404781411ee213a42de85bb0b5e38142a7c08f0792103a254c00f030a3ae477d84a90615057e5e782891d6d05060a0815f0a82099c748415f8282057a254c2650c1e3a420a0c71f04c6153c254808f07d617b4758800f007216f408b83c510ce1ff43b081410692051a3b0c5ad033a2cd43b047dd822e1acc177937d067a0b423b0ceb103463c3a38fc601061e08b236ec2a306be354c2e9827e8b8317f432184aa8a9f534c13185c08953023c18583c90952183c20845498f7e515a257ce3b090e2c6a185c30b030a098c777430b8ffe3c9c2f685bd011e0fac185937d03da1ea41958331170d0c2e2a78f2d095e1acc791830b1e7a16f40f687a906920cac131833d1dde0c2468744af86163cf42de808f1e4e0fac3b085ed078a219c3fe885d1106153c79687ff0b5a12bc2a48147033a15dc59a8f308a9316f40478f2707d61d842f683c510ba220c3ff854f1e5a12bc43387fd0b5a0d240a0819d0aee15242d28f308a9316f40478f2707d61d842f683c510ba220c3ff854f1e5a12bc1858f3d0aee1e24798430b8b7a023c79383eb0ec217b41e288631192153c796830b1e5e1aac17e85488a9f0c2c79794d30fb90c2e793808f07ea05b42f687610dba003c0c286211d6a3bbc108854f075e13a426083c510ba1f5c44188b1102e1aac3598f3d06163c8a36ec7610bda1b7404783f50b5e16f41e2886311921c7c79684e91c091c961fa81410a5a1c940bf81fb03aa11dc459471f8b5e16b438f47ff8b5e16b408b81151e5a532479147618082010c0c28eee8e3f0ee499394d31e4652bc79e46dd811e0f24288840e8c13084444e9331117116f613185bd0c1207b42d787a90b5a1b747938f6f07724c9c25b936d0652007c7e446dd89ca136c3ee8fbc8c1316f4a6985c19e0e18042db82671d3516f604784cf09a2131477d8f7d1ee215041e485af082214ca047c08f11891526a6086d8811f023c2de4541861e51da255c7870ce5023e2d793b504c63bbc024808f0d364d8479c408f8b5e4ed479388711782023c31084db0ec20f942f68041078a217c3ec816d0e4e18b2047c5af276a1d841f28f2710e22f0404785410ba604bca67800f030a10f425585491dde3ce426085450086112c34d8f2b1d2e0a2478f80a5021216fe0df9404811f1e6c2d787a90dba16f49da887117821cbc793871f09b2023c5ef45bd8b7a098c77f45bd8a8217242dbc049045d1506a938f2900c616dc2a095090956098c77f81850092291436e82fd0e423dac35585ed0082133c9e083e5010d16dea938f2900c607b43d482c90652094216ac045021202120b6c60d0c1605b417585b70c1a182c133888702da0bac17c82d528ee0bf436e45418b5e15022dbc00f0c421c5c2a4416d82da06143ff45419eae4ed4791416d82da182c3068bc102ea1ea43cd87370e4e16bc5f3851317bd05b6306860b02da2312255c5af1e5a4ed47c0416d915a5424306860b0b6e16f43cd85af0f5221c47c088270a82235c47b816d0dba1cc4390853907ca4f04255416d915a209c2a084ab2a12182c4388f8111ee235c08b8e710a2218242db85bd0b7e170425483e5078a4df442e886702de05b444187fd095e12b40a384f302fe224440680e71a760c243ff4a458c020c249ce48f7899e12aa46bc041095522b6306860b104e15044568f2903da1ea4194860526de183430588c584ce221a456c60d0b6e18142d785ad276a0f6c99588711e463a141f2801f022a05c4255937d099e12dc79648878b5e3a549da8e84904f04bc2e287ff84c60b522a7d4cf1e5915262d78eba85ab16bc16a443d8c42061400780110b5a533c3ff8f071d6233c4a908f031df63c3c2f6843d098e0efc42e88830a9e152477b47ed814a0a02185c30b25e91526310830b0a911d9e2fe94d88ecb003c73d47618b5e529a38bc1bf029d1b5612c8f268d3338e42c38e428d2b131c21e92c08d0704249c64621830a003c0088ead1d9e09641328ed31cfe183e031804525ed15162d680a70861107e3288464830b151418380110b8a3bac2a281850f5a1e6c3d487310e42183c22f84631dba3b6477486a707fa1a6c1338e451cfe11c420f88711db5183e2d695248b8b15140c285ad0382))))) (q (q (q (ReplayFast.packedGroup 6 0x12446e340718f5e1eb43d380710a1e0ee4a3054138bae504aa74c64508594d0e35d9342a9cb1ebc3d694db814602840f952df8f5e1eb4a4c932725bd53663238280a9ab02b40f954c786020dba5ecc51917b15316009801d01bd4b4e9698dc7090236eaa60ca0d297711ec5084dbf9ba212046df53e58096037c012814c89671ebc3d687a711be19ec25993e4a96f1c8493f54b18e82386a4e7c9cf0ffd52be2bb817f25913efe1dc9469150138b62c78fbf1c595266323827e9a73195c32c8d38916b1cfc45a4bb3890a2ecaa44c04d01151b1e37186c6a73704dc9cd547f92920d044ec4e939d26103aa31c5250a422d22a2cc49726554ff63da86cd27f95116135836ea8870d1405b543182fa37e2a10c329064e059498754138bba1a420c1c21703054ce60be9338a82318f433954098436087c19353fd96024fd63a088e70ed94f96a3381f2a7bb18f433a512ba256130488953d5803600a406f5119a21a44641f68fec99070ce464153c78f5e1eb49e2c11b02994f060cc838aa777012c0a653a98a16141c0b383dea73b0ee41da8506a71b53d4a4c4935926624d42f2536d802600740da80dea6ab0b6c1944bfda3120fb48be4b2797fa2d045a7813d164d4d2633d850ca6831d04998c6cd0ed94cbe07c81f2a6572b0c2408abe9f3714347cd8506a64f02a414052f5a6ca15b2974c56d03c2143a0c0c18103514b9e36980b6a5b722d4a0c4847908e203a969c47b091636f2967d3f528dd4b1e0b488f4a5834b0424584811951488e9118353068e2d02911cb47069a318a456c8ad24960fc491152c1993611ec64c41ad826e06b295dc89f108a5192953c35f04fd2fe605f8bf8a52f009400f80f8a51f0b5c96b528582d20cb292fcd531dce1042859c1f50f6a163c2959037a7ea1dc27f9d0371fe6303a81bc135026e35227f9c13b189d2ff67f98bfd17ed3fce09a813718d13f263cc87a70e613f1e24d848515853efe98985b49f730dc417483149f6b0f9c8be4fb186ea0dfc1734fa98f72161c2da4fa586a60ce46cb4f9b82c612ea7ccd10d22320fac8984f9583f64e5a7c6c56b0aca064c9b24f8b9c8a11ec7194f858df613ca7c0c4110a5e4ed27bfc40507f245ca7bbc51b1c993da608d816a9ec70dac0f94f5f824e07ca7adc199032212ea7abc0430076428a7a8c16906553d3e00f80829e93412c92483ed24b93d16656922c9e7b44c4179920a9dab049c76a4f39a50242f422c923c9e6b225c4294f2f82fe501ca0c41af86be0c520d6c1ad039206ba796c06f12b13cae2b685a49cbf2fc428d8e5e95bf35042438ade9e530d7c1c54f2786aa2eaa791c06b04a13a960518ea49e3f0714232406180c2143a78cce7322fe113483b4f139c4e195c7154f018cae19646fb48d58b321e32418c83111a93b7676e8bf10a4a3962777cdcb08f63752774c19906dd3b9e037930e9dc712046ea4edf818a41da589cb1308f62c2a76ec52b0a462f7276dc199031e0e3276bc06d09fa0f8276ac36105cd36d66da94429da70a04763c015003a021a75dc7b51d6b1bf40ad93488ff3004c3fc4ea98de2180a752c1b301b13a6e05181b301bd3a66652835319113a5e19d8b429d2b13e40f94e9186ca0a0a746cc710caa319a744c1c501b93a1e1fc840524413a163909284939f1d1c4e74cc798d233243678cc69d07009406c4e7fa89e12f25fec13b17f939f62438cba9ceb121464642af855e1a42739c44b08a641a2738c0a501b5335e36986d119ad39b609182e49cd301941ef4e658d5a04541694e63822a08421d9c01d0501060e1d981829cab534c9ea4e4b887251fa721c2fd268138de2f58e7c9c5f17a478c4e2d83f6518a70dc7b92821384628c90b291fb51cc47e47ff83f61ffa2a7c5fb0a9d104e2bb84129c1f0424a1044ab8bfa12aa6fec03d2a3d37e61cc94b09b6b14aca224d43830e350a467c57d119d32b62fd8cac966f0a2c59b4da383f24f6a475c3ad11d5171609785c49a8b16b49534cf586163cd2656c043078531861f883fd22e531361c38c4b871e31160c6836e97cf086410d9155219a13948a2481d8bda20725e0c5fb09c2153a59bc0910c6609ca59ac551085d2c6e02781c3061a054a588c57127f92bfe388941295f72c4457f84871bf9256e4ad8afa9623125c2408b10953b01b41ee4a83a6aa40dc1f3902c948b07840ec81c68967007c0b184b294531914218495b892e12542408b1292b318541ef48f78f5e1e9c2d781670a1a01a603481f291af122c24b8481160d231624b849509162c2a45cc151038d22c610380f103e5227626f84e5226d224e44e88b111260fc481848b1916222761ff889c9163224c81448ad87ce0ff492f489d88120fcc90f489387fa0f9c81c489184aa0b12443c6bf05cd209e10d83b50c3a4c423ffc5770b691d0e4ac895b0bc91c96250857d224d1c660fd87c727c916ee0578559085d153e021950c8a5b029414144e98f921cba254c5ad2811104e0bf8412887b07ec0d4441383f606aa1e4d4d51d710f167d08bcf1ea1084635682d082830bfc17b8ef682230f0c46880431d05039e04783c9028216ec0738185087a103c3d4879b0e6e04441318f0a82231eb43cd86a70e4e50da073c4a90282023c2dd83c90826153c448840f0222542452280e7022e098c78340e7aa1216f42f68041078a) (ReplayFast.packedGroup 6 0x4f54a809359057d227630b930e8d8f0e0c9f280710d8e0e0c29794c50daf53d420846c7944e4c1c01a83830f321e843c693d52a020dfcaa582bf144a4d6201bc61705564c3a01ac071082e289caaa810b27ba4c1c038810308c6118406a80cf01ae18f43c384110c2a0ed421983e50eba0bac36384f529ea00842f286a9278e532c01a803720063fec7f3900909c6010499440378dae17bc01b46d7a09a40c444e8043265100de01b86d71de900de46d8865195a09648064035806a00dc74a85ed0bd6460201bd1ab22fa227401b93289d2b3a5436b8f149d2b236c432825f11a2451201ac03504ae09948e991bb113a4ca2363c37908220ed43d085651fd2545ca7a86c7278e3a527f4c7af0f5a007c036952c945f097c8d44a278f321bac1bf95550f4e28bc51395468fbf1ebc3d6801d003e01b4a6281f30b32066a02ec05d042602743ef4ed79dae3fa47f584cd1fe93b5e76b84e5099e40fa76bd03509a240aa74cc4cf2331000e0018ae49d2b1e9c18a8f512a4d381e28785349b970cac4714a278216040c03883830cde105c20885cb261a1ebc3d087ad298a53d427e84f503e6539406f801706f21e2ca834a07a03e096480549758d561b6a3b0c86d084512ce8bb90d309a24602258c7611c1101c63cc87a709620aec15c868900e20c0418794210e62238a038d53500e212c43d087a705760ae43cc84b30f1a1bac3718305144e25ca259c103021601c450380d709620aec1bc80d5019e16643c486030966224c1bc86890d0e4f1c4ba954b043e28942f244b3876a51844ac8021003e066c25944b18f321e9caaa84b1260e18041bf8a2f8e6228ae1808973864e238a258c4b10216281c06a80d700e2040c1bf82bf2a6a0dfc51586eb0dc61e2423283b71b6a25ca515c37f06f2180c9e389751b6a0c544b98a2585b6238a258c37f057e0de450380cf01ae01c40858103144a1bac44984b10dce14ea512c68f0f5e1e843d687990f1a166430188930962256476b9352940f281c1c1950127aa28ac3758a24945754d43d080710f321e342b78a0705764b4c6da9308944f1ebc3d087ad0f4e4ec49664a258dc6237a503c7a7140e23dcaa982b5140e0e0c6da94c512b22a0c6e54a0786fe0afc346868f261a01c408581030f421e6429d86e707061e349b68e9493e736ec1a78bb0895711ec6ff40718f4e01c425588f78dce13a2255c6a32a7219bc512810b01ae033c03884b111260aac231846101aa18f49e48103016a1e843d393c71b6a27cc9a484ab11ee15945038e071c16152461848f789720c52258c68f076a0f6c4ac8e990042007c47b935909620de40cd4a258d46554a503d39526ce099412c900e93e728bc515943d144901c6351810b2a720dfc15f82ab0a22035406780d70cde040c1bc85332a7a224c4ba89730bc619ec038497392e64d624bac9f31296289c50493a712e925ce5128a07275a25caa9ec68f1dae035406b866f02160ed44ac8021003e0de4a9e55398d4618f43d386750dd654e4274838306fe53144ac88931b6a372aaaac2ab2aa70dfc15f55398d4618f433a86eb1f9214ea6e5cdcb1b7637b49d68c2c9b971244a9c8dcaa6db1ebc3d68ed712b24db40f95551aaa2097c1329140aaa3458c12b91b0aa7754ec80c83fd203d54ee204953a9fab3f541448fd0aa9f0cec5c2507b851241ea8fdc28723f552067f19481200d1fce14487f2a7971e643d393caa1af05c486b5517843e545aaa6c04109ca4ca2a8ac6c52a29552e3c48314aa8f1bac30152e9aa4e0c5274ac7af0f5a1e9c29985a32a8e3a549744dcb9b96124424a8dbaaa9315dc712554783c214cc2d185550a1d3a5e1a08d6698334e3474b8b56965b2cb460c554582fa4e6aa19d43304da550e424883929f92cb61a98b2caa03006401380dea75309b4a7e4e998f4e18549d494609aef3a645a449eb9aee27aa771d127099a443a21ec17f0aee10f26decee31b7a3702771c4951dc51b1e3d087a70d8d51fe2428dea9aef54041a9947e9aeb35dc2428d74aa8309b414e553f87da42a2a9ec63d0f5e1e843d69467021e07cc2308463019e066c2b284f5096201c430b85e4aa770ffc8f24dbd890a36f26e5cdcb09163702a9ccc33275a3822a9bc463021d54d63cc87a72a671b9c3984e4f9c9e146c5ef53cb8dce1cca696c7c50d4234b49e555318a56148c5ec552f819e0354954552d833607caa95c1d903d2043a0c0c74102fa0602a7cc7a1032253e41b7418183021dba60ccc1906722ceaa93d4f905d153c62c194189f1753c47c549eb93d62592a92c6150d214d4e0f9801f033549a636685230b0e503a479d35324d223cc22d84572459548656b848115a5547e2438dbcaa3b4f1c18a551ba5f63aba5bdc59516f5546646c8768aa2f53e4017420d83760832a8ac12b09752b46568951515ee0d345495515868a0d1c5504ad1816e2b441a98a8eaa23509446b8af8aa1f0114041550d86822b8aa85c481162d541e2b2819aa5d31e843d392e8965b2cc419d8b2caa0351fc19d894093d7287c19c89ea976712545d952cf8b1e4b3aa7cc7af0f5a048c7af4e5f9cbe14ac28c8be4a9ef13d420854f58c2a0f8aa78c491090a387a7d2cb8d06762eaa759cfa51d6553b610281fb04022cc279ecf3d233953ae57f8e12a8c318541ed5349a73a4d22777ceef090a)) (q (ReplayFast.packedGroup 6 0x23c65d483411ad5216647888592541205622e88149d4f22fc753557d882214eaabdc30525ad55b61db85fd2ad9064e0c9802eaaf31d342b64e4b9c964b92692c1991a491d563a887550bc955de1f2853aaaeb0064015814caae70c049574b3589ea154459a85db096955c61518ee6aadf013406c556d8c821792ab5c6a30f65527e206949eaad30124a52556785fa38da437c87b10dd55963e786a6aac71f3c382872ea5c7029c9715561803e0532aafc0150101557627a84b4aab7011c2dc540583825012aacc11506320842aabce4f02995556053802eaaa70124043554b8d660b42a88c63108495096a889425090e37aaa9ec39f0e0e1eca8efc06f2aa5429e3828730a13b54f417f82f521f540668ef91e507f240627bfd09d214e0fac85e4bf7817e03045fb4bf981822fe25fed54b1efe2ff2aa9c61d07bd552e8028ffb07d63ff2aa3c07900ee2a3a286c70d0a1950761b3941caa7b434c17b9168aa731afc1714d058bf23412a9ad53514e62a2436889d0aa6b4b9c53886cf13894b9e36692e68d7b1b0435e87b2aa5b13248bb5527899a464a951d2a306b95476951876c90fb21f443055178d6e1ad43d941ab83ee02f40d555078c021bd2a80c73f0af61da239ec0ed0e7934f62d785ad1a7a34fc2508d3aa9cb1c0c38085e49f0b1f3c9db87010dbe1cc228fc15d0a3e3e12a65c74d0e921e7c29784e90dca3e6c1eb9310a9671e2c0e3547f8dbe13a2a30c223052950f63e586a6a7cb1c14286409988b202629f1c64108614f8630c87b2a7bf172c21853dd9a8a1d349f0878ca4f7131c26f927aa797086c15953c5a486132c91a42718bfa09c43394e998d7212d24cbce99249526564ca8997005d4d562e485d30ce54d0e0328084829318fc33941438f421e5435340e781ce0042002c149000a050a612c5890ae2309262ac5890ae23152708c5711c210abe32382ae944b17ec51252d386124d0a95bc70b26a93d463888f509dcf18747734d6f876a4ada3eec4cf0fb922161d7888491ef0e849ef406180ca0182474cd6f11c500d601a88e911ee4f149698ec708de11a42cc8a28a5a700d44748ec711ee4b4c9e593c506fe53a49e3d0b125394ba60b485329ac74ba419f83511ac54f1696988e9006a0dfc35195552a6a530c3d388e31ea2384c8a652e99af20cdc6e152d391d24b4a8a6d2e904c609748a652e9a33a09548e451f3869e0d445ef48e9a5d200d4a9a807d06fe1e9c01b88e311d2502419382db0602551c9e288df057d42c68f990b0a53b4f1c94e8dcca78f0d441aa8ba0a5d31a8ca9a878706fe4ba43379555057e4f163d388e311d2502419382db26b14ba601a838306f24f1ca61807f00fa1ebc3d687a727ba1734aaa8105021a103ca7a8f51278a4ba29e3c37f2aaa4f1a8a7c25d04c6453a9e3c7a70a6a3d44471529d869e2f22727c017003e021a5ecd29d1c9e14ac5ec4b4f969e14a464e4cc1969e146c66053958a2614945a8539188be4e42843d087051a0a2c8ac5087a10e0a24834522d9952121465851fba35247ec86350b1a16210ec226922ca163428c21a90b0a6fb125424584811c394db600c8021010d4d4e12c8e98a4bf01944ac50e391f6449426d84c1225942fe61185771bb9426e031889ca0db02bc2af819a9fef134484d4f2d886a41b274cd27b099e44f26bbc4cd09ca35dc12c9128945728ac12c93a12495372e6bb8e9921bd35de26684e521a928ae86990e304b24442304c2870c1123de0848035a4be00d46e582bb0d461a2c3448ff71aee1e9c47b8a2a9aef1e9c47b8f2d26922bfc1bc94211c2652641808a831aee1fce3f990bea4bf4b4c7fbcdcb006a0aeca958ff72a6a238a7fbc7a70d161a2492f832a9dfb3bf43ef4fe99fd23fda515c7a714561b1a9a4c61704993dde7bb8bdd0a262f927bbc5251eed41c66b6833d17550abe30b82ae9b9754d41bf80350f4e372a1eac3d519453bf67ea90711dfa5542994cc9d169e1474660515f99160cdc63b500ba03e0974805507b9fc209747e95015a0f6412c12e9014a0f7099c12d91d0a0e30a348384efd85163bf27ead3291fa941c612b907a8fe71fcc8af828b20e14ca6145828d1ff147ce21c84530896426285fd1f3217e0a1c8cf47df8fbe47448d4825720951f7e3ef900704b240523efc2650fbd04b627a812ca61b053418a4dcbaaaa54ac6e552d3aa6a14ea966cbb3177140fe7ed83eb1fc1404ea3f8df2a01b0274a594a1b94361214507500989be131c81f4ff7a022400c12c90469fd705a429a4fe99fd2095c13291cc9dfb3bf483a4fe9a346097c8a74a4b94da12145254f159c4e121470c4e95876a1042375c13f0bf6010c9f140718bee46aa01ac071006a3a54081810b05761baa77ad18d04be4522517c05300aa451a3efca2f22a51bae345868924be1f7c37593070d8d1f7e3d087a70822105c344868b24be1e641c1878d06f21f7ca7a84fd0a5e372a74ac6a30069352e08b84cf26f9289e09f8d4b195900d601a841700e11b1e3638a27200a09747fb4a2784c6095480946c784ce096c1309150806b00d43c486c7144e4c1c06b80cf01aa00d41bf82bf00e210441da837901e6042c3ef95172a3900d603880350f421e643d3878d06fe0c143738411049e25ca512c5f30bda46a2371c5ef0bea17ec92446c7944e1b1c371838306fe) (q (ReplayFast.packedGroup 6 0xe1a001c3a1073a52fc7c9843f001a3eec2f98651075a0b14109839f19da3b0401e809300063b8408a805728f61e242368faf034613846028c151bfa08f468a4057801a3eec1d0839d297e3e4c1628ced1d82000c77081dd03ca0e6c0ce81c70f120c6402b8121051a0e1c1878f0882430454049803d087e0eb410980cb03e21faa02bc56f073a0e7c1d0839b19be339c6708741040a503a001cf93001a3eec3d281e519f615ac7d7937b1f4614fc2638002801b0e741d08057099a139426f8fa31dc23ebc79281211eba07ac1208f09001a3d1ca5f8ced1f2617d4760400d84823c24021805709ca3b8426f8faf099a3e8c0908f251eba07ac35685f3075a0b141098633051208a440c92b9107e205c17a8211001a08ec13942f586320b12120c057099a3e8c2728ee10242137c24f41eb85ea2c6c78440578be60eb41ce839f0742015c7a394bf1f2618c421f8ced1d8200f4475809310ba219c43188690ffa23242128ef103d63b8412082eb05ee3d7417185db254d09064418631058a084c1c882411eba3c947d186ab022e12b44ba8547110a205c36c81450df6147c3b186112979090641f82130d5a045440b87d5048208420f5c821058a084c0f58f091ea63d743568fb283d70e741cf92e505d60bd440e405780ae123c7d1844b03d5015e31985f3058a0e44770835908b223ac17f80571e123e0c7ae43599dc218cc2f982c507221ec47ae805708964b4202bc2f7022a1ab402083ad042621744338863107e205c3fe80571192084416986111132051436c86db02fa0d640fa8eba891f04844398459087e11547608f931f5e15442478fc18bb612ea439c39d07360bfc78488731d820c34a494873824221cc24fcb1b1f5d07ae17f8f091f063d74356849f03d63f0447593071d813f0631985f3075a0b14109885d1f67205c3068fb29f0718cc2f983ad058a084c7a98f250f623b847d1803d012223ac08b86ab10ba1f5495c8817047e2cda17fc39d073e0a242a782eb05fe0bd4770881da82a3d720f5cfa30d5613340f587ab0a1617247d985f3075a0b14306821510ba20741df8e9d07ca0faca4e8f829f4f039ca8b47098b5e1c227cbc6bf05d13e1e2c993389eeb03147404f7385524c3a282c50507c53da61b082e89ec33acc5f8480d872e056c4064f5f8f7605fc2c18e809e9720ac41a40eb81d62a642438bcc82833b3c0a08f1a81d70aec0754eed84fa09fc0128eec90630a4441886a09e631c7c9cf87309e4f17242ea86f48767093412585d307653c3e1a58b729df309f405494d48d071c1c39b45f58bea1a0a776c5d30bb60b9ca104ee586920d5405b4a0baa2a3aba4a7ca0d141600ba4a6c94f129a00ba761cec328862f22761c34706a62dba2a2c4330a8a42c2227c451089e428a750c1192a953a3e21d844d22e939e622684532491392e7b481f29c6f177c2e886789bd3113401e83c32802031a682c46727c611ba07ec44b01f90446088949a99e3088484e920305e64452038c5ed00e130661a88f2692232fc41a78de88d0700ec1468e4a8ce3196432d8e5a8cc3512c669865b1ccd15162ee85cf0ce10f2e10e93ca81730a3405c4313a5964a92185caff1dce3d4216cc39f02c23d7c132c7070651097e16c83248473421c8f3917f050e428a0f8c2390fa9047608e8e791df104763d7879d07420e6c08e8e8f29863bb208ec2c504be3dd2029c21300a605c4a3641118746306207ec44d0892431205cc085226648fc2679272810b44ac26d84c5246d01563198660807f30e42c78e2a806700fc7878011030a00cc750804926460bac1178f730c0209940208745010a3f0c4319581119238da019cf73017200fc787818500660154008811d04be4c1c04785cb022215147cb40b99d8603f40ef807303e2043c0f3803f1e1e17140e38185006601546828011023a16bc7b983ad04ca207442e886704be1fc479883cb276a10444888aa901721f52132c44d19e23b0a08ec09d1ee5021601f8f0f023a3f0c18994d31dca133c7d3403f810a0044185826504b200fc75086831e6133c62d68433086a4c6c7cb4761803a557a1e5c0c9299a024c7a58bcf1f2d047627284cd2b063b9202ac5af00a601541e54111886a11c43a292ed115102761fe8010810b0214008825901cd021608e8f4b05120a1c7e08ec31e9616b46788f970c7602747e185af2b0a3cc49da8f8708e20444022810900c602141f28f7307e710d43b08cac822316b46788f9708e217e41108ea107e63dcc21a8761022104767e195810bf22f3c7cb94031a0a0bfc08e8ec3051a3f043218f7309ca37f442e883f1ec22394ac28f309ec30d5c1af82d31ec10476ac39585023a3cc2ac3c5d32b0a3cc41518d531d420994008558584b20042ac1d4cf1f4d500e0088ee5001e3b0c05281bf04ca383c7504d05822e0454a01430b8022099412c8ea101ce0c2c7e195810d0616f417f8d050c561bac7b946839dca003c3418ec2ab031ab435594039ec254247d350378f7240da87fd403220e133487f540389ca133c90453998b1e07eca0748978af64e62445c57d28051e462be94231a2e4e623c7c7910f1e1284278854d112e222a99bc3a10d1e1eca0cbc1fb266d064e0cb8192aaab0114aaa557f8f0e19e242cc8590ed5501ea03876c9ad71f3c3e586ec91e323c41a9833b1715) (ReplayFast.packedGroup 6 0x8c00d808688830edc22092408fab1ee4a5743cd82320f0442e886911061f5421183cd19b12656014802d0046006c4ca89f1876a103a4ecc7b91c5926a64d4904104c64ecc80049a9a7660984133919c88834304220926692e30edc1dc9227099a49824a7c3b9224a49044a4d135099e49d2487c9ef1d5e29e23f1cec1121e28847a389a9073200b4011802900360edc50894bb01da253c4f88a19143e25c40fd8a1d0fc611a450b80b513b2284c7c18948943f3a74014859f01ae34123f1ca190fc6227c50f4a19921e2884011801b005a00a476094bb129e3a7450c856f0aee341406b8970943f252428d815d0046006c01680292976253c4f8890f14423a7450c85b50f1e284a3f1c023003600b401494bb129e27c47a389a9142203b41cc8a1f0fc527c64878a211d3a28640bf818712e20dec4f84e9d8b3226fa50fc15d129128363368ee094130edc1dc957893271444871490f941219441db8a0d121e264c23494c0941b121c50849939412287c4b880d713262832504d4c10f72287c4b88e9d076a0edc5088481090e282448780d708ce15bc509876f11de229c20789490a2208047d44f258cf242c2770c3b708c927661da83b91d5e27640ad89489d3b0edc1dc87411d39287e7d98f25143e1ed47708f4713520e641db83b903f6163c7d785b5113e229c4598b011d393ece7a389a90d0a28427d7c52b12913c962c781fb0f720edc1dc8a131f5e34944f8817d1f66285c28985b5114220147924fb38e0a4e742978a09090228427d7ca130b1e06743ae802d00360ed450c85a51f46285c382939d1292053429781372236443c1f38a089f47163c0fd87b90a26233c9f385b49f274f548584f479e8e0ad47c94a1d8cda28727c9ca111e8e0ae450ec48514393d8e1db80d70b3e11b24aec95d1a4a25127a3cec1056e3d1c7b14f8398de4fa22a2c3b70a893dee32b946e923f2424757891e9ec70adc48c8485124d3d763df87c315093d4e530847b148d270e4de89c3127a03944064f47890e126c52c4bf792de3abc4c049bf876e0ee49854549937e25b44e480b717ee1522797c58f0b0e25fa792cb7b12913c26382939c9327196c4c94ee1876a0ee437e86fb13b23abc50b4ec19422121c4874ebb8b3639e274ec9f10e7e349450c4e85a4ee133c89b4e7da4e248ec266927e9cf3063ca064dfd8b2215e45404d2381ca293268ac52b0a363454538870514c534761da83b902b6057467d4d158a22146c9ce8a629a0f0b5c1324cfb93c23abc5314cf1978a4bec093815499db1c1c1cf8329064e07b40b280370f65339e62e83551679338600b8015036e066a66fc7b30aba015a3c0c7810ef21eca60ac5270a562db243ec87d09393016374873497f33b6c1b4933c97830cac30c871129392e963bd935496371864382949c9563154c3ad4213a13a084a546c63d0c7e1eca512d4db265d231e3698525118d23ae24d8ab0918f161c81b4899863a3d8a442cff3167204f45bc48738f921cda40ec5510b49206e3748602902f39f456346ef8b961bba2fac12b2595151e2a385f506720ccc69148158d7212ea408c7a70f321cda3d8c6e3144a45fc2f4917c8f4b1b7c37285e48ec7467439091a08d073a1494046118fa21a0a2facb79065e2eaa2a3cd13171a0d146b6451fa22a135488744ad861e1e24a83449f816211a224cc6190e0a0f8a247c44d007a0f0a241c45320f9109673c90c71cf2112c85043918e0a142a1c4d11109ba492a1acc46129bd0c4e02083c285ff03bc21642f58d5a0b4a166c305060246aa165c0eb174909d683a81a321b509ce2438bd28487558c1f142418e0a1cda11fc2b91a46121468e423d867a341a11dd3c3000901e611d807700f22a3211dcabf00ea2d22114c7112509084e678918083e31544a8a41eb8eae0dba0eec313276904865fc8abe822319242ab842e819302c4326828080af1af425d40558b063cba029d51b25ad00362e585db0de9000e08e82c5075a000c7db800d292a3d1c02a803d01220324770811105d604847ae8115061e3eec272805300ad0486006879d073e1eac1cd8f7b0e66238a088c0c900aa02d40018fb7073a07740f2839b070a52cc1c340c980063edca5c800c80af530c74e405580063edc00693c91d81003604f80031f6e00343c3805505d651e202ac0031f6e52547a38f09050e00343c380430bf608a440f87ef00aa3ebc22b8bc1290e3b840ce805680ab3c240018fb7292a3d1c14385fb008608a440f88650fde2064434800d00aa110480694cd09060f0a02ac7870bfa20547c9400d9e12003478488111d8100360018fb70f3a0e7c3d5839b292a3d1c39982870221000e1ce839f001a3eec0018f5d1ef63c943d883cf0d763c247d184591dc20b8c14684cf05d6153a001c00300aa525c7844057873a0e6c12140559022000e0018f470c6617cc1d682c51d82116401e828b0122015c7848055033a521c3f587ef2572207c13a8b37024208a202ac0031e8e3b0402b8f0901220a2c01e84590c6617cc1d682c500aa4ae413a8b3702424b9440f881b0fde219446080c90786126432f412184260b341658817047e1f5202ac39d0736206445f822900aa0bac3ae838880af3b0401e845900063d1c0068fbb0be6015c0ce839d07360c3c1c2405785160e741cd94870fe2231c18780550eba)))) (q (q (ReplayFast.packedGroup 6 0x11cc0a989e106763d1c3f18a4d135e1a1445988a70b6a08040754473834e2034366847329623eda239c88f1e8e166c2b793fd1096223c7a38473140633644d64473830e223c3f1856f0e821b343da92690eda080c477884f27a211cc15d8918911f1d04102926889e7239c9a041cb834e20343da8741072a149c1da83b91d5e24040a98a6914c6061c52681cb11661a144d793091e8d072e453888f109e16d49e881cb08e213ca480c80d034e1b341da83b91d5e0c5c3da8741120229d40c3899d24d21db410288e71e8e21146ab89b0920320340d38e110df61b343da874124d21db410288e71e8e2c04425c9b30d0a294a406c59701ca069c1da83b914e626344068eaf14f2212c5238e111d762a02425c0e5109522ae2b78e791bf920360728597131a203473c859b1ea5212e23d8a60901b039454089ef0b2e263442581a717ee29cc1ca87bf0ae222ac44f88af101a0cec7a3480d901a26e2455c8f90402259a425c3b707721cec3a38f0d1501165e2cb80e5034e29cc0be939b12cd20363428a608b2f0674797859712ae165c0d3899b101a26bc1a98f46901b34740fa817d28ca212c6fc8a4c8b2f069c3da8741033a17842e780e50dda00b400d86cd0eda239c422835b059205347d993b3062915260ce8f82883f107c2cb859314e5107e5238595147103960728e9d137e15bc20f8549077235149ea85cf0bba0edc33a90b10b3f24ac51a45498a4e0aec98487e2883f03941dc8d451d3a107c4bb84931205107e0728e9d083e24542438a34883f107c2a4837f0fc5107e01683b901ca351400d814d083e28240bd81a70a4e17842e783b50de6253c29a8eaf0f7e07ec9c988a1115620147c389c3120d15261a881a6883f03944df856f141205ec1ca81a70a4e247469187bf259234744ab4197876e0ee49149263099e44820a9c1a7076a0ee452e40e5834e107c07287bf0a4e0edc0a98a3d0cda294c243892308d23d8c23280b5130a15bc0be819682a711ec52940e5883e03942cf87e30576107c072867f0b3e1f8c40681a70a4e178401685cf00360ee41c0837f0b461bcc0a993850da21524483480d94721be615d84931239167e33f8527275e227c44a86f91a86167a37cc1a7076a0ee451c8e1114763abc19d89da8cff15c42b98a388b3f069c5268e111485039620f866d034e149c1db80e50b3e25fc3ff85771142201423480b51f29167e33683b70b3d039633683b701ca167e2cf846481cb15c40d38e110f7e1d1c1ca83b50772039450e897b13023abc4b7833b1e8e25ac34288af113e23e4100893081cb149c07293ad1e8d039629381a71c2219b41ab80290bba0a144ca8a0d03f6069c3df81870e8e0e5407282bb0cfd039629381a70ffe22ac0fd81870df226b44d880e5101a24e237cc1a70f7e0e5429383b50772038ca5781571202277434289cf0df2381a480c5270ffe22ac0fd87bf030e0e5437e880d139e1a144a9467f9232241448f80ed0d0a3ad4480441f834e0ed41dc8f5d083e19fc5378a7d1c2229dc75789e9124e0cec7a389b50d0a2962493c3b50772384453b8eaf13d21bf43a38571072a149c4e788af1312227c47c8203143e249a33fc41f0cfe1214529467f834e290433f8681149a26b47088f4714870cec4ee4a419eba126c52084851485297637d86fd19f5290e1ca81a70a4e293470889dd0dfa273c50f897a9483121448c4a0da75a1f8a20fc41f08f624aa501c67f0d0a26d24c5c3b507721bec37e8ef092571214520441f94b2124451a41a7834e290c23d8a5c834f069c542848514b9069e29383b70772069c6928e9d14062a243dc841f0b36262c0fd817d259e38b4328912a883f069c74e8a890f720ee41db8d251406149c73c898b03f6107c96741a794ba29c42938029076e29fc2b881a7141a2a243dc873f1a0a1194328910911de229c9c984871316035c49551098f721dba506ca0d034f29fc88b859f034e262a4b2c4712211069e538857114ba149c0d393af0fc6121c15d892a834f05fc0fd8a710ae2228440289650cda0edc0d3912b816a11a288bca7f14ba169488b8a8914e215c429383b71f5f035c23486511f5e446e3dc93af2712506288bc487125544261da911d099a44224b2c13712c9438e1da83b70772447c2389116a14704d421e509d8902125452c47ff8f7e1ffa7e1c0831351269e1ca8399134d07f60fa81fd12052fde1da83b90df62fda7ddc08711253ede2f085cf0bba175c1da83b90df61bf43a18eaf12813ece7728965069624f27d7c2bb0fc53e4e1be87e292bb0edc1dc895c9f0710cc2e785dd076e19e47c949dd876a0ee44ee8eaf149d247e1da83b9123d3c261da83b902ba056c4874bf78dfa243a4d8c3b50772269475789b08203038c0804a1d876a0ee437d86fd17ed230e34288c2932b149c4ca93b3135200a450e4ef194ea3abc4f34ee1aa322282760cfb1064934562629232946312fc8854a23890a288a4f8c3b50212224a203c407243d149e68a8ec10a223c242938ee113e214ac5184ee1876a103c4a545278a521444784852712c93b0653185e10b9e17742eb8ec09a2b144c68a89569d8314943a14cd98d022962510c39307323d1c4d04a1d9c1e1fca50cc1e70f65285e188838e94271c1c193486d87ce11c4247886d1de128461f383fd24ad26564ca83e51352) (ReplayFast.packedGroup 6 0x287c19ac119005a008c014801b1299072e2938023003614ec7e140e5823201740d38527076e0ee40728a3913f629cc69287b514d229340e5897f0b4a119c05a945683970ee41db8d2514d215d42938487090a24747d78a6e832f0e6446140e583960eec26783ab066a03940cb85e10b9e1bb402e802d00360ed41db83b90b4a34944fc8471029a44721ddc3ab066a03940cb85e10b9e1bb402e83b5076e0ee4929847108350eae07281a70d9a072c27284cd005a006c530814d21c50cd607281cb0bc2173c376802d00360ee419a83ab098e11021d5c02d00360ee493c84e1029a44b219ac02d00360ee426f84cd09ca053489340e582320cd41dd80e51cf2065c2f085cf0dda069c1da83b90b0e496c93c84710756128452943bb876e291c23380d7125e121c53040e580ba069c36680e514090cd60e581a70ade0cd436684cd12ce2fdc29383b50772080478488f9114622342788341121d0cd60cb85e10b9e1bb40d38527076a0ee419a927524a611c41dd8534866b0cd40e581970bc2173c37684cf087e0ed423881c322390cd608c805d076e0ee41de41cb823201741db83b9066a107c1de8197034e0ed41dc84450d9a2a040e584732431072e36681ca888b17842e786ed077248e41db83b526ba10fe52984a10756069a20fc335032e17842e786ed076a0edc1dc8e79087e0394923935d247214fc5294335832e17842e786ed034e0ed419a841f087e1114366898d1f7e15f490e847388e22982222c3b9248e48e429f89850b2a3efa21fc5e10b9e1bb402e81a7140a27fc366857b248d107e2f085cf0dda01740d383b5076e0ee46928a0513f21b349ae43358bc2173c37681a7005a006c1dc833524721b344c6814d12ce04dc88543358bc2173c376805d076a0edc1dc833526ba106e2d28d2513f10eee27383ab93ba0d044a94335832e17842e786ed034e00b400d86cd09a229840a68964832f17842e786ed00ba069c1db83b9032e489491786cd140a349454081cb894229e41da83b91d5e072a0cbc5e10b9e1bb408c805d076e0ee40cb833524ca131c1dd83ab077b166c69289f4875717842e786ed076e0cd40cb83b924ca131c1dd84cf224607041da92511f3e149c93385a108d219440d383b5077214d475781cb034e1ed41d5894113ce0804a80938911f10eae0d387b500ba1bf41a0895312ba11dc45a95008397072c4b34335834e149c1da83b90d9a25c44b385351d5e072e1a089ee832f00b400d83b70772065c26684e5029a447a0cbc5e10b9e1bb4016801b076e0ee493284cf029a448a08cc119032e0cd42f085cf0dda10cc02e81a7076e0ee40e58d250b423d4c1dd86cd086a491a0cbc43300ba0edc1dc8197039634941bd85a2839711ec4fc4197876e4d441d5843300ba11ec4fc8197086a072c84f419788f601744fc83ab023200b400d819706f605321ddc3b7077248a493184cd24d50eae08c805d0ade15e42c98335137e27fc1bd8984866b10cc20f8591115626320e5c37b27a9054e92190a1088a48aa08cc11914e601744fd837b034e054c53787bd023229cc02e89fb12fe0ee41db8d2514d20dd43f181cb1335054e4cd81a702a61f0408c8a7307720edc02e89fb1a4a29a40e5837b12fd072e0bf85811ee9054e37c87e282330edc219802900361d7419a81cb0756054c3f182bb0232036c858415380ba27ec0a981a70f6a0eec19a81cb075629341de847f12390ef61c98a4d07720edc6928a690afe1cfc15c89af0d0a4b6a1d5c97f0eba11ca19ac75d0a91072e2f085cf0eba1bb41dc83b700ba27ec6928a690afe25fc19a80e586ee54d202ec0e50bc2173c3768597101a069c3da81cb00ba0eaca9a858b077625fc2938f9328de4e249d743ab88660eac1dd811924990eae219843507560eee32d899a87570edc08c926e866b10cc2e785dd076e10fa02ec1cb101a17842e780e50dda0d5c0d3802d004600a42ee83ab0bae0ed41db83b90d9a164419a82e9111e3d1c142825300ba072c21980e5083616aa08cc5cf0bba19e202ed26b24f2491c92d921123f2473c359811907760ef4309863b00b9106e21985cf0bba0edc0e28f24866b072c4068591034e1b342f085cf01ca1bb4016801b07720cd420d8e79088305349c2441b876a0ee475781cb101a069c36684330bc2173c07286ed0b5614d429384410382253a19ac317039620342c881a70d9a1ed43a085e10b9e039437683b7066a1bec4c5818709e648bc20d89dc89e710d49e8889511ce112c3b4443fa4d6491c21f867925150cd61da83b91d5e20340d381cb0bc2173c07286ed066911ce0e28544866b16443da8741072a0cd45298473115e1a144d983511e8d11ce36687b527e90cd62c886cd0f6a0cd45278d43112a13ca19ac5910e820edc1dc84a1112e48e49328895087e239c3b441cb8396165c0d3880d12fe1b3479787b50e820cd4934876d03924a8a19ac597034e20344bf888f1e8e25ac1368968839711cc73c880d034e19fc4258a690aea072c4f0833506763e4c4e2484b834e20342f085cf01ca1bb41db83b90d9a161c9c281bf08cd19fe73c880d0bc2173c07286ed06ae069c01485dd147228f433f86cd111e3d1c14289ab23f209b44cc447388e620340d38a390d9a00b40118029003652c44a644738ade069c40687b50e820e54293859b0396)) (q (ReplayFast.packedGroup 6 0x238c1bf837d0df31bb498646d1a28209748b146af864a50840f0879f06dd19fe28d93088cfb21ec24e46478576238a31cd07704b24212312c03d0781188e4ef89ed13ae50e449f4613858a097478845e184ba00422eec7050a5e520a2ebc21b043a098c12a9083050e46c22e7c1e51431105629a84148a9b07ec2a644d583f627621dac4d50769167e2f9886c8b2f1f446764591858a3e9a2c0c8d728491516153854485bb064416e457f8622472a282c6190a0915ee0938f6880e317ec038425f82c2097a2bcc70128fd03de00d8297030e03da2a6c7b9259d152e1d18b2c8a9307d45bd45458c8e4b7a278c3e528b113be35c8e548827178c2e885df0bb2104a150d427262a0a82209c33d12690f2e41e889a877708a429a420fa1ba0bbc8b7418789de061c34582b70572083c48b890d08f608143e3891307761f3c35383930ca224b41d2885311b20f2c2c3891a879751bc84584f087770ae415b890d06a224a2107c4ef030e0adc243820e87271f2c9f9420f941e0d3c4a84187830e083c5198485147d083e248847b14ad07e64a3851b1429061e0c3820f093607e2107c187124a121c52b41f9890a245a0c3c5d10bbe061c0fc867309de0ad419a838b01ae166c23741f9830e166427780f3079600d419a82b5070a035c103818f0725061e27782b5143613bc07983cb0f420ad420981f9041e035c01381870ade34121c9c02b003222e2107c21f043a31120c3c4ef01e60f2c33e841307761f141c98433041e081424294271a5a23fc52889f710ae21443118625030e1d1c4278845115e2294982835d0d5e403431d9386877729eca138857114e257c5888a4a83f313bc07983cb143615242a281f9077629eca13908b10ae2a1c40480351396508c53643bb83f213bc07983cb0cfa34b431393cd10ae20240fc9309090a14445288a5b21160eec52f86e71496508c4e0454592f212144c3441389de0ad410c821b0a8a02d408480d708263fa42a4c549130615c44be45498aee162453344138ade286c209898714f605fc38c4413a84e215c242880912f2104c52845458ca2009c2ef843108d1149e01a838489e7086c36344f192420cd448544ef926e13bc19e89a289df087c10d8a13136e0d5449b44d18f6e3dea19ac1990669130e34682b283a309b434081d10d4112fe09b813b18150b7616e836e88ff0a4c23bc82d109111ce02085f71c85111600d87cf26c5110615182be887f2de432b8b7c883f1cac39687b288374bb41e143bd89362b621ddc7a70f321cba1dcc7030c3d0ede89288fb132625221dac4d9098648ca1d5c4d509a612fc91c4335843e08743ac836e805b14ec57f4029860a1bd2011c7072905006e01483e50046006c1da8fba805300a4016894b076a4de420843338f0a19e2014c02d0052254c4a083370fc60aec1db4029875600a4383802d0bae0cd41a187cf05720ccc49e4335805a0cd21dbc48512c10eae01687e305760cd64b0848512a500b619a802d0046175c12893b30d8d0cd619a8527005a26a41da83b91d5e14ca19ac02d1d290cce398830528410c6685385330e6900b6016810906660aec18c43338bba0edc2e783330cea19cc3c5846686670edc85884690b3d00b69bc802c810711c48c6402d8a4e00b44d4405d8f9254ca016c05d010600b418cc34f0fc500b601487070bc200b42eb83a30fa23d1ca1082e703fb0c14398408386320d3c7a387e306fa01744d38083005214bc29381fd067a27544f2890913c226944b7815d00ea038c0be81370fd10c661a4833d1379020e18c93b32762008c00d80830d8d0c661a78f46839f50ac98241cb9faa52020d5c40523d501761a7805c823315d498440e58e0e0caa02ec7e306e603944bf87e306e6039408c834900b9069e3dc85b480bb07d41dc83b71a4a0ed475780290e0e1f8c1b8805d0fa23d1c2eb89d113922684510898f138e160c0bf815d034e241c15d93b128420cac1b181ed282654f20d3c0e318de06aa08cc33d13c103963f1837100ba0ee41db8d25076a0394757834913a225b44e489c703ea05fc467889b10162dea072c5e100ba173c37a802d003605347a380230bae0ee4172825321ca0394199831912da43fc09b90fa81cb178401682e500ba173c37a801b029a27bc4b789bd0da604dc88382ed255e437a014c02906aa069a02ec3750fc500a608c8335005203940d383b5076e0174208862712c219b4084846880bb255c0d38029066a039450f893103f63a740e5802d003605347db83b507721ca43689125127a14d41bf8eaf13d500a602e894501ca0dec07283351d3a00a40e58a690aee25fa0e5c5710b122612014c0e5066a3a740d380290396149c3df88f92726080c48141cb834e149c53487ff12fd00a64ab81cb00520174250895c8397073c07285e10b9e17742eb83b50772072a0e7c05d128900a602e894501ca17842e785dd0bae0ed41dc802903971d0c757837513d500a602e895d1146149c44681a70df613c40e7889f112a152c2a68639039613bc273811907ca14d4293802900360ee49d9919108e203641f980932169072e29384e7077214d49184119823200b40118029003625341d580e50396288c516866d0775072e0e583bd01ca19b484e43bd876e27c423443bb805217741dd868b0a760a044ca43bba87a03921d5c1cb01ca) (q (ReplayFast.packedGroup 6 0x542477b457d8bda01041e341e7a5a201045f7412f839e04ba0efc35129c1050618386c6825f079c2b787a30f3616bc2d6878d03be4f8c01284b7025e05044818fac8283132446f412f8f361e8c2b781e70f1a1a543368847025e1e6c3d1856f03ce1e3434a866d0aee05020f3c12f0afa079c5e8457d8ae216b429fc5890b0e315a0efc12f03be14fc2be84710d3115f631b857d120914fe7d084c90a7d24162d68589188d1a6634c84c91207131c7be453f9f22533c29f46998d32137c524853e8d333eb47668f8e8c6f16b42b88c468a7f138c31041df825e079c0ef8bd083cf04bc2d6858f291d077e34a866d03be15dc42341df8d2a19b40978141989e1214621412f8d2a15bc0ef81e7025e071c06b8905039e240c4848141039e14fc7d082fd120d14fe34a856f03ce077c09781c7039e1e6c3d183590f1a1a620e7c01104ba039a0a0c1cf1216241434a856f03ce077c09781c701ae14fc0a089088a7f073c48584190d2a15bc0f381df025e071c06b85ad121a14fc31b490d920a15bc0f381df025e08ac0e341418b5e16b425a941f0281242e483856f03ce077c09781c70996240ca6983071e0d073e48589050d2a15bc0f381df025e071c06b81cf0b5a15c4486822315b924362b88905039e16b424382231a7d242e48389050d2a15bc0f381df025e071c06b82f9121334ec2438ad8920f04bc310490587061a542b781e703be04bc0e3869981ae1a62481c12f0c42138c2708f7c82bf1ccc5ec412f839e17140df812f001e3ac434a856f120a11b40af8ec892030054012815091bf137c7b741cf839e16b42c3857111be31ac4808cd10702324246fc38311bd24060e785710d2a16b44808903068e333a481c5ad19721eb42428ccd0cda5592480c1cf0ae2161c2d68cd0839f16b4661857519920e04647838318d21f1c1bd8c85040a0cbc63d81ed0f520ca416481ce91bf161c2b88cd08d331a642b885751c7e121c58f46998b5a237c243869891bf2c642c38b20908f16b4a918e388a7f3c0c29f8f068d2b1a5446f4395872a03b44238d5691233b0c6e68ba1069a346a34ac6950706240234ac5ad1122240c46f856f120e242477d81410d2a3c1ca5a8bcf2636131c78b8ef31d620a2c65541418b5e16b4a6795091d320502484c1df03ce08ac2e281c6920f241c2b88223195d241e1118caa920b077c0f381c71cf604bc00749039a6615c46984901912216b447d46958b5a3c1c77d86951e0523fe9928bc30a4a388a47dc8fb0b0e15c471848f991f231042ba8c3a91f738ac2ba8e2491f315dc2c78e3091bf22442d688df0b12552246fcc3b0ae230e246dc5db0b9a19d246bc7870ced2246448843711ad2246a5a889091af11247b648d580263a8a467c6ab0d5a3dbca848f54912316b498d88911ef2116c75c489188aa115c76446139122184a461c6a52ad522e6865828723fd22d6332866b0bc522ce333866f0ed922be02293f691571ba437085e2914b0c14172489b87c2224a44bc74d11a9223e8ab828b22dd223614591ac90db1d9c353486ba25e4a44887418f84da550ca3241458b36063c0a2484fa72a3302425c59b01a2109c233406980da01a241ec719038d20360c481c6828b081c9c140018002002c0a247ff90d60f4a3f4c05323be3d42246c5f70db2553446d848d1b5d1e96067810e8c2b18549f0401b80361e923f2c01b2aa91d5600d87548327006c0c94189803606223f1c01b29951f0600d8f848edb006ca724769803634da3aec01b2a5d1d0e00d94668e5f006ca2f472980364d6238cc01b27f11bf600d93b68df3006c46f46d180364cb2357c01b263119ee00d93108c47006c95445e5803619ea017c01b005d178e00d85e48baf1174a56402b8d82154c25e4019805600640a844138bae060c20945d9902255922ebc18313220cd44998355133d0cd610f821b14250906831824122a509be2f987e484830a2c8a041f9830e0a5c10f821b0bb20874357418384de061c19a826d0306090401082190ba2177c10d821d00321b1c040810903f20aec1b8837f13fa250c339851b0fe507e610d8219229a1bf40fc83370bad09be0c3833504da1bf4137833d066224ea2ebc93f0a36278a19ac6d10032008419a80810212175a19ac21b043a0864aa88a071ff1060e12080210432086c00c86c70102042404385d7081a1be40c385e300561b4413686fd0e320de419a8371097a060c311471993a60cf44a146fd830e0a5c10f821b0bb208745098325284207843cf836f14020d544a146d18432086c10e86d08df3086c10f86f914263b944b1834b12751be610d82190d8e00640108087081a020408485d70482178c0159365030609be49f83491375060e0c3821f0432086c10e823722a245048a19145228e452c198826f04da17b430581828483061c10f802b0042086410d801904521be436382410102042404385d70a5e4fbc37e82370e511bf62e885e30de62f9c772895484831be410d821f04521bf41d482410e523b9438c47299dca24fa37ec0190042086c10c86c7010e087c1148187052e1bf237cc21b043e08a40c382970042086400c86c7010e1be437ec2bf0bba238a37cc6fd0752090437c4719867e258a37cc37d06fe178c10f802b0432174400c86f88dfb086c10f82290bc600ac01082190ba2006436380870a5e) (ReplayFast.packedGroup 6 0x4a9c45a3800228922c6c0011519153e0008cde80af000402b448d80021e0221cc001113110860008e4a883b00049fd43d380023be21e8c0011f2d0f26000933685b3000416c43c58002221a1d6c00129b50d7600086bc85630004a8b41f3800254f20e7c0011161070600086be830b00046b7416d800250ba0afc0012875052e000944e827f000438c412f800223da05dc0010175046e00082b081cf00043a5409d80024daa04dc00111f9026600086d0812b0004981408f80024b0a02dc0010235016600087b2808700040f940398f6a4cc2019c0010d7a39fa008c513174d003e3c38a168017000403483de8013163447c40018002003c000800900163ab4a6783c91d9600440c280e704b23ac2005c095000200e41d6841d025e00cc2d785ad002218840c285ed0382168c23193bb023e010c78189071e2e3bdc00586b310e214cc21c8efe8087004420e82590bad002e0008039120e130478540098012002c20e8045025e00cc08487a925ed002e00086208013000475680090b8a3ac2004c00100121d9476440098072010c2fd812f0066000475694cf1d7e02642d68651089623842a788630512232475b869d03862f3c765846925e625d2000c01104ba000404a812f0066026c20c8039008200440af874510c223042f680e700123f3476592eb0789002600885bd00720104008815f0e8a218c46487212ace1aac09780330002026c01c80410022057c3a2885f0fb217b40b6809d013218b4246869b0d5a1a52000c039008200440af874510be1f642f6816d013a00040048f9d0d3618b438a85e101ce052c7d04009800200e4020801102be1d1442e88690fae05b404e809900161a6c3138059088e11c407385bd07a63f34004848d0b86108a02cc01104ba023a005c0010f5a1e6c3538039008200440af874510be1f642f6816d013a18b40058355083a2f1c234848702122a7a005c011013a00e42f6816d0082057c3a2885f0fb218b43d6879b00021a9c1aa8bd2800310740e794c30002004412e8e6b00720104008815f0e8a218c464885d10d21f5c2f6816d013a026404780e70b7a11c478d83d30c6e0024005805b00b23ccc36d84210faa0f02000c039008200440af874510be21ec43388210ffa217443487d702da027420e8099025e096409f808f19ea039c2de847107a20f4c004800b00b6016400083f308420f042e1817f0c1e39ec05e849d0d3e189c246851b1cee4b220e7c01106ba3c0c12c865101ce073c00885bd19ea00e4020815f0e8a217441f841d0132153c2d88e7b050e3d0c32186dd11ca3d641ab8e648b6333d4307841c82bf00e4008841d089a10d42d88ebd02be175e3078cf482bf00e421a844b0b623e7420e82592986057a2d8c039089a112c09780330136025476441cf825e00cc2d68fcd0bae3e820afc039086a112c09780330b5a3c5c2eb8f02813b027401c40cb962a387c2438b0c807304bc01985f102be118c75c86990866032c485809900221d9401c86071df6073c07d85b1050e3cfc32186d504fe0dc415f45b19e3a16c20e7c12f006617c40af84631d7200443038efb0eca032c45f8f6d039e3df416082970c123cfc36ac2a30da9181e2f8835da98610720afc5f1025e52a401940cb8be204bc01994a9083a057c7b888711ed617c400883f129863bec3ff8eb90c0e22fc7b6843b0d3211c473780990b5a19b41ae85b1197232fc40c881f0f721f5c3f788a90196016c02c94ae86bb17c4332866d0ffe10740af8f7110e23daca618efb1d7222fc7b6865108e2242c1438f3f102604bc2d693091ba637643dc873f0ede23bc47388a7108a16d40e4931d04020d741bb8b9490270adc1b8827e8fff17c4097803308c61074399c04502124d1406d45f1883a057c7b888711ed622fc7b684710e66073c7be88cf1ef217c421c87ad0f36004435383f1121110e621c863108e21eb43cd83e500221a9c0b6869b14aa204c3ff87e10012108a45fc41d02be3dc44388733039e3df4467812f00662f3c04d80951e7e3de475c828b0c6600440b68215117e38ba485c0111216073c7be85eb02da10740af8f7110e23dac39988cf025e00cc2388f6d179e026c04a8f3f1ef23ae414584530d360854753490b8132004420e85af0b5a34ec69e8f6f299e12d476c85cd146e16f20afc1cf0a22057a484c69b1bfd1a6604980910d31025609780330b5a0252483cf07299e3b3a482c5130a4a2eda46fce050a362ed23d4c01d280917de2fb88de883b16bc3d4853517b2107474f47a9839e1e6c3d48730920704541e04733875a0ebc7b5415f8f3616bc3d4815e83db004c987409981320bac008818505fa1784073932304ce3aaa04cc2eb025e00cc04c91cb1205026607387a903da08d41958733025e00cc481878929a60bac2d685a50c4206740e282f905de3ac47838ef700721aec41182e31e2e0d7c77d8ef3099e0a2c04c490392063c6c17e8ece92070be417d8eea8e671ea43cd89050e624dc43d489050f36240c39985af17b12416097869d0065240e7de82fb1e15237e17b91c683cf4b4442e883f022a1ab473185f725a2079c431834129a1216e0ba804117de216a423c34906862e7a3d1c381058d08ee020823a878301040a3904907811a667b68bcf1e7d18de35586ad0c6e3c1a34ac5af0b5a3d94a648faa8c6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1094064848f0cfa49b24f5c28d0512279c0648263211d27a6218855908dd23a64f48893136216dc2e48d5300920f9447449e9844227a43b283f123f60a24146896893d303244f3c469278d25a63b283f1211d24a610293be90df11c424e886f201922061aa834f1b8521e62ad85a48fcf08dc6b945f79efe0fbc1fd90968be725a4494441ba1ee476c8f385f723fd09be3f98e1312f61c44773832a80f70e7c2f1893903825082003c257083628bc137917522e611c424e8879110221a43f3800700f5167e388853488373fec7ff8fd10b3e3ff212bc225044e0a3420d825720fe41f42f9908088373f647ee8fd308363f6a1f9c47101260fca2f9c4710be52796146919c93c7099c13091fb13c341d4145916293bf09f449383d293bb42dc8ca828723dd276e1ed83dd07f31724a7741ab87f206ac14583ec93b308b495885cb002a10b24ebc30113650db61cf81690e22010c1b6805893ab4674133900093a71b1c309809d049927461809420939f0c0419449cb8ef618fc33c49c98e0a05aa2dfc4ed0b7d271e49c8328938b0e2ca63838e938718fc3ad49c1815a3a424abc2070366034c0e7887c8ea70dbc3a98956937f0edc075496f927a44e22fac5f525ad025604a896e825b04b41e94365853e0d94a4a80ef008526f61b4855b19c126ee32080b2886b10d485749b988d216aa4dbc7870bfa26d62c6867284a74ee4398870704a5269e32589a693671d6477449b198c23ed48c449af808a3a942e245058a0a13fc20749ad875a037a2efc66f0cce24e22e8c5df0ba219ca119c7ed0b9608ca493c01d124d26ae00083e293534b5c9eb49a786ce09fa4d2c35d26c9268e1b7838a910b3fcc4428bdc934342f439090c0933f05143ad46378fa218da4ced3070b9250824cdc6ab0495266610381c6932b198c3e589938cd21dec4c8c93900b1263e3cf8363065126361c382df1895262e45587309313019c12845278a4e0e2a1fcc3f9207e1014a9f4987a56208b400a9528930b243c021498381a621f24c0c981082124b61159489260e0ddc4964981882e14bca7a497f8e0e01724bec7c903e5241e958822d0026241a4bdc51129d525e604e825092ef016404e893904a10fe684b90a107f23f624bac4e10d3125c634c84e5270925be3a985e292db1c2438685e292d715d488d496992d245cc1fa917c92d310041f4918892cf14ec853853280230044165851b1bb525961eb861e92c7121c6e340118a4a0042463c201118d25860268e7092bf0804549495d80363f224abc7570bc525562428b0e8d07514434149538a661f248534951899e139485d494f86ba25360a593649297415c83084cd20b1252632d9446928f16ac40e8468928b377c5ee83391b1d250e72e858f18a125062c38c5c927f1394271923a927b136c26e84d7248d24ee2de83de92731c3c38585e2926f412c80f8289200924d60d884208ad7064c2b5493389f64ed2498d3171261192632480589263124c5894279852e061c1af827911560c52497c64d26b622ac0d7492d8b9614b2495c0430e1205aa494d19d22f20fac8c24927804a05aa492c4ff0a710d961b280ad0a8504b61b2804281ef078c0f480f7025a4c82491cff3110a03aa490c77b0f06016248fc7ed0b964c1a48ec83d00851c4e27d8712923700d4a0843ed9e923a1c81983eb207506ae80c83ed0356406a1f6c3eb07da407a3a4c6790e92178a48cc7cf1156245e3b68730922b03140608aa8922716342468678921f104427e8416921b4afc858490b8f3e017206cc0a301b124262ff86b0920f172412848fd888e19ca47cc17702e244ca47bc235058a070418f858d0bc523463888169075a1cba43ec2510312188c02145f38be6112c43e88d091df120457948e58f3e1e5439843bd877a3522467d36920dd23260b58042866717f4199467d90be11c433e44478eda026220dc41b088d230e1d680da917f520c39a85fd0ed922c60858103008522be0bf873f280d04d609a88af151e04f454548af826e04ec553413595322b6409a8aae9153204c28b8b6c913319ec3c644f189e24caa443c38f1e520c52438cc15016d218e00f84bc9033125440c45658eaa159241ec12302d520867598fa51ec1207e6eb83391b1120662408d8689e313c42438c9a902734845ba83391a211ffe0e082e48e8b1d142408745092a35023f7c5630fa91d963b287ef21560a1c8f647ef85120a3484441978f72065a3eac649086115862b085ce8f67158c21847adaa3e2bba3d4c7a9092e542a3d4cb05090e380a3cdc7550ad51e063a6819a8e871d0c01784bd019e1dc60c9842701651d96835918b0516456a3a5d16120e60a2c8d247459a5612146944719832a064401746dd815e10ba36dc743021d1b5634095408da3081c0af40398b2a00e235fc6cd0b2a1dc235ec0f705651ad615180c88d5701ac03380428d3f0434021469d86d6010a34cc6990d3a44b426f910a8d3b131c26491148d333b8c89c4695815a010a31bc7070e6118863a093988c2b18546518c990caa329a30acf011be6196c70b4609885a10ac32485688c0f17f4411800d0d6a1adc2d786728be31c1429787368bc318641ef406980d205dc0ba8fe680d3435c8004001800201a22ebc00127ed171600088ae8b7b000430a45b1800220f22d7c0011185107e000841e8b5b) (ReplayFast.packedGroup 6 0x90e2d28d0481db0e74021400787da090c00387cf01da01346cf873085431e743d786a6800f090c1f682b9000e3b9c07693070b92191c7a8832b00da0f8a076c243021203b2121c3ed0542090c3e786a70d0e1a24398843984321804455822c87db1e5c9cf42438542090c003843913b614d420b4243800e01941f694f50d4e1e5c15085b70b92150402494a5081a090c15c864713a24c8a1f6c2a10b6e172400380650a820124a52840d04860ae41f645a79f1238a2150c0ed05421e9c003925f00ca1034a7a88110c8e05a415c80071dce0cac32342a18572001c1508008893b174c1f142a185421a9c3e787970572001c773849d081a191c3f9832b02d22f62293c38b071e128e16b836e893b1a9c00394a70f9e10e615c800707db3b9c15d8f5111c50a8635387cf094503b615c800700133b9c363400781da1a9c15c800702121a2415d800904564c1c44984110c021e9c4e88fc91ac5002615c82bb01da1a9c00381090d8e1ebc085889d0d5600749a481650436040c34487a712ae149c1b09420800f03b435386890d0e0aec15c8009000e10e41f682190f4e0a8480a44398012001c07686a7057210e43ef4007801203b435386890d0e0aec15c8693000d10e644e801d29b218c2003c8930822001c0c187a708720a860f6898b054110e6a9587a7065646da12bc25b2361001e208889301f6095c3b280c929b211a4858801d1b7622741a7800684af03ec318841111260324a6c8469216200746f5889d08e2095c32e421584ba454a004c009057203b4353909b0f4e0aec349821524ba42ac8e19221089a00f430683fd0bda0f0c42f82590fb2462c31693230e2a10e210ac2b901da1a9c34487a7057608542a087311175085600482b901da1a9c84d86930f6208548fd82390c160fc424e87150c5a22f4432848f0c71127610a800923f60ae407686a70576426c11c849d09cf098c83b449d889a1b2a10ac7b1001203b4353868705721a4c07d80c92162085433e860b09461c5431688bd10ca21fc24e84711e8a463a251c2b9019242c423482bb253910e601a85a6842b0f947694009857203b435386890f4e0aec00485411f9222ea004c215057203b4353909b0d0e1a4c21c87b100121c54251906b2312451c8b9860d11d1128e14690a904b241fa10ac6e30e2a0ae407686a721361a1c34988c10d0a21ec1d787b1210e2184225860b0c5a22dc45e87d710ca123c6569335077e418c832804125f2085482884e709461aa44674685857203b435386870dc62304367909b020a04343d782bb04d60324a6c8469216202b43428043081e14bc49392a7142523a631693ff091d230621c887b8a823f22430c9e10fe30a24146908e8dc70ae415d80ed0d4e1a2400487a711751a163718dea80131a4c15c82bb01da1a9c36787a711d2002473982b901da1a9c34487a10f4e0aec34280c911c6104ca1087f1131a3aa437c47f1860a0b6c30186f88d9f0ae407686a70d0e1a2415d86cf0f4e1cc4209801a8d9f00d4991909b0d9d1fb65ec87f28d9f27ac73986cb8d0a03244718f5117b227ba342c469253910e61f289b105120a34769896881db0aec15c87970f9e03b408484390d0a10441f686cb04c2099c8d4468587da10448258d6304c6401c1158301133910e615c82bb0f2e1e743e587cf01da0424449843908221b2c449841103061a1436788b10fda358a367c4111ac605a4367897b0a72112c8bc46cb8d9608aa3f6c32903660d841c546cf8eba4a72365c301133a358a342c2610512098c80f44398216040c3f685d3123e51d4363824d0872508232ecef51ffd18c64f181ca84df1c641c540ed85720aec3cb87cb0f9e23a4349800901da169ca95841104de46a413390068b4f23a44f6800901f61ec48bf91a920ee462c01e848f089a182c433885f0fe21f6443d862d093a11c48c780c922ca0244063819d071e0e2c4718727251e27ba076c2b905761e5c3e788e90b4e54ac208826f01d90a86208952b04df358c1958329060207b611692b10b9207b2076c2b905761e543e587cf0f2e23a42d381d701da0324208952b0c8e14ec13740ed882211a48588df519de36ec6fb8deb01da1a14371826b051609b41508da1046a08dc1b78efd1ae60b5c9698d270d9e42b22d3c69305720aec3e587cf0f2e23a400480fb0d9627b43d88e730eca41ac8b980c9007a123c234918310ba219c4308631012621a43f888c12a22031c32e853d0aea06742d391868d971a4c15c82bb0f961f3c3cb88e90012279c36589ed8b6e172445dd32313a2238a365c9ed05720324832863320ea182c11c8e730f621a4c3e587cf075e09748318d530b9217544f8862d116e22f445d821510ca23041df865d0d9635ac83c49f18e421bb483c49ed85720324349828b13da150499185b70b92179c6a989f113ea09748d749f58c161504145848f10be1f64316872104ba46ca4f8c2eb23ca46c48fe848f06020c3442e91d921ea20fcaac49ed8d260ae43e587cf051603243d8915922c6123c305885f0fb227b431649ef8a6a1fca4f6c72104ba459c8a08d53137317242ea86ec8dc733bc6dd8df729fa4c541d2400993d63d5c371822101f627b43b290ab24420324247844d08d2493c43380930fe2031c0ce838b137249649e7800893db1b8c11080fb04c619f68fd90c72492)) (q (ReplayFast.packedGroup 6 0x22fc3b681970c1a009c15c866d0a6615fc1c7838b060a4a3c1ce89b30b5e1694228c3690bee1b1a0cbc413000e00ac0a9866d0cca114428880270bba18343e782b90cd61db448b86c90afe0e3c1c58305073a26cc2d7873b0c8e128c0cb85b31c36197619e8d7089474c24a138d5b0945191e2138d06894719443e3876b0946395c2c48c568aff1f3c003866b0cca245c3b6866d01ae07bc35185af0afe0ac41888377080d18b63dc938e8bef092c4cd801d02164f8c23345b397522e9c5d78fa31661065ea768d691846376c6e882cb1bc633ac6ee815b0dfe05fc0cb43c181ae00b60eb8998804f001c0a9866b0cca19b401587cf0c1a009c9b68917005a0142112c5ed0b6618b2028c38f070e06349a58822805b00ac3e7800702a619ac332802726da1db448b88bf0cda246418886e10d1204340848613083e101c01683fb08cd009e0158153000e19ac332866d0f9e17dc175802b02a6183401380070cda1994228840d0bba01fc03e83e50f9e0ae433584330e2a194434986a3021a04240828413122e246418283110c0a0ee44069473049602741c594ed09de0c5c39d8759044a191c9b383c1217e01448bd4647844a0d3c9b39453237e2f82306c2b9000e19ac332821d292a269c3b685ae804f00ac00381530cda199433587cf004e17de1c3839d0aff104c282c607122d009e0a9802b000e118c22e866508a2103403f807d0f9e0ae433586a3021a041420980270eda2464397824b0771114620988be87f70ddc97f85a487bb2f6c2ba8be082a7001c0a9802b0f9e0ae41ee83fb08a21cc4472870713a5114605a85fd0e56272c04f85ae87f700ac3e782b907ba001c351934d03e6274a1eec10902a5060e1728c4c82a700ac1fd81d90306081c1c7838b1a0e054c00394f307b90fee0a98007030653cc15c81ef07f61b1a004c009082111264e5841e886f075c0f789aa83f3114421b84492131054e0a9807f00fa041408680070d46060ca79802b0f9e177400781f90bfa272c1f1840f0c26107a0fcc02b0bba001c0c18e8b0f9e1cc447287ab0e0e14140b68315189905b62bd891c801f3a2ca798e3703f217f4ab68311001e15fc95a867d28f206c40b685b083f31cc43d58707126a064602d814c82a7001c01587cf02a61e7c4e585fd0e61054e003802b0f9e3b1c35181f3032216bc003811d058a0ae414f8183013e18340fc844d02a50646003802b0f9e1a8c0f98b1b0bee1cac0c891b68bef060c003802b0f9e0ae4763829f1d161a8c0f9810d020a393c3d58705077e15ec6268315008e06c40a643bf817623220c1c0070cd200ac33187870f9e060c48b41f9823a26c414383e71e81073e00983bf000100ae015864703f2073a251c5710aee314a203c99f071507e6003866b0cca19b41cf82bb03f224e42138407138e16bc1b1933d07160e1c181814483f3086c10f81f9064a0e2c06b952a880f178c2138407138d109e3ae952a880f4adc16f838687f74c3c00983bf0d550fc67738414839f0aec323802b000e0ae40c1863929e60e7c363930f0026007403583bf053e073c1c7838b131e128a1f7c2b10dd90f7615c824d0d8d0efe74d81d683230644508921b07e248f20c8c3fb07de101a0a9c7e719dd00ae082810d000e1a9435182bb0572054c10d806328e63b9c6a9824b0b92174c30d809d0c72272c015802d00fe103c0c880af1fd6010a028c5ed00a20efa1e0d07513ba45f48d190db022e0db60d183c086cb3b94354834306962eb2112c2230449089e95e9484844b098c113822513ba0d941e1885d107e3a848ec828721250d968f28287214100b67638e4f0faa1ecc09f814525fe0e2a015c2b902a6354c2e4800728e61a9404e89cb0436018c1258ee7020a042408686a30576009c0c8807f005a14dc15c82bb02a651cc0868105000e1a946a9809d00c6092c10d86a3021217244e580270322119c00b8ee70baa01fc016802b008e269c31c897b0bee1bb41db88811769054e0828109021a001c35286a305760ae40a9866d0cca19ac1b2845d0c8e0e7c2098939065616bc0b2807b06da01fc0c88427267a0d8c193436d865605840f0839f1d8e16c41c7838b05ae0c9a1b2c41302a60424233856f000e0ae415d86a30d4a043408280270cd61994323839f12720cac2d781e102ca188c0b08169005604fc03f83dd0c3e22d4158853b12f60edc9848dbe804f001c33586650cda005400e8025004e19f4a4a89c1134e0d9402c89391256249c38688b484271c344b241538cba01fc03e8105021a001c15d8647082618e40c88153021a0e7c08280af008605a429a800729e601f41f1840e83230e7c31c802f0c4606440214153804a001c15d8109020a197403e807f004e191c31c867d0c86270415c89a70d4a4ddc351810d06da4ad42e692f50bfa4a9c94e86850426054c365c25d04c64512109c5a903860ddc10986a88d0b042415d929d0d0a197403e80070c8e009c31c82b9020a01fc33e9377256a17f432192a70d96098c367c25523a51b2e365837709da0c52365c2fb0d5302dc1aa835116d51a167478f2c832306240c8838a8cfb02cc0c481950715141615c89a7000e1a9435182b9292a0d9414f80590a0a249a32ecdb50a76453231cc39f0d4a1a8c33189928c1b001ca798e688bef26c450885f7050e478a305c68b2135) (q (ReplayFast.packedGroup 6 0x2d524a3c53503e34b5c0f88eae927b24f430949119832244249fd513069e3bba49ec011069e0cdc49ac5131711054e0a98c75067a2d1a495d23d22621394941491d8b12161c61a491b928e11ba48cc4c724e9184e3098d69067a0b2a489c05d26a924362e6867291d349f491d83eb24a9233eab68466919331242438ab28abb15742a984668b2b30f42428c36830307d409b85950301230699e809c917b005c9b948bb8bbe22de01a8920916b2b142438cb683cf0bdc0f348a59a723a321c9c7970725137626e893e9113001c48d48818d7622923d2c0ef0f4911ce272847290ff07ec980487b882622d204ec235013921b630d805890c3001c15e459d8b3a4f72397d4090e5d217e9e085269047121c5df47e792c62bc23efcac1090e32a230fc6f90c3d1f661aa8af68f8f51ac07c47c1886624323d8c4d30f611ece70c84871611147e3d9893d0a3d1ece91d924109c644320efc1df1ad20cfc6f047b189b225ba3d7c9e908d115ee2bd83148c73359431c479d82fa506a3b4c34f16d91d9e57288891d411d5e19494090c4510d64e3821b064907e60fc84348997132c4ba92388e1b174c00e930e8e130d441a78bd48dfb1b147ad92fa8dc750243b446d1869a378232ec347068a2f7a323c127008518e65d083371705184e1a78337170d16ce3e787308b2319745d745058bca142a251c0ad050911469c2897127461a6201fd43f007d015e0a58056807f00fc2c38589188110d63719351086911269118b5728863252222c6690f961bf433d8708880f25b402c43f9849a0fe4125439384361e7c49c809a85771aac98742b9819a034c0174183871e1b441c34153869e0cdc5a1407ba8c62d3a028cb590b162d2a00dc20701ae043a007c30525d20992003c007057607bc007807b05760ae4003801b00a21b1c773889319120d0c63240518036003c03d86130f9e0aec0848ec71c9e060c383873102a601443538469072611ba0a9c7cf0e0e1cc400384130576101c35394e902a5101e31c8e8b0b1a17f4a7985e283070424086807b0c261f3c15d82b9000e060c02883ed0d4e11a4237873107271a1c21887890b360e3a028c7cf08260aec15c85b30c1a19ac3328051122d060e03d86130f9e104c0c186a729d242c48af41838b661834745838f070e060c0c6875711ca0ccc2d8401b801e01ec15c801b001109be773841080f71f3c38f822d1f9240f200dc00f264604243e7800708260aec15c826f00361c1c3988737081a101c1c9807b08de15bc9848b470692318a203c2352136164443643938f9e1c1c3988a130d761d9c22286e507f6191a00dc07d2646184c03f8105021204342ee800708260aec15c94710036184c8af839307f71094131825d1ce6454a1c9c60d1d16073c303816d077e23946268025053d006e1c986870d121a8c7e48469003603240e7838729f20efa1c9c7cf0d4e0e4c332866b0a0909be2ee8007109d01ee35186a50cca19ac03d89390c3d003e00782bb000e07be0f78c95069e2d5a0f7c35106aa2d1a0e7c18904dd054e08490b119160d3c5a5409f808e555a007c00708261f3c38986a7039e194415d800f073e07cc383858d02a623949a686b729e61b241888511080e0ddc97f94ed17fe40dc9848c96801f104c3e787130d4e073c15d82b9001e07bc2518705214e1c7c18886e108921994386809f07160e741fd92ff08a216ba386c1091d8e1c341c583fb25fe3412386c377080e184c02c44a388261f3c38986a7039e003c29981ee8893184c22441ef8f9e001c20987130d4e22fc33292c0839f1f04381805c801f1c3428885dd0f9e001c20987130d4e194415d82b9001e1994335876d122e246436483110dc21e7404f838b29da0e7497f85af0e76128c64b8c8f184a40da04fc37701ae101c0f78058801f104c32394f3049a027c1c5839d08921cc400786c726c210440098498801f3a2c0868109020a01f403f94c3001e1eba04fc207013e073c38f86c6839f1cc420887ab039e126204fc2071d160424082807d00fe530c007880d0f5e1ba4395809f12251ebe39883150f5605b23ced471081a187a389c6870d1222ac7e444498dd21122386c5dd29061c0c7494579a8d212e44d9411d846a093404ec2c50139027e08e844d013d13a638384e90af21ddc37286f912f91bfe0d988b08c8f2d2c65a8c8b287232aa2d0c5570b411786057802e804f22045cf83511775001e003802729864f24a9582b90bfe08b49b080130bc24c3c125861b139d17860038027279217fc15d822d298654ac2f08301064a238a2f0c027000e4d8400994c3279254ac38f864705721a9415d873104a603942f08893236d1b8e9a8909e8c8f009c00394c3082e4f240f786a50bfe1a8c10c86e30cc61dec30686470b5d1b8e01380070bfe08b4a6193c92a560ae42088ee706020c9438f86a5057608643718665122e238a371c027000e530c2088417279207bc3529361002617fca798e8b0cf2163424c87128d5308d4162810b11621d744cd453f8ae214fa342c4b9076d191e4b685348c1b19a433186a50eda245c3b985ae8bef17f437645b38c863b4a196c39f0c4600bc0218127065915fe493804289e710341dc43ef8bfa0fba0cbc0251f89054e383858d1315009e15d80268057163c6184027804e13cc01587cf000e054c3358665122e) (ReplayFast.packedGroup 6 0x104c38987cf00d2000c5158993002608bc290407780d2000c011888100ee28ac15c81ab0d461a949b084171346005c0278027056e143418789a5137e0edc1aa8e0a8357246c187830d0602083420b8a3b035626a49524a3b9776099c34190bd051647c2515c06912c9268e4d1904107fa40b24d1c40907fe48f24b2c96520820974807496584ce096c8e448f98d4a1a8c2098643053e0adc471941d12d9234619e83551af1083682d88f902e20a2c87940779102001c20980690006008c983804d0b9201dc20b8965057a009c4718a83048a4f5c10688d092cb001c15b837d0ff24c3a49ed28104ce410a03bc881082e01da39bc70d056501de01180692792001c1f68301064e238c3e9837d0d4e1fe44ac8a8300ee1cda48dd0431fbe0a2c80e488180d2148239bce01090e2c0a386cf5103d24c84387832a8dc341ec133825b2105141e4b280ea87670ecc1aa833d1b010ece03b8bc885730a8c15e837104fe1c3413e406980d228ba03bc355067e2a442438b8480d3008c39a830f00d21f3c20980230e6a1b8437486f929061c1c36392a50d4e520c38186e1000e21ec207858080d3008c51f830f00d22f646da8a3f00461b1cabd93f080d328fc011830f147e008c9a686c700d218441638441057a03cc12286e708260c1413281e103b20584515852680d3292403486c7147e008c373934d08260ecc952891b0e0a01dc28393e50e6e4d540f0806b024a1f4431882c7057222044d1491b927a246c51d4a49947e0c4401143b385460eca523cb81067e2eea521c01d03361aaa520c0132ac128fe39a8a2e927324e41934a3b81d6144c51d4a3d857a0b1c07982b2911b41e4446916694772a6c24d8be494730df41634a37978e195c5e54a358cae2fd22dfc2bf0b7d28c65dc8657177928b60f182b2855b0ea41d389a7295652641568059064604b22dfc04b0b7e0534081810b00b5029605280de80d305dc0ba8a2d00d128be20b8db4945b098c7f84a2b8572043a4f6c2b71dcd008e20b802290e302943b4c2a729b108f64f6823d16d60cdc5b3423d869e08f238ec729058118ae382884e8a2f12145c24077a54a3c8c9f2402380ee008c519407780ee008c28b80b7102618ac1b288712082551c130825b056a28bc3b1451780ee008c38e80231b6901de9f5802300ee21c429040779dca204c9f5834b044636d451880772001008e39a87690046145a3b4c7690c222886510833106922e024eac00715a5204e7728bbb06962db2283d2cb254a141c284861b1e450afe1cd82be8a2f4fac29040238a2e20449a6802313aa0b1c3e78813290527563e886110e6e1c14516402386620d241a189d5058e008c5bf49d58fa2184439b87051455145e9f585210a2e1da448dc6c7269a28da290c9d504c2098c82045178a2e148448d4517a7d60cc41a483430d8e20449a68a3716fe25f428b8a34946f1f4430882b5023928d61a1834906622dfc15e8ba701e605a40c1450d8616092c773824d02ce143238eca3314623b941a5871d177601de03b8aa08e3b411417d82fd20021c747f64a339dca2d5c1a58b4094633b94003836504460d2c5dd8bf10c5241048ce825b056a28be0f691c893df1f444f74a2d945a145c5ba4a2d8a3a0cf46884a2b86920cc45c08517171128961a483311685288e07993269443342419e8b6c902707cc382881293df1f3c16348a98c8e0b9a171c9ef05c5204e409851d115127c6772834b13e121ae3d780ba857f0e8415ec2bf05790266383809889af4a4443584d7146121ae9488d1510d51ec63d8851e93cb42f44f29280943f05a475780430976157e2aa855f08cd02663948098943b11bc23485570fa924362ed890c923714a45b9444f8b8e246a179d19f22660bcc90640fd81fa113a50dc49308f62bca227c44f248a114c84f4a11942212ce6e584b2942343945088a2b21c92806500848509362c5a2f0c5130a4a2fa216ec36f05ba17823f1c705006a1f243f180589433104c2f24a178a5e4f9250ac5d326de130a508cd7726a51bf6003867681331bf404c4a0f857a466c16342bf800e0afa506d31f1ca10a4e06282929413121c6464a079526121c5d141bd837a06dc0214a05890232ea4c8c1930ad909ce4c8849b04e50cb6383832c940706ec0d9804292eb25d405b4a01964a121c72349ff86aa0cf464049fd88f632ea4fdc5e50a16103428746478246191a281c50309f2103a4fcc5110a991a66965840d1d5d132e19e8d9888a3114434c84e3099527de04e8d5292eb0d544ba49f5994a189c65149e38bfa16343b986728dfb091c1dc412793c6049a214c6490851158637e8eae80af158402b42e398c60d3c5a0412796de0d3c68d40ed824e048c07682e293e30cc45c749ef86920d0c5a349ed86920d0c1988b7e93d71f2439849e9974612145d549e7a9fe2dc24f1c34906862e82324c6450c91276e7e0843093a74b345d9848117a515462a884b693a34c5c58584871c39273e9be9012938f34bc2428d3493572b7c24d848515ad211e23d8d408ed3211c3b48d18933f34ec2428d48933b0d4ca21499383e625e24c8ca9f090a2a5a4c6c34312f70d241654975867e2d9a4b8c39f0e0e16324b7c7c9122d25b61cf899092d30d3c19b8b90822353a4088805892cb0d5419e8d9083cf13940f349638e0e1cba4abcc93069e)))) (q (q (ReplayFast.packedGroup 6 0x396a521c3531d2d23ae4cb825d21c9205e7e388169193232424d8a43119115c662a85890ae223aa52eca5d08cd297e3b4805894bb4d6c058946927c5296e96b853494b302fc5624a57802a0a7a4f8c20113e1295605e8c6693470304553452b934614ac5b947ab8f2e1eaa529c40f082e01949c54a3f947e40ba528c64705c1292e99093b50565062e0c580b2918b231452545ef837206c405d4505802e3d3a038c5ef00e246042f5917c80af13e427b8056873b0e741704193832628aa204c4ed0b7214121ffc40907fa0ffc8264943954e126c6074941928616244a0452b8a5602da525ca4b09224a4a28cc5190a562d820afc15f0509273e9da84108957273c24884aa93a313d49da493192622742055c0ab1f89102681a84092495293e70b8a4d890a380a360c6c100b1292e46292951be5292632383d0948712145564197896a4d940cb8f8c8d83027434845f98ef21b04558424fa54a093c4b645ef80e217e42f7924a9183230498744c99492290c52543b5a4f613221d5c3ab0769292ea969180899348d4264924a9493469ca93917a899b4a2492184cd24ed10be276842e947f402481584c9206924666a685751a8d0eae1d5891909be28fa48cc3ab12324902260c5710b0e35521dace7d076a491c2609278825304a48364a4389be131c8cc47ab8f3e1e9c3d584068dbb190436e40ed81da0b9251fc4c9246124167e8826720e91c260b4871100ae3aba32fc7091bae0d5448241118222197a3c0c24d013a1d3c11a82c5049a092c4cd809d003a007c3c04a3b84c2099c8d14997932e4e8489484cd222128c612e8267202128be00b80252a5208ba515c7550ad9252e4a5895192a23fdc85249d7890e30ba4e5c66d141d26163918727219125ce1c5830313651a5605486949277005c741412182424d5a496cf0f17bd2456680826d1b65048648a812091f313dc2a74859899a42e2389ced704b643920fec5331276143a000c1fd0d8e4f6400086c70f9e3cc2306c777083d152e15f860c8853104c343868912b90d063e784130dbe1b9437c86a683fb0d040008a130f9e1c1c0fe4341857e00043e78341125a1cc43818701000e104c389842910f6054c15e863911f21b84060854b069e216248bc7130d4d0d061be837f085224b400380010f9e1cc4380870310f6037485384130e261b1c37085ff0c6a4d8448b80170c82001c06e85ab134a07e4228893d068124b618786c691f303747628377037e0f4418a892d1455216619e8ae28f8f2d646418c968ea3373c6c1833917951cde6e28bbd067235ea386c7bb10b11a763dc8ee1034d152e5498337152111ce552848717f510a600083d788261c4cab243b38406069a1a0cc77067a2d2a150c37112e9095e2a58c1316620d046144001800214ec2394111a5b20f0a000c0010d8e4f6436380010822095c36380012792044212bc5ff0d464d8415e88e3002a1c3447c82b2822300042ff8411082e1a94351839b06fa0dfc9b08013022253cc4e585af09f60f8a088c0150222105a121d00b04ce095a088c5350cca104420983d7080e090c3a8887a81ef4f24363400180020444003869d08210006088800101ee0fb41d990b08223000407b839b07520e9c21983ed01fa42c421481110ab20a822a2c9d7071d000600080070822151434eca0f057a238c3cc87368a8b0fb400080f7253a11a41d9d35b06be25ca000c3a707520adc1cd80f7000e0fb400087df0a8a0ecc77e45a79dca2dbc1a58bc88767208c7728301064e0eca2a2c6a70d0e27042a2890f0b4d0a862d380ab13090006353868708d2000405787ae8003104415080070b4e000448787c70085168e41e869c846751d41bb823281ef001c00185a30f321f4c15e84110d8e4c1c115830d009a24b418085c901ee0aca2d1c0030b4614d2515c04d0d79169e3538411000253d22d1c007141e0afc15b83a7000e104448783d90b4606cc2d386c693e3080c0fd8a8a9047208c54a497593e225d250dc32f1711169e1d6956e8a47169c2928523179127d6509823c935347cc16583551bc11f664d4834f0fb126a65498351154124163848ba28fcf286c3f348df920a237a4d1c523016d25a6952824702d20f8a4b2c01f14851e460fb87908b2325a42c8493d927a03140608aae927b30e405e8b0892373b441b892d49103027415d420da3be0832290c2bf07dd102e20590288a1b278c02c427b848a0af203dc3a9134e016203cd15d20de0a2c8cb402384f60aca001c00300461cd403d830f0a41000e00181ef00f611cc0018965082e220448d904100f20ad4286491b8c5227d2440cb550c570d54669407b8006105c03d4473800618ac3e78811269a07cc0a9862b29061c0c3e78811269a07cc23982b7049a2592315c00303de11cc00182b7082e2594286cee715062d241aa8ca488e7000c517862b29050f6e4ab834f1ce9079e5a68b5480af015c02141ab9cea324a034c9ff16ae0cfc5a140038006008c39a830f1101000e03489a3082e009c0118069000606ac51581e706fe0ad49aa930f00264d8429041e780060b1c01181ab00d20dfc33b84330a420c3c186830103ce099c8168fed208a11cc811420d9ea20f6c54e86190655079e91e91312506079c90541ab800601a401184171346009c49e837f146201de1aa9436800701dc0118c05269a) (ReplayFast.packedGroup 6 0x110415e82bf021a041403e807f05b2091c0178151011a031c4338698818f01fc209807d021a041416c802f070e22ac38383e308260afc03f8109020a103c39686490cf90236209800708820af40a8838705d601fc03e810d020a0b640178317021200dc1f287350a2214bc0ca823f093e06240c5812f0aa202340e18314811b0414084849f033a15bc046800701f608bc2f3893f08661dc41ed82dd26120d0c06381330272127434d8de50386442a09cc19d01f637a40e1894a826706740998de910b2432a099c1c32225031e0998951027237a406387eb107e24641459201042249321a1c00713d10b7600382dc847f11bc49f4195805e04240828007298619dc48687710e8619f422e8195047e0b7616e930905950b761a78a6e847f0f741a78ddd0aea378a0cac4c904c60ed20a8c07f082601f4086810505b200bc04682bd048e1c1c0038441021200dc15f80fb07ca065409780b305ba1d4c3ca88e513c615042f386e905c605441c782390fe206741a18de904c608fc83382ef151521ce20987c90132264c485823c90cf05a447a881490b70c145e245e38bc61ca401140998e0e27ac43986df0dca103404c4811857e0434082807d00fe001c01a86e70fc628f434a802f00b60c541bc8a2e8d7b2044289931f172e1af45ed481197d22f8c35e8b988687001c1a7834313cd127e53d849f0b551ff67938bc5284113ce3d084f3269911f6003929d122211f432f47498f4e1e7c3cb8013002e272234ac9270d291af63a087b90aea5474570462da69a20444c943338f0a0ccc74594f30c7a535c2d9c5fd0b66107a1a8c0cb06a21f9a2d9c63f0e9115f62c7862c84ef009400a82770d79114e177811510b5110e10582bc800b4854002826322e1101638389ea800b48542029323000a15f2189c42704c9001618692151582485c2f48049000a4254229822f24061724189885d257209748da8d5305720a5c59b91dc800b0014084857c880b099c8134005880a001451c4405a42a099c9a39026800b0bac1869107000a1fe449d93070b92179c2e69203242a4d1c813800102e210141288d4b25ae4d949044005888610cc026830d1d4a441c560921705d63d9c0ce81c503764844901804109c2238443387fd000a05c42eb90268887013456092171ece3a2406d80dd11aa258490880a70142280c1be920708864c1c2e482bd0d160acc12883230b664a7237ec4630f161bf2560d4c30afb409c13392148627441c2be831309b643fc1f5920f293e481234fc1050d3d1b46020803d20c1014e7a88ee700a519764968ac10cba1b42560c0b706a6347a558c497161122662e985cb27da2262557c52d1382071a556c4f900852a9e1068eae954b1f3c5484a5994b232aa530d14f14c12a7e1b8819a953b1c9c39191aa953744d4898873528f90fbe3c283ee95334bf4a3494168f1f05743c74a97817a518254ac541000527260f989c89527001c0444a918e621a9c380870310f511ce2398c01090a2fea239c00708e52a3e10584fb086d2a3650e846901c20162241c483237924fe003893e94bf502419386bb0bc527d6a0e8a5e875f27d41b24217842e0eba1edc00707b6079a545d05320be0a248284a1b94362dd2544c00713a636f419c88191ae9100e044800285730a8c15c92d481f3328c24d8abe80bf017c07c43e988060fa481c4a87a54a266c0f093e4812f025c6fd4a858c960a02041c0832311101e3c1877b0cce101a540c4811c8108a63388f12815b08a40b480ad008528de3308e350cae38ca4a4c0071292001c51b4a7f8a6a53dc29d41e7800e079a27cc4f91299218e43183e294fb0e0415e46858d0a0c5253dc5a50ee216aa53cd19d0d36467a53bc73510e61bd21f0c5bd07c129d62428d849493292418a4a738c8e0c524d8c255136109063f8825d04c60902505ca0b25ad1df69738cd718e11dd62c485871805173e3be87750b9d29c634d886e94df37442428dde858b08d4162858d146119d62ff867494631e0c3bd892105561b022b0ca31208e096c8e6436b8ac24b5a056c0ad06d651544544a6d8f56143a3b2c7650fe60fa411c4a69800e12aa24ed0a125660a2c8f2445b84aa46ea22cc27d04fe007424e445588b2428486384552185116622c924908ae4a1a22cc45b08b2490a533c79f0f2a278a4e3c727296d211e4e38491108d26b615f89ac93c3043c07982bc8fe347ec4f087f123f5298e91689fd892227f2530d1a304aa4732101c2050405290e144909092bf18641f147ff88963f8a304d13b08b24172253c4a71595080e101895e873b0e743ff45678c12159a4dac2bf136928ee15f840693170afc45e83d0897b157425e4955aa9e2e8a48cd1e11d42475a436ca010d9a12ba2bfc58d0d810926124872e894709349a4933d10d90a1614284a3015215fa40fc47b09262c3a266c76d0b650ed61da84cc8fdf1ef43db8c5c8f6328ec82382632005162e2088ee70001122671e8b1d09123962260c4c1123115ce2b9858b1cad0cd619a89548bf3290c40f44d78a221ec2255d37d09550f3628884d681eb18fc2fc402381ea008a057c0af0fdd0ebe1d783cc8cfb007433e4983840e260a497c21d125d21f610d887c8d53086c35449558e0e262a457c583115d23de10f88f690b7136c42d453f8a7e5282257c4af093625520e6cde3039a)) (q (ReplayFast.packedGroup 6 0x1741cd82b500721f4404282eb00a200dc6a982530c5a183479340518212017404282eb26462634198834900721f442f8807f00fa0ad41cd810d020a001c047808d083a13bc0568050811b184449a914c80a30e6c3e882eb131a4c8c04784130be21cac02881330baa176c2e68a5f050a0904512405186920bac1cd837506e61c64006804302ae02cc196808d0482127c0288a6082af28944938281048104ce17588a9142628944ef8240811f17c4398841d0e0225345084085807201743e885f100fe01f415a839b021a041404280eb011e0df40c881331b3e08bc12988eb0b9a2532099c07d021a042402e82b5007201fc3e885f1011e0dc40ab81330a2204141cd837d03220dfc0428413000e05b40b09471055a23044b187712a2505b63e8839b1f9218dc52441618d920c1450989df048211cc5ac8621168904ce3e8839b0e6a18b4308854113be04ca0abc07f020a043402e839b0072023c1be819106fe021407584130fa217c403e82b5000e530c9aa890d1aa625340568735180a55b40c994530b4a2982056c8eb0e5626da047c085000e279a042c33d082600e402e87d10be2042415a839b021a041403e807f000e0804047837f06e20df40c880ad04960214a61890d02da0c544db872b229a149428d8d8c810b01741cd82b500721f442f88109021a277c03e807f020a0212099d14d0482213a042c007067a092c099819108d211bc40e808518fe04e62428c78810b09046cf88eb1b1e364c67280851abd04ce33b803f0b5603f46bf8c7719c6360c6ae80c78f8604e2056c37d06e21f441cd86370c221c1c4b186c9060a14444db849f0b2e099407e846f0e76055c01f940f1b5633dc6208cb51c4205f41ca408f867a104c02e80390fa201fc03e8109056a0e6c0868105000e023c31b8707136e023405640b79e32098c21240b38e0e3bb41b3835f0b2d02b60038846811b0b64017863708d211bc064878914f60dcc046408f800e344c2428d0c811b18dc38382d90ff900e6084805d021a0414039813300720dfc9918a3312ea0dd415a839b000e02341a58b5b16f22da434087bd0c4e09b404786d5106e20cc41288cb04d21a84146908f055a420a047c23504aa3d448b180c908b2020c5b8408d8736001c5f88b65016e2e74111826d011a08d412e916301922f5404180ad08b1023613682230daa20dc41a8825105609a434d8290807304cc02e82b500fa01fc003803917e22d945ab8bf5010a2e74150810d020a0e6c209800717e20ad45b2810916ae2fd40428b9d0e32010c0ab868107321edc32b8371264602dc311822306e62cec047808d01660974350883120ea436c46982990342067c0ea40b3816609ac1488f4b053902ce059877117aa10645f6873d07964f4a046cb5717ea001c5f88657179219dc76f40858f6e031a01cc133000e00e45f9848517ad00e63da834b0266017415a800700720dc41b98a3316b62de421f8b2b0d02189c35088cd11b21afc49640398f6a104c099805d056a0e6c086810500fa01fc003818906fa02140348473168a2cfc5aa81610e821a04017808d16a21bec58088e7007203aa046c05d056a0e6c086830b081a0232042c05d056a001c0428b6316722e6c0c78bd2810b1ed419f805d056a195c313808516be2cbc34086a1119a236435f8b96810b195c02e82b5010a2d74594854d0a220c2c28c41898696001c5198b5b16f22da4042c6570f7a1a043a080850e360742099c355026506064268d5682673b9402e837f0266062415a8007031606042428e488303001c02e82b5026606241bf818b197a1edc32b81811c7a063c67f418b99a6340c733946504da212441c94fd1c89062602e800703160624772418b9dca01741b884851b590586012825f02c212a43978797118106261b88db6826701740998ee506e20df460f413380ba3b94099815186fa11ca099cee506fe0ad41be813282731a0432b81d28267001c62c8c0919ce1fbc063c26d0e82195c0e8826304ba0a447a586d4816307d4a18409987060d92046d2c71415017602e80071222121432f40858e821ef458088cb11ce1a84390876a80bb0434082807d000e104c15f82bd010a1f2404c85f1047a017401a870110e6204451e86470b460ba2042c413057a031c153808d057e01fc03e8109021a0414003813302a204e42ea935504260ee44a6840d229a1f044278f7711fe11a4058802f12c6016c2c886130cae02120a8c07f00fa04140868413011a0af406382a702660afc6cf822f0e6a1734297894d02a21a541808a1282a300bc4b1805b11d6184a09cc07f00fa04140868413011a0af406382a7026609ac15f8139005e016c0a58647062a1b24374941d125e09e40c9838b083e1abc8a68011069e1af209cc07f00fa041408681090826023415e80c7054e04cc15f8007004622ac39a85110a5e1a5450984b905b6178c40d867714ba15bc1818a1105b904ce15e8413047a0cb413b8386818f023420982bd057e04240828007147a130c3478fc90a8222ac303824105c5023620982bf00fe01f4084810d020a001c01b8441011a054c9d5823d04a24a942c885d50c364d5430987f1039e24fc1318043018e00bc2f2814b00f204cc02d8a7282670afc084831102661fcc50e841e8267001c7bb84c52665031e49387710a5e3e6a046c413000e) (q (ReplayFast.packedGroup 6 0x2a24ec2bf0bad124e15f85c4891b0afc2de447f857e16c223dc2bf0b5d107e15f841e88b70afc2d64459857e1632221c2bf0a9d108615f842087a70afc1e943d1857e0f421e2c2bf07890eb615f83ac86bb0afc1ae42b1857e0ac20e0c2bf0381061615f818482970afc0a540bb857e02ea073c2bf01cd016e15f805a80b30afc02c4043857e010a220c2ab213510fe15f894e883b0afc4bb423f904e08fa20cc2bf1559102620488ef0f59102624b87ac880f394c72d8ddf1ebe313a1f5c53f0aee16242c78e5687bb0bbc002439b89c20e6a1edc2ed05f2440c87d83eb21f90f2e17d8110878f327464f872519410ee6023887487630aac15e42498c36092204ac79f01290ebe25580070b01010608a82ef00810e8626c84db02210e7e1f2889a8737137c088439581f21254563403b88e200ea028c2bf0546269c15e83a707520144440404b809611ba1b3c0372a550cb649e8a5908e50ca654e876281270ec404987da85d317e44aa8bd485bb17f445f86f9083d0b6e92f82b285b3018c532803727150ab63e7919a854313d42a880251669049627a9307057e173425a93650b36155409288b112750a7628f84dd09ae138493f429b881e0a6602480652ad20a4601b808084ff09fc47d407ba93201ea014c6bb0f1200a2142c2611fc10a06531800700fd078e2198949000e5122028c1e300a109fe2c2857284f300dc20b4277950a337209fc587027d09d60338f72803700dc00d4269806e1e92011c68d004500e6003803883fb3c140fe425f8436260a127d575081108fe10d824e846b23e44d2421d92e60e3a03dc39b00f506be28381de83430d0c503415f9a521d1424389d4827f080429281a6821b04a4236409f892211ec62440398072057c04f86b10f061dec32189c1006e288ca4a821d1d8e393c0868769080e25b41df409f8c8600e433785ff02be00dca4a85c1013e3b1c7278441021a150c11a835f06ee0eba04fc643006e0ad476940398cee190c04f83750071027e0af8643027e270404f413f806e3b1c2a1409f813e17040af8735255a17fca4a8037043a04347638e4f027e06bc1b2415f8006027e0d0809f0a8600549b0823f02bd094e2428d66813f068404f823f05461b1c1bc93d8847f027c0d082a70742190c01b8ec7021a393c2a1874f0f062704490869f017627244924235843a270409f888682bf0a8c363409f9212068415182b502be17043638037013e221a109c4f510c506861098677019250a423382130cee08d422181a0846b190c01b8ed284274ddc108c375057907463d5876d0a71057e0af81d106f64dda0e8c15f292a07441088779054e12344be859e8423057c103864307060dec2a18901155d07460af80f3292a081c32189c106f6010c2a1869509fe0a9c490415f840e190c0af80f30cee27040e880612a6d074610380f301ae043c1d080d71332081c01b80bb26bd068632193bd2a6d057e0af9429040e190c10e8677053e52549bb9327002a00741bb9537083a20320afc03714ae190c2998121040e0074078816702bd048601b80868203040400381a0820304046d081d10cee37dc64c8af90ca20adc677937701c609b4108837d185a048423f9464842332643288d2727b2088c8b1829110520974419829a8203074433b8c9915f219441b883731a4e4f6461680dd0242088c0fb8a97105e0adc3fa907519de099c08041d195f21e1c1c0837506fe30b406e81211b4205f40fb8d27193219449ec8a97044620bc83c880905fa06920d0c67706fe349c1a48bb082f30dfc9ec4073892a2812030c1d100e6001c01b84ab13a6042415f806102ce554c0d0846915120ad4064947102f209041ea41a180e60afc0e881a10e0a00dc54481e5800e1f444db873080c304240d08073000e00dc255869f0e0a00dc0038e4f1d8e4db40f2850f00c20f7c4ac85d30f5e4d543e4850d13d507962af84bb102a276c2ea85db0b9a3f2447e846883a301cc0d08705000e00dc255839f02d20ca47a8820d154e1b14095806305aa04340828a1e834300dc003943706aa274a04bc37d153d01de0d08a4e80e700dc039800713a60d3c6de4073806e001c4e9807300ee001c4e9809702f30cf440c40978a661842039c037000e274c0e8948d03ea025c0ae807306921d141bf81e5149e08440bc8801114621fa108c1370961074601b8007042207446de4211800e00dc4e9834906fa1d120e8c037000e0d3c4e9409783a2025a0f2c9d311be14740e841d384160e6c01b85b72986554c76385cb10d5074624a8a808343120424a8e46833f11cc3ba858f1991067622d917c822304447fa8267227900ee80692c50075044608890df04c644f2088d13d00924d8489f869b009244f488a811107ca0fac04380652239065608480888223445489e804926c244fc2f4844b033a044487c82b90329067689e860f032b097487741118c664184368828b022106461768004831709d48d14189892e54820b6c6b909f10586335861f10f5055e3e982b7118104ce9da8326825b16dc00040b38b924c3a056c7cf04a5023e6c983391bc5023604684cb17e902361aa833f1721021616382bd0d160aca020c4e10082051c82483c680ff1f7c249847b158501f678f846880bb0974131914680a307840f2812c807700ec14394cc80730ad413f403780fa) (ReplayFast.packedGroup 6 0x1674373890108de10aa008c0110dce0e541f683d507021d140018037058d004603383d50eee1f24373839507da07cc382838105e600441a282cb0a26286a179c78906f652441c082f328ee11bc20b802d11890bce79e82f30d36151a033c3d50702019c163810900050f563bb86df0dca107c1cdca7d030f0a5c0c38728854f0a9ca4c42c38e521be416143958efe1ddc02c40f9872a125c07c43598236160215fc4c504a10a7626b851f053a0e6c89742a189162ac2055c00701561d847e240ab800e190433c82bf0d46104420b800100de1a944f68359068202ac15083d508f6155c99d85a903860ddc32e889108922b44060894a87ab24cc000434191ca143a055c41714fe001c32080ab057e114410ec81f0f6502ae20880011d1627b420b8f37043a0d040dc8535121e02ac02143418c820e2ca34842e843b190494c86dd1382087215fc5fd2afd01ae278800707a900ae48e802b1c19019e1a0800f8826100400786df0cc61dcc15f400f8826003ca4188bf0e061c143328e93075d003e20987cf08021cac22c844b057e17f433c800f008a183c43d8007082605842799342801f001c225848f056e10042fe80010b16003c125806700d614643fc400f801e1bd2247c00708261f3c200872b08b2112c15f85fd0cf221ec43085230002091c24745238112183c279448f88021f3c39584590bfa19e4225887b00021874241c893082246da225c4010e561adc23d44018f9e1a8c5488400881714641c54401800e235435187cf11ca143c399800087ef14741fad411083e09c21f4c785083e17da1cfc8ff0bba148a0a9c44b0905009e0138007092a24420a0c29701a502de03080b681a7114400d40b7816e034c0a086c707d240541cf823d07ce054c32b83830b210e7e103810f01e20df44ba93eb045a1f4485385c9086e0e7c2088a2087d3001c01c93d90bfe22241be8a3c828302dc0698207028227820b5c61b1225050615a81d7099502de10380d30282043c07880ef07020ad4003816b0d8e09d47a685d326aa18c43638ee70012224c2e380b7193105ae103810f01e254ac001816b1ea20394195870f151e0df41cf8411102505ae1be81ec8283034c10389e081a705ac06680d30206104c10380070a32188c0a0825e837f22946368d350cb635620a0c141038a06fc3638fc9045608bc1be83770b962abc51e425f91c60df44ba416b8006033406980d70206104c1038e9b037e071428c84c50c4617940b5883d04be132c0a585c90c2e0ad42b39307047a238c18a838306ee4cf420f43e7800e41c4003834f066e2e321d2c14325e100f601e819c82af13140ab432f95060cbc20083e8865f0cbc1fb83f520610cbe205921e83ef07dc45742db852e006a157c01b159a121c67c401b855e0f9c00d848f074a215c453832f006e121471f887f0a22105a00dc32f07ce0b6c079801a874b0d3c1d28be08037001c24884851e2a006c621448f891e0abc1f38007090a168c2f745f98ade144498445ef933e0d145e645a3874625fc3094521840e00dc06b89e0891f47cc157444d8a6a000a1f3c00707ce0aba212c52f00050cbe00382af065e0f9e1a78bdc865f0abc1a7849517690b2e1658b87065e2dca16fc95d088d0b2e1a283391a1d0abe15782cb12f6336a16dc48519f10b2e15a82da855f0b2c15782db800e29ba157c007056a0dfc1be8cfd1a02301c1b88c5f19d2195c1578cf30a521d040038cfd0cae07d42be42af806e27e400141e594122af2082ca8b05160a348674101a326068c86a408392da168c30b82af0e520b7c3a9403da986109401e8037020a00e408083fd07ce113416d8037000e17bca7382bd0b4e527438281e4807b00f442e87d7010500f6a61803d01120f9439982dd084a104c312848f195a01c41998a6109c2436c040c04726ea179c0404083a98600f4044840d07ca1ccc16e84250ec2020c7e28255238a47042388b07177e32a41a78349017a371c697837d186d020e8a891891f963f14041405d8f0e148201ec42501120f94a61873305ba00f42f683c310ba21a420687611f8a0174131825d229211c48068bbf22820d3c1a485431b8e0dc4697444d93624702080c10113e51096219842529860674399844d05b9109621987330bf2109412e844b889a112c84245f988661ccc241825d08490676365819c842b085412a826323a10b7616e825504c6420a2f7c007057a0dfc33b4215842a46a216ed07504ba418a15fc2bf05b905b615f816c8bd30afc34a41e5857e07922f3c2bf0bdd178e15f869e87df0afc1f74333857e0cca2edc2bf151916ce15f85b28baf0afc31645c5857e27d21f0c2bf07c1170615f8a868aff0afc2bf45bd857e28c227cc2bf09f116c615f8a508b5f0afc45d42bb857e0aea2d6c2bf1329128e15f84a280af0afc02b45a3857e1b022cfc2bf0e1108d615f82348b1b0afc30641fd857e07f22c2c2bf1185160615f88808ae70afc4d24551857e22a22a7c2bf12c914fe15f8646837b0afc0de4525857e1f8a28ec2bf14cd146615f8a028a1f0afc4c9450d857e26da222c2bf0889141e15f892089df0afc45b43bf857e0efa26fc2bf0dfd137615f89ae84bf0afc12f44d9857e25e2265c2bf1335111e15f8446898b0afc35544c3857e21f2254c2bf1161127e15f860680670afc019400b857e))))) (q (q (q (ReplayFast.packedGroup 6 0xbac22083e90d26001c04486a507de19941f2840d083a1cec38a81cb1156181401d856f0d920894834915922ee45cc8ba80910c7611c4437842301fe21dc421869d00522f5c8b4833d1d4100ee131856f0d9200ec51385fb195a277442e8029107e151c82e87dd2125151e2fd828721ea1f748ec403ba14248ac8f2921f00760a1c2a343e98f0a243428e83e88a8f11c407f869d197d148e30780370ec210cc7e281f884770d5411d4479882617f4a7986790b6611e227bc55309ee11ea28fc413083e1332289c2b12ad9122e0c8848b20f10b2e3c082ca8a0b1b3c8d544f594aa2b52279c4f3078d02fe05f8ac9018a2ad2279c0bf018a2ae2278ca37196502ee05d823e89bf137ca8944e9800e100a26fc0071045135e3e9800706a1132642383492a25124e0248002891f431414391f689170bc4833446d928e11a222cc06f07bd112e3e488b300b1111e23384690f16169221dc14f00220032217c5c90baa1c0c53b442b801e14ea210c72b0e5a26d216dc2db0579100644e86a683ef1edc0fb43df87be14bc1f143e18d164a5a174c2e9090a2082083c01d0026041c0848ea501750f5615b837300a50f3e3be8cc6879b01844ad42c5895e0a46464813704e508fe1488086824301249bf806302410306030837f27b2027436340218026008400f94c50db502763e6821b01820ad410583810ef60b143c0809d05e616042ef8d53298a075a060c21b0f9a0b04155823f00c624c4333866f083a030433d423f818208fc3338930847f24c416082ab04361f34337823f088e55f400140c18c36174c2de40bf817e030423943cb893638521e3c1f3134611ca06fc0df124e26b21dcc191099106e60d881b9008504160828a8b21ba0a1c87b43b18212124a1cdc0cd0c4614621cac05906c60f121c1c4df037616120c8c2fb032103b618f80ec807710ec01d432f8f061dec26c82f3063e0aac283432b8cda127a02ec6a30d4a017217bc6d302210b2e12684cb17f20472039c6ad05ee5532035c07300d50b0e29382b9110d09e602c8557267504ce96b83e30c3204ca04cc099002210141c08383047902661c08098843f004c00e827b0dc507ce04f81f3186d0846a61803c83e7001c2438aaa839722f4044852f29f5062612e915482e7173c43c4165800e305c59c8339184d057e39888e50e0e047204ac413070e0254626415585f20f2a09ec4f50ac904ae0c4815e82470a9c1e28025054a14fa072c6e50dbe1ca44be409f813e165203fc07f01ca1aec1828ed504f2048c0958fb1074e005c24e412b860a02e41b2412381ca105c03f40b98dca01fc07283050d76087c13c80b929220dd416186bb060a039403f827901720b9400f83950932103a05cc6e501ca1dfc3bb86bb043e07cc274871c80ff1ddc03f80b90efe07cc07286bb0dca087c3948611057902e603f80110f121ddc3c380e50d760c1476a877f253639b4a4882e525fa2a641c8835f002e007c1f08d9f0172048c1cd85050fe611cc5939119078d048e0918473164e3e641e3412389521fca05cc07f0f121ddc3c386bb060a0b9400b94911b3e1dfc00f80e525fa39b41c883e106be4a6c76a83cd265202e446f84a90ec902e63c487770f0e01fc072830525fa1aec736839129220b9400b929b079a4ca46cf877f003e0f841af8011073614143b281cb15fa30c45da80bd02e62a2a03fc30500fe52441ba929e80ff039435d83051daa1e243c3812b00fe0e54190831f07aa180425c81550246000c165839b17820ee470984b90b9602e40b28473193a319409e83c682cb1fcc1af9505277a0e9c2a840b98be63dfc4748f9905f2068c60680b908e5048e2f1800280ff04ac18286bb02461bcc3c3839b0596039435d83051daa1e243bf87770c0212e40aa816506be01fa0b2c6bb05ce009400f850514520f84197846d11e6368457c8def185a349c6f887911bd901fe709846f0fe601fa091c77f0d760c143bb816504221e9c173801f02460bcc1954165860a1aec079836504160dd42a8412b81ca083457f40e582ca14ec35d84210efe1e240b2842b043e10043bb85330e220e543948169000e0c140728aa70fd20274095842f0975059621084010d760c1476a8037076212a40b4816506421b5c1ca43b1884200dc3c4800708021aec1828ed5043e0ec41e782e71332007c225841108b21e243bf87870a6a226438895250729116615a838488971dfc3bb898103e50ec62108375006e54ac3bf84010eee112c0f983b101c9112e182878906ea1e1c23780fd112110be07093ce88571b9429d411b863e046a210c40108421e24182878705960e1435d82e702460e6c07e846f1daa1dfc3bb85a70e0e03941d3835888430dd43c38789073603f42378401060a1dfc3bb86bb043e224437282c303e51006182949106ea08f21eac6bb060a1bca1cdc39b06ea1dfc50743d393ae2aa21cdc6bb060a0b2c49d82e685e7027498742cb8d76087c00883830efe1e241bd8cf105ce0094165889908610b2e1bd86bb07060b9c1658ec50f121192152c2a504f90b2e3c4846d07061e241c0801111e62242033c31f0c36094400f83d080231e1c36f86e50736004200cc4130df100463738777002206e40d894dd0f920e540f9837b0dca019c382801908421db40f4864f054a0f4a033c78900ce0e5400887c90e0a) (ReplayFast.packedGroup 6 0xacc0be879d0e820d6c310854d272e4e042a492dd0d5a1b643fd92e08567321c14f837118d90a964ab837d18da0a7e1a48b5484ab324c07c8ccb0cfe2d5207ccb550c56095405b80f9198a17c43e487d119aa50e46494255853e324c12a833918fd095612a829f07164a3c1c7429f998a11cc12a8cd50b1e07d409f8137114220149d28c8706e20a1e1a48c6c84ab11cc1a48c6d04aa31b466293a70672321c9478c7e84ab0dfc649423b878e13cc27a40ad8476103a01dc03b05f602b211dc005082100960128015041600dc36d42258bfe26d210bcbf1146a2d5a0c5c229031508461088721209605c489d4211822205c482741a38cc213c20c5ccc50452332432a8caa83134c8c0f6800082db368c79a93d282c3082c21b40d187b62ff2050c19109162234178888e81171d2c2478289051a4232039cfd91fca3f5c7e7872100e50216003804d01a2036c0508e7111aa08ac007808b06fa4c1c04285c904a21d84001816102d20e0a0b0c9cf0a71003e20987cf001e245a068c22b011606ec02680071d4a03441be9307057a17240b0803d0001058615484c50985022e00387f901160adc98380b3022a0002045c04d000e03640458161138a1e549e48a0e82c3001c06e87cb1395051e21d93ec8183001c06040678f2e019a08ac109268d02a605482a481db001c1f0409d861a0c3c088406d80da25a2048c1fb0af9015e02b843e807b042426e402983d205b2002c0ed0062027401494c3000a1a8c0488117007a04040ce8aa509ca26a2048c0ed006e22f404e80050052530c35286a300c6183c1a080911351026e1c7809b0715024635286a3012208d408a846706a1045635286a306ba12ec27b857281db2a4c04ec00500c20b1a04dc36306290016002805f80c20222002c00500be0ea4a38809b26de0adc5d2405f8052017c31b8a5a8123265c13184b280bf00142208063074e00dc26e83a9006222f420694c300520cbc0e080411f7218dc18e853508820e9c1d480370826167c04882a9058101061ce831f072900160188037117a00a40028041013a03b402f82e081db00dc45e94c306fe24347dc863700e102760028041006e22f41d480290d460f4402fc6371ea214d2020c005074e00dc1d48031117a1d84a61837106c20d8c02082b70d4611ec1ce832100be010a020c3710082040409a849b124501c61398355286901061d4838106fa0dcc1e282e70d461734a084005806e0ea402080310052530c18a83a7000a22f403880eb013a0644056c2f105fa434204ec037298600a401e8ee5077a02067e48aa480e301c42f88fc90ae62842038c25f064a0c9c38581e909f223aa020c0310052530c18a83a7006e13741d480050ec201042a1829f0c864ef42e289c106ea0adc24e8043121a1d2427c83cf14220c5407582dd077a0d3431740418052530c18a803700e225d43988fc911ca00f42098aa511660b04020838c80e3104c192832703c207a43cf87a706de0acc1c685ad058100160028031806e0202002c037117a1d84a61802900e210341f2811700c6183c2209017047e02b416082a9013a243433b935526de0ea41d381470b3e001418a837d06e20c7c097819b00b226f40d1400580620014076839480630c5c2198031022204540c580430646016425e81610312210475082d12472494c93291992176170c1f9418b886600c476d93e31a0a062c67040ada98600a408b8063006e1d84220840d056e02b4125805f074e1f4c2cf85348347158c233418b86ae0b3c420818990ca1f841e1922f26ba40348f44161a7c61174a3481c70719051e1d382eb0076070476a82e5072a0c8402141178a0a098c0c441018202098c12e90cc8203436c12a90ea81230adc1d4806305e6092c6a989ed0c7e263c2e494f3267a15745364041945a0dba01dc3dd022100a62fe80290f0e0fda014c03b0052084201dc007082600a42fe866d0cca022435286a3081a0ac40b0887b0eda26e2014c7870052183c10d85fd0082001c01d81cb1e750106486867726aa233a01dc0410052018c11f8015202e183c16c8121000e02241f28523007602ac19582eb060a341429e8263012203fe07f91372222131c89440ffa78a13847424091812222d44ee811701fe428484985fb1a960cf43b340ff850e47d41b691e4812343d482e8287116900ee014860f088200ea020c0290c1e110401d80910052018c11f8031002e183c22082d90242086c2fe86410cf20e4c339843308f61a4c00386a50d6e0224289832b0c0a0c14175804120d245ec86991690346045407f81470fee20fc441823522ee1acc57282d30a7a0d5c3ad40ff88864d9a020c3e50bda08941e1871510ba3cec41f936701fe0104828906f0fba419a07fd0d922d61f748c94041808204040d1833f1d424342020c3e5008208ec86840418082435419f8ea0812300a4307844105b204842fe90750316468c8be90db08ae138401d86410cf219cc003808907ca0cac18282eb120645b201dc46708f100a6031823f002a405c018860f08820b64090821b0bfa144432887850666127c219845d05d60fa400386a50cca022420e83ef07ca103439d81cb007603fc83a918922c645f486d918d232a024431d84cf0052085c8b640ff8ca214442fe812105b2183c031823f0062005480b878504360ccc219845d093e)) (q (ReplayFast.packedGroup 6 0x14ea0c0c1e309bd05de19c8c1a82db14742fe83f482bb0be4176910482b31e1c24f4119862a0dc479040e982760bda061c047148208fa058c01d002a08fa049c3110279012e26f8349067a342a01bc0a72add00b62678078803712bc05b801b053e377a00dc0f9189e00b403a801b131a35241bf8e5b0452093c136946508ee0a4a016c02d006e0dfc0ae40379cb603e4016801b131a352401b804b06fa313c1b8887f257636c201bce5b005a02c4729873f006e26346a480f900360df40018c4f0a220dc443f817f030236c2025cbdd0a523822016c02d013200b400d80f917ba377c0ff8e5b27b62144419804b1b624ea471d404b97ba0ddc157402d805a2f746ef81ff189e024c72d93db10ae229c025887e8127377c07c802d00361d342cc940b284e21444198e3b275212046d88e0902ee08da025cbdd1eee14a40bb8e08805b377c5ee84131ca600b4627804b0aee509c98488571eee3b7429488091c12428c2928d488097394c627817f1bbe03e400d8bdd03fe0e645358e5b080e4f6c0b685830186215c428908b101220cc14581a929fa04c4049815901d20752016ce5301f2377c5ee802d1c12012c6d8837b1cb614a408c404ba85a006a016c04b040e394c07c801b006e0094134802d1c7650cc6d8404b9bbe2f742b793090a521484704402d81ae00b4235804b08621f54326837706f6095211bc01b052e08dc13b8578846f377c2b78f77261102c607c80b10b3616646278e5b1c760a840aec98d1a9102c610580f917ba05dc1348e4d02ba006c14b82770af236c471d801b17ba4ea441d80b1016e313a0bbc2db056603e471d81770b3616646278e5b046e0a8600d818f049f0dc46d8423797ba00dc6a4834d084a39620bbc2371bbe0b24162823702ee377c62793af054a227c72d8845054105de5ee8025006e144476e870502ea05dc025824e82ef05dc7f742c9855e2f7211bc2c5189e38ec00d829704160b2c0a788850592144476e830b1b1e170411b90e88597006c1bf8e5b06e203e40c78db085932f746a4814f110a44bc297834d1cb10ace00d8297004a00dc2b782c5189e0acc2c7820b1cb61f341ba889706fe4fac02982cb0d8d0b160128c108567377c5ee8c4f0b1e396c15282af868a3522152cddf17ba104c29283531cb10a864a292d7251e0b241ad8db0853f0e8c16d411b82363d42071c7f92a1d01d603a8ded1e2a001c1504075931a01d4063c4df069e372203acd3106fe32ac69880751c4e031c24d8b08818f389c715801b06fa00fc06383711b5101d615b82af000e2c2407184df00ea38ac698837d03e600fc1cf86f725560eca143c6970ebe1e4a142c7e508c9089602887f2842715141c541d387962c0a083c045020e08fa0d3c6010612540a076c0ed08b5065636994b081130f940b080891125058644983e5000e0f32076c2e101da16c20a0d375000504f6023823f0bce4bba07bc88d051a290a043c7d1214d020e0418037094a4dd416281108107020c024808700ca4c8c044819506fe22b40e9861481074a3404191ad024209748ea408384c64a32012c083000e0a1c01b813d0f3e1e540a48225004a117423180f70b361d640a040f7a676111c1b98520804b001c041813d0f3e1e541128037000603dc13885d1050e29fc0128037050e001c041813d0f2a1e7c1128759042600dc0a0c161071504f601b800301ee001c04185d1121a0a1c2088285027a050423080d51f1a0f642b54141806e075c53f8568827b0a1401b8287027a10442ff80030106001c07b82710ba22434aae8025834e11849f18269004a081c15e84ed02810a1601b8287027a17fc001808301ee117423181d714fe15b42d282138a42058615a8008827b00dc00180f7000e020c2e8890d26aa0a1c3398641027a084c9e493d908ce05842d2413d806e1044142813d1f190a16143803708c6075c53f8a2a842700dc1438411000e020c3398641000603dc138890d26aa084c0d385350b4a13ec29083a91369069e01b846701ae069c00d8297001105861be852081ef020c01b8007000603dc2fe842081ef3f2401b80030a5e001c0419355050e104407b846302c20a7a07bc0370822000c297800701064d54142820b056a1f4421b815f01ed0a1601b828708223f240418039000e14841c7838b054a0d9c6838284854b020c1438521006e000c2978039071615e41f593c90f610a7e01c8007276a28f212ac38f189a2ddc1e040838106104c06087c9050e199c3378007116625bc16f851d07920af2041c2550182020a12ac255050d020e01b80030a6a0a7c3bd8783050e199c33780070e224b5c7a8940909de0e141b08082853f001c1744287850e001c46b4287806e000c0038677050e1f248538fc929ce00dc20880391496030415e4287800e19dc143837f0a6a13bc38888e2850f001c33b80c106c90a169528a3c84ab0e0429041a78b7e11420bec90504c60a120a8c7ff1fb103e65aa828702a232c40be8cc50b2609545aa813701f2332c28a81f506fe0dc466a8c87034e4c4c9d2417d854a11ca0a8cb5501f2332c28d817d053e335466283530d9a0d346498c6d06e2321c3108150853f05f45aa8353069a0acc649417d82fa33544ab829f05670dfc636417d854a11cc4ab80f919962d5428d820108661ee443f858f113e2284422880511b2) (q (ReplayFast.packedGroup 6 0xcf460940c582ea05bc3dd84d508e60594060c657277d02ce13d8324813f001c04f8bab17e62ce47af8bea813f01dc04f8baf167a1f14a298e80813f1edc32b8295105a23b442a809f166253c45d4409f8f6e53b4950407788e62d4c5a38f5f16b101be01c806104560af4a9581d480d70c04ab9838f030617341cd8e6c807300e4030820b260e08ac1be83010006013415a806b135a5314059827701be243c1d7406b80720184115830100060c1c15a821900d618dc0fc92d707e214da035c0390016040c115837106fa13ac1d4830700c20ad410583f9202a247c12193070b92000c026800712ce1044035939101c2158402b819f08a2093c48a406b80c2000c0038465024a23ac075801b067a29d201cc00b00c21c7c15a891b00060ea401c830106fa0dc4030820b021e03bc078952b056a01bc50e82f3064a018400386e104864054145806b0822079c14989fe80df0184a9582b5000e29a41409513013e09bc192833d00de03140a9825b02a101be6c18d5d1afa063c671403980c2082c08780ef01e254ac15a8007045a17242e584c90bb62874227829b082207f2005d3d90182002c9e4806e80170c3c00580070bfe03040a48039004a018437e81d7138a018400183a912cd002e00380c1121a4d5433b80252972194403083c1028a002c2b784ad00ee274c0b084b101d21d141bb837d1b7a08148df908b1b49030606085ff04321dec0128007075e36f415288890b5e112c17442a5800e274c1a287448543059424282a118422ccca1c8c42853713ec4af429389321cc211fc06100060d941808a5a843f0dfc3e6871f256208ac9ec822d002a11a444b93de8017018410380d703ae002a0c0c09901ae06020fcc061084e0c920f2c5a1083d03fe07f826326cd06864688a46821338541aa8bb881c7042407140458076107c377403d808a0a4c03d8365152601741f68293008a0a6c03d80070fa608243b08a3312ea171401e83d50fd901ee02e85d8808b01741f682932646079402287d3056e08241b986a7007a01ec2208240808b0a4c0038203008a267456882a5090e0d1c5b84045800e080c0fc81a10fce0114a8684871d2d080e3e780c683cb144402e8007043e559445a8429094e08fc10181e50f764a8442b88a71f5108fe02e821f2aca1a1c140800704121d8401e85c6843f01740038281043e1f4c10486a70ec200f434385c6843f0a4c2244045952601741f6840d043e08fc022846d08dd0a965ea848715410a7602e83d68527001c1be805d07ae1f64146c4870cbd07e657b84871bad077e02e83ec83bb45b4849828d2425074682e828d2275070614e81de8353497c0abc05d2ac903d63e580c7800e0174507409b80ba0ab204ac047047d024602e867680df01742ff94a280bb01bc02e80ac80df13a4215805d01120ebc332866d0cd614440038005000202540378467018e0f4c3d487d308261a8c15b809b056e1f4c05783a70121031e336805d0112001c1e987a90812368c42b80ab914e21fa037c09500ba02241d786650cda19ac00384130ca215bc03786a30d4a0f4c3d4840903f646fc39d8a3b0a3e14c2037c00700ba0ebc04a808907a619b43d487d3000a0004332866b0a22104c35182b7074e0244037809b92da0472037c1e10ab60da403784a2812319442c0873b012102560028001075e19b4288809b0b3602541048373036e055a04dc3af000a0004332866b0826119c0e8847b015e026c15b837d0412132c1ea853281370ebc003866d0f52104c332866b03a211ec39d86510406102438686c90135025633680070ca2166c57d87a912d61022037c96d086a1b0c4c789c280bb031c04a80ab00ba001c07a806f0b560df42fc87e680df02ac06380951d160174a79840d000201bc1ef85f713a2001c10e8a3f04ce0ed2063d1df018e000207ac05d000a00049da84fd01564a9449989ed08f6263c1c340c7800a0172055c05d0156001400040ab80ba19a4499882708f50196a61800280bb001c20180ab00060adc0d4809529e63a2c02e80652986001c06383e30616294c45e8fb8818f02ac15b81a9012a53cc02e8735000601941f1830b12e902ae0d4809529e602ac02e800300ca0f8c7a8873511c502ae35286a3000601940d480070c3a4dbc20180ab03ba4ed406381330a0217d41ca40ab812a02aa063c9ed0c3a09d4001936f00ba01940d491df03ba4ed404a850302661404947830308f6102c07a81f9053a031a02ec00300ca017424c94828353000c03287cb0ef6123420986a3088a0f8a04dc095000e06a4201402f805e07040a6809a83830ddc425875a812b1a94351866d0cd602b415281c12ae227b430e92a511ee02520e0c2a50d4a1a8c0568293038221ec30c8001000e22f41ca42938cca19ac20982a5052624e44ba42a5815a1a94351866b000e0a94000840d0b6e0abc0e082b114a60c52157c0070cd6199435186a5054a000420980ad081a22fc15785b70cda21ec24685f714a60c541b1898a855f02b420685b71ea22f648a642a5815a1a94351866b0c3a01bc95288f702650a866ec8d8b06722f5a14fc7a10f321e9c36382ab0afd06460c883288527152c24f84cc84ef284c1dd425592560e841c4424f8cae006a11bc5e90b890836106816906d6010a114ce612899078e2f08a0c83ab03cc0c141a98102) (ReplayFast.packedGroup 6 0x263c1b08580801701841828313050100260108061000607bc0058061056a002429d402180c2000c0448021004a14ea010c0c100c2002c0288089000618c4085805700d6008402982b5048a009c1b2847d04d20354055853480a7018400182bd1dce0dd41bf805301650086060808900c2002c028863100ae01ac0858003015e0af4773930f0576004c010843301663abc96b85b90d8a0d8476a854f025214ec2aa83e50f6203144a0826104ce0d5416690db09c603aa059c06129c502be10d8061056a091423e838b01aa109c38c84a880d7238c15a824c80af086c03080030b92174c30e861700d602bcabb8056815f033c06a861b0baa091c12487571daa1aa202bc1030216018400382e903420ea420a8057121e29b2044c0610182001c059808904160ad41d484cb0f024d24126824b02be0474057861b26aa00840b98464818b018407d893704c6401c7fc8ffd14e23ffa059c0c100c2002c028821b000e02cc4bf80c507160af468382d7048e0784a95875d0ea619dc40d40c58016014410d8061056a18dc0628ee7060a033431840b38e0e0304030800b00a2086c00380b304160ad41d486371dce143431880b9071a033418e836306c20d62066c2650eba01aa05cc7770172165a059c707071e0af44f5877701c902260598088818b001c0b582b5075209344b883348183018400586c681670d3c19b851707cd02ae12887110e5d029632c8074813f0aac363408f82ba083a03fc05d0285015602a871f056e015401c87cb00ba001c1bf837500fe1ddc0478597013e1d8413e8a3313ee090204fc2b700aa01fc047837f06ea014c3bb85970899023e02e83ed0f9601543bb837f0826039c02c868912ba25d2037c88d01ee22e202ac37f00de0adc02a805d06ea00e43e58007074e0e040018189080622f43b0827d013e00ec047409f878a03b43448441013b3d44749408f8e6a14ac54d87f3164d01de02e83a480df0adc02e83750f960fb4398853500a625d202ac37f056e29f40a7403980721f2c02e80070ff201548cd82d50802000202ac03900ba1f2c8cd81150b15012e08a8002807307143e5805d233601743e58007028629f497883070ff20bcc08a86c6806b2ee401a8bb902121f4401c8e17069234ac373831880732ee400d8039186604dc2c48201027e228440293a51b4e012c1b88d2a80970d245dc40399772006c04c8e1700720df41b98d2b032a369a01ccbb9006b0d3c6e0400b80160c1c02a803900c2001c115930700060dfc01a83790b9614b451e92a50822254c29d400b80aa00e4030800b120e4a941bf84828017012c105800b00aa08f2005c04b0416015401c800b000e00d41bc8a3d26b61f0423486388097018408780f3057a018408780550072002c1bf822d043e172c17f90b10095015601c806100aa0ad41bf822b045a4ac40f6952b0b9a005c760406b80c210441d740558e3e00e4202823e8073018401c80552a56075c037830d061e0c04035810f040e0e2c03b898f05860c9203bc061007201dc2b780030a224c24044c34307ce0cf4129407780aa00e400580fd08de18e2035c06100aa00e40ed89e080ab00e410c804d020601ac037803900aa0d5c1c580d700ee01340818219073618e203bc00713fa086401c8307009a002c081810b09d601541ab838b038a06cc1cd8077019a018432d8089030a034c14b826d046643dc810953b02e2106a044c04d020608641cd803900c2120a03bc0cd01ae02d403087c70ea201dc0c2808908221cda03bc00701a6114433881cc80ab040c0268039000e088410c805501ae0ddc1cd80771b5612446dc407781ae027405a800700ee0ce40478c72813b001c6ce84911b35023e0ff83390f764efc32b8d6080ef02d4003818117362e4c5a287b71251015618380b50072001c110838b013e07840478055013a029410989c500ee1cec472825710421edc32b8295105a23b442a876f1b46160c5d440a5801600e411082b903ce02948dc8b30814b09ac05a8061000e0a3c41688551b462eac32b9014813b001c5d787c717e62cf45c893cd0676214c5fa882b11ca51141474055813e023c01c80550b21023e0f0804d060e00e40308219084e02944e288e508f9015618380b50072002c02a821304d60ae415080610442023c80a80070cae4e3439a85110b1e4c240d5408f800e03e4410828f0e6a20bc28880aa80ab00e40038055011e05940bf8de706723652047c05503920bac18380b50072002c03082210f6e023c04e84730182037a04ec11302e204dc0bf88f1013a0382047c055013e078401c838b09d60c1c0058061011e05fc329809d8cae324419c8c7c811f02cc2394055813e078401c838b05d613ac18380b500160884047809d00aa11cc0b280b384ae195c472913b06de0ae412e90ec813f00e41c582eb09d6013418380b5001601841108219095205ec0cc81cf013e02cc047809d0b22015423989cd02c9015600381f5034a201c402882d10a6368c02a8c751ada195c14a405583ea0694403882d100622544058805000e0e5c0ad880f00aa379c9e984751ba901563db80c5052a015464840c58f6e0e5c143869b0636440a047c0c5011e05dc615408f826e023a062c17100c2088406280df026204dc077821101c103be003824f191d0386812904b209e0bd42f5822681bf)))) (q (q (ReplayFast.packedGroup 6 0x4eb43668061010e009a015c01f00ba516c05c805d006a293400f802b005e05b428880090ca2126c0fd9309206e02dc05986cd010e063a017c18b003e012c05c805d121a0024044816902c607a404e802f1432011c358867302f6000a023c49300ba17f420b80471f72039a017c0b900ba2434004808902d2059c0b181e1003e0274032801509da027c2e585fd0bfe30142818fb9005e02440e0409f83d2078402e86b1137619ca044c01f0282002405c805d121a007c04e809f25960e4428582710f3e000ca61857b076e02442b48088813f000c00480ad0a0202e402e890d003e027403294c3021a039408a810b0976157c2ae809f02320c541d483a70235027e02e890d0bfa027c37640ad817201740c58009003e027450b850915fe09c400194c32ab605e200fc05d013a0df40734009813a007c02e80b9121217fca0893550012292c0724009815a007ca618008817f126c07c401f81720174486810d0172007c02e84b5017e0df408485a5029216fc067414982da1142067c0b9003e04341be85a500ca13b468240c582160df4a2040bf819e007c25a80c48113006c39a83eb017e126c04440cf8172007c08685fd0dda0df42d283eb00ba4d54308800326de2982062c10d0172007c02e837d021216941d540b9813a0174039c37f01cd007e02e80e7003e0dfc04e402184ce01ca00fc01f017201749aa80210bfe0314749402180ba24340a480210ce5031600280b9015a4ed436340b983020022035c0f9183a02f406740218c823e3200fc021002e4d8403580650b3201744868021003e4da425c80b902da000a05cc315013901ae085802180ca166402e9355004201ac749818080d7000c010c02100ca166402e890d26ca4d5429a853302da02b422c88eb02110086032859900ba4d542cd814d1482011c010853307c61042010c0650b36050200fc06508ba34942cc805d26aa005c00f815302ba17f42ff88e500d601942cc809d00ba14d4010868502dd01ae032859900ba4d5422e801f002e054c2fe815d11ca166c29a8140804301942cd856f00ba19443df9531028601ac062934f00ba064424d80212a8a02e20c8cc5b2a8a2fca062c05d1b72126c062406b8b6a228446c903728de1b3400d849b00d5040e1d48158813b027402e81030ca2064409a88c702a1064602e810882070174089409da7b20274081805d015a03b2081c77b00ba03b43c180650cce19bc206848d053e039436381030546292a0acc2ab0081027600194c302b21cd404e805d02260644075409d813a065417282e100ba24341ba80e6832b042c001409d831604340ca8f51013a1754749409d8006042c173837500ba4d5404e81958006042c22083a90081062e0018181800a05aa0bdca1501c905e608c80e6813f1f444da409180ca1174795406580ca0014048878700ca06540bc852f0122027c283879f00ba236c07381810f1604241bf814f032e11420bcc09100ba06040bd809102f204320bec3b900e905ee02e809101ce0dfc0be8057069605ea0bec18b02f9027e02e863d0cea027c072418b831602420cac05d09550196032809082ef26144d040bf938e4a24391927c80cb01940bb805d01ce1cd45318f8b0652088c1bf884680af02fc0f98cb3017a015a0c5c0dd070204320bbc05d11ad05b602e816c821b017407340f7818e039a03cc19b0aaa0432016c03d027a00b4328947706e60e04058810b01ee166c006881502120a0c08287f10472133c1318078805b1944a3b8373070204f401e81bf044603940ca81b7033206f4016834b034500b61b98651007a0e040728199041202ec08580b100be0ea42f883bf0e9218442e28177020a08e4016818a833302a41548240832b04f41c086510412071c76d827f032903de328837304120e04058810b027a216c07b8a451db606541c084c106920d2c198821704ca2e2c2ba8b90832b51dc10483730702022c0068aae832700449f64007800e0a42017c413005d063e00381d2830b001c2b84037800e00da038c00700e1060e20982848303001c3d14141800e050205fc007017d05ee003823a82ef001c0e5412b800e04aa0b9c00713dd05c6003832c82df001c244416b800e100a0b2c00710d90586003821c82bb104c4c8415b800e250a0a9c413032505460038272828b001c49d4143800e27c2065c007019504fe00387f88273001c3ec4135800e2802098c0071261049620989fa8227001c4d5410f800e2322085c0071179042600384ae8207104c51d40fd88261e6a06cc00701b103ee003813481ef104c23f40f3800e205a078c4130ea903be00384a481db001c4ad40eb800e50d206dc00701b5037600380dc81cf001c16340e5800e0b02070c007159d037e0038ada81af001c56540d5800e2ae2069c0071591033e0038aea819b001c55d40c5800e2bb2060c00715cd02e60038aa2816f001c57e40b3800e2bba057c007160902ae0038abe8113001c58e406b800e2ba2030c00715e9015e0038b0c80a7001c5594027800e2c8a012c007164900860038ab68017001c56e40098a66000a003c0b7000e008407c800903ce0cf409c40098012008400582b505c625fc06082470716014468382d703c2149c0f587950669002e00480210182086c0308ee7057a082c3e886370172002c1c680252a560c74066402584ca) (ReplayFast.packedGroup 6 0x1ad40f28021011600fc1be8081004b0d24044402181ba006e1be802480331c7c009c04b0106007415482ab001e001c02d8013256208bc2e485cb074e18d41d4837f06e20c0400d80190b76010c15f832304f1006e0a581290886010c19182be8033002422881710036006431480208027004c00e82ab001e0ea41a0804b001e0ea400e82ab00b6001c001804f002e14d411a89d906fe0c042d592d708a206ba041c0a7009a036a02dc04b001e0df44ec404b801e016c06e837d0095016e00786b5010600241d483a700de1fc4390801d05560aa402d809d06fa0dfc04f86372772028a04fc00900ae027c27340a380124dbc318409d8102010405040838106011c02f408380121ad43184037806e003c1be822a80e7104402e4025809608ac1c0820900da00d403f86f11e4e07140d9808101064bec35c80250832099404e80a3131201cc176910304b24382039c0a302da023c86990db0156433412d8fe7000a0ff403940ab8d36026a051c2ef05f213848b4409d813a0bbc17c916a813b440417690d88107071407f404b84560714040806d006a00ec97d804a80db1c5c1be85be806b00d41b985be806b00d41b8822a8097114403f403586e20dd4036809d00960dcc04980830d9202040a280b50d8e014400e8103011e26cc01a91df01a100d60398ca7194202ac01a81f708e501b6025837301260dc409f81450d8e0074081806c81270014071408386e60dc4040801d028a0ea401d81590d8d012e025818d0146383c001404b8006012c10483b080f3126c04d407186e20202034c37f010100be005802e80cb004444b4053800a017a024c2ab00a5001e003805e808f001c00280490652011a024c007000a00241f280490d06055403287230e4e095492586eb0512045c02891fc80cb098c0aa8255247a1bac144914d00a247c2024c005008f1cd402a4027804e0cf402340078a82001c0028009001e020c034804901ba05dc0b880c30e420952024c069000a001c00780492646002406180b1021604541b883a7017601e41aa89be800f001c00280690242030c12a825d21cd001e00287350125001603880050a5e003c03f80af016e003c03d80070202183c0328104816f031409e40078112001c09d80b386fa0202057c00f00fe05cc0858541264604847e4837d0ae6030c47540ad852e007203bc1e30cae01da039c0730cae00d2052c0a5003501ce057849b00690006000807280d700040354035800200d2003c001000d01c600080708037000400d409f8002068a041c0010105026e00080f8812700040b7409180020592044c00102a1021e0008134810b000409840818002044a03fc001021101ee00080f280ef00047bb40758002397a034c00101dd017600080ec80ab0004075405380021a42023c00117e100f60008052807300045c6402b80023122013c0011b2d007600080e4801f039c000c0010f9601540634001805600e415b858b00720adc00e802b00ba003c23480c90fa6009c30586870d120004058810b089e510401e840d008e14d4040829d087209040008b270201011e058802b03be003c02e85dd1d5e04940348049048100f615b801d00560174007846901921f4c013860b0d12103c749807b05324b2c12080688073080c03a4001805600f400080031f02162c15b80748057011c10182b715261f3c01580010e3e057a015ca93000600e410182b70f9e0074015800f00ba01fc23784690a6607c408e403995261b1a015c1a9000227b4101401d803a003c02e90b10056032c1aa84de805700e415b83af001e017414e81570b16137c058813d02c200ac3b4803d050212fc082403980724a7414e812680730074007805d21610076140803913b2021400e80b100ee0002042c03913b210b42e5822f002604b42db8077875e10441808066807300e403b86b50d8d01de01c800f00ba18c201cd2bf001e0174120860b02ae135c013400f801e00f408a400f800601dc3e78039013601fc013800f0d1221c4000858b1dce09d408e8533141608341d381bb10bd01de04382bd00020aa403b8085089a05a428c4085800614ec0428410810f01dc1be800304be0f5429a4085a54a000203bc13f010a017403a87d3056e10043634075851a04e2039c07306222402039c09304621b1c076813100120c440a7814700e61ce42e34073a9ba047c036c41100cf04cc952406580c60a8c0588f4c80c3110402040478a7605aa017c0110e6900661da845500e9002e00c800b02550066039837f01e9002e005837f008d002e2978511001200443e48047070201541ba8109108e056c44b802f00160064030400b81f6037c070800b087a1d1c2508d17111501860ad80bd093601845bc8d4f02fe1e3ca2b402f817e035200cc00900221f242b7878d00ee1d340c240118022000c032858c802300bc2c686e700221e2437286df00320274098846f028a04fc0c1402f8dca1b7c01787890dce29dc383842f26de51dc530819d09a64532032c6df0dca061c00c80e480c3002c24d8d50805f00bc023c7c901ed00be02a810880570624072400d83260032014c7a700cd009e02e86a6804b0764014401f80da3b9a004c025005e02e4004805d0a5e007c32880eb026a043c0a88165216500960178009030200ac05c816d07fe144400f805d28ba125424b801b004a)) (q (ReplayFast.packedGroup 5 0x204085822104c60bb400783a902020184881400b804e0d5419f8038800b003c0098535001600d400680090002001403f837506e2004400a835f034e3bf200ac00b06ea0dc40068013006a1f4403f83a700221cac004800104ee08dc4d985a507d64fac0454011829e020404380e90111002e009800d000a00643e68011002a01fc005837f00360dfc0a7807f003a12e401d8987002d00761bf81550966261c202948b002d006e0a78009000203740a28065096e1c4a008c0190026004429a4019801a14440a1807f010e3ea42c388a1100a236400d8089003200f4243802a80371344242849b018100660d68137274a01aa00ac53500270224297835500a9003602e837d06e6004c4c382a70752082409180810132005432580450752004c000801d002a008c2e285cb0ba60df41b9898701520a9c104812326b6020400d8009038606c40dc88f308d603f427f8033001a05f200ac37306fa004c4c383a904120a0c48081230102000401d8aaf267e14bc3958a13046d004e1be801b0012004c11692b10b9600542e3808480270174002801b0025005e004801702220bc482a90f10516441200bc2fd07b9004e0048630800300240428013000211a2009c017001e0084009800f001200d400b800100fa051409f809310b6019c03940178c1e000a009c013001e0074028806d006a0aac15483a9074e005c01480590a7e05641e8831d025e091c1d6809701e200243014017862a00ec0404013801e0e9c0038003260e17249e4801d001e0c1c115804d0002004c00b81b501b1005e1548043057e007c0b4863729c5004e232837d01b900060008037001e0ea4000801d0556003c003800300264fac48392b10c6e005c0208a5a8027003c1be8013001211bc1d38371003213142ac854e80330004007837f06020df4003800300260024237801d055616942ab806709b2143c4a340018012006430780190026003c00e845f007e051400183a9055600d40008049005a01fa024c049027e0514001885b25ae14cc099841080934a94039403f8036000a016c23508a1006635a86310d6a000408280530fe605d404440018012003c000802d00261ad4036846f003201b41d48081013a047c050402d8c8a185c02440198d6a01b41d483a7038601bc1bf85a5012215642ab8055098a3f2428740138032003c01080130e3e006400486b500a618c200cc019003a0aa4155800f0026002435a8a950752000c158806325c608943f8872704c600b404f80570f1241dc8398c3f014900b600783a706e60df404a80810aa200b4047401982e6006400180630bad006600c800f0026004400e82ab0012) (q (ReplayFast.packedGroup 3 0x195c0348012801701d47a8800a802702347a882288023003c01787d10be201da006c0110026003c001816b0fa217c40064011801e01a4008401380f2034c1aa8088802301e406b800f0a2202cc239887f114220142c781fb011201fc09b93a500e20332006c009000e026c4278a79001a0174002807a801b000c006803100bd0036006805f00a600241f281070022011c13182eb04420c14009800113ca07440ee83fb08a5004e51386eb0c12136c79c401184c600341758009020e08840ce9249214201448f280ad11b9003609e808102160034008826305da0554007837310b6440a008c2f9010100360408223164e) (ReplayFast.packedGroup 0 0x4a0034007805d000a000c00380010012453410a80110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33726 : (runProg 6 (evenMask 217) (s33726,get4 s33726 0) p33726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h48 h76 h84 h86 h88 h92 h94 h98 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z6759,(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4506,(R Z7595 u98 98),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1832,(R Z5085 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2576 113),(R Z5766 u103 103),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3696,Z6924,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1072 u86 86),Z4708,(R Z7846 u116 116),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5350 u86 86),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z2815 63),Z5962,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3976 u76 76),Z7103,(R Z374 u24 24)⟩,⟨(R u94 Z1319 94),Z4865,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2229,(R Z5493 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6202,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4168,(R Z7256 u98 98),(R u15 Z630 15)⟩,⟨(R u94 Z1542 94),(R Z4981 u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2357,Z5623,Z2357,Z2357⟩,⟨Z3217,Z6580,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,Z6791,(R u65 Z26 65)⟩,⟨Z864,Z4552,(R Z7739 u98 98),Z864⟩,⟨Z1893,(R Z5140 u103 103),Z1893,Z1893⟩,⟨Z2652,(R Z5795 u103 103),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R Z6998 u98 98) u116 116),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4749 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z5377 u86 86),Z2084,Z2084⟩,⟨(R Z2881 u24 24),Z6016,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4030,Z7148,(R u65 Z441 65)⟩,⟨Z1383,Z4897,Z1383,Z1383⟩,⟨(R u48 Z2253 48),Z5536,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u28 Z3086 28),Z6242,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z682,Z4316,Z7286,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5003 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5663,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z6628,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z6875 u116 116),(R u1 Z44 1)⟩,⟨Z937,Z4612,(R Z7762 u98 98),Z937⟩,⟨Z1931,Z5164,Z1931,Z1931⟩,⟨(R u113 Z2732 113),(R Z5825 u103 103),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z263,Z3813,Z7030,Z263⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4790 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2138,(R (R Z5397 u86 86) u106 106),Z2138,Z2138⟩,⟨(R u113 Z2955 113),Z6082,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,(R Z4072 u76 76),Z7173,Z481⟩,⟨(R u28 Z1404 28),(R (R Z4938 u76 76) u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2301,(R Z5563 u103 103),Z2301,Z2301⟩,⟨(R u63 Z3128 63),Z6314,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4390 u103 103),(R Z7367 u116 116),Z715⟩,⟨Z1734,(R (R Z5022 u76 76) u106 106),Z1734,Z1734⟩,⟨(R u49 Z2517 49),Z5714,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3271 63),Z6696,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,Z6900,(R u65 Z116 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4648 u103 103),Z7803,(R u28 (R u20 Z984 20) 28)⟩,⟨Z1960,(R Z5327 u86 86),Z1960,Z1960⟩,⟨Z2778,Z5862,Z2778,Z2778⟩⟩,⟨⟨(R Z299 u86 86),Z3861,Z7055,(R Z299 u86 86)⟩,⟨Z1282,Z4824,Z1282,Z1282⟩,⟨Z2154,Z5432,Z2154,Z2154⟩,⟨Z2995,Z6150,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u76 76),Z7198,(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),(R Z4960 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2340,Z5595,Z2340,Z2340⟩,⟨Z3183,Z6436,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z747 79),(R Z4444 u106 106),(R Z7447 u98 98),(R u79 Z747 79)⟩,⟨Z1815,(R (R Z5041 u76 76) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R Z5736 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6728 u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3456,Z6763,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4516,Z7622,(R u79 Z787 79)⟩,⟨(R u40 Z1837 40),Z5100,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2596 49),(R Z5771 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3704,Z6937,(R (R Z192 u76 76) u84 84)⟩,⟨Z1083,Z4732,(R Z7850 u116 116),Z1083⟩,⟨(R u40 Z2040 40),(R Z5363 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2837 127),Z5972,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4000,(R Z7128 u98 98),(R u88 Z391 88)⟩,⟨Z1323,(R Z4869 u106 106),Z1323,Z1323⟩,⟨Z2237,Z5511,Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6214,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R Z7262 u116 116),(R u79 Z645 79)⟩,⟨(R u94 Z1549 94),(R Z4985 u76 76),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u48 Z2361 48),(R Z5630 u103 103),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3222 94),(R Z6590 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R Z6839 u98 98),(R u65 Z30 65)⟩,⟨Z889,Z4565,(R Z7744 u98 98),Z889⟩,⟨(R Z1918 u103 103),Z5146,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u20 Z2666 20),(R Z5800 u106 106),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z7006 u116 116),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4758,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,(R (R Z5382 u86 86) u103 103),Z2096,Z2096⟩,⟨Z2912,Z6024,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z4042,(R Z7160 u116 116),(R u65 Z450 65)⟩,⟨(R Z1390 u92 92),(R Z4906 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2260 48),(R Z5543 u103 103),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3092,Z6260,Z3092,Z3092⟩⟩,⟨⟨(R Z694 u30 30),Z4328,(R Z7290 u116 116),(R Z694 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5007 u76 76),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2399 u106 106),(R Z5673 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3258 127),(R Z6664 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,Z6880,(R u65 Z64 65)⟩,⟨Z963,(R (R Z4621 u103 103) u106 106),(R (R Z7766 u98 98) u116 116),Z963⟩,⟨(R u40 Z1935 40),(R Z5169 u103 103),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2743 113),(R Z5837 u103 103),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z270,Z3823,(R Z7035 u116 116),Z270⟩,⟨Z1235,(R Z4797 u86 86),Z1235,Z1235⟩,⟨Z2142,(R (R Z5402 u86 86) u106 106),Z2142,Z2142⟩,⟨Z2965,Z6096,Z2965,Z2965⟩⟩,⟨⟨Z485,(R Z4080 u76 76),Z7180,Z485⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z4942 u76 76) u86 86),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2313,(R Z5569 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z6332,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4404,(R Z7389 u116 116),(R u15 Z726 15)⟩,⟨Z1765,(R Z5027 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R Z5718 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6706 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z6907 u98 98),(R u65 Z127 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4656 u106 106),Z7813,(R (R u20 Z993 20) u24 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5333 u86 86) u106 106),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2790,Z5882,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z317 15),Z3874,Z7064,(R u15 Z317 15)⟩,⟨Z1287,(R Z4842 u106 106),Z1287,Z1287⟩,⟨Z2191,(R Z5447 u106 106),Z2191,Z2191⟩,⟨Z3006,Z6164,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u86 86),(R Z7217 u98 98),(R u79 Z557 79)⟩,⟨(R u94 Z1483 94),(R Z4967 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2344,(R Z5601 u106 106),Z2344,Z2344⟩,⟨Z3198,Z6448,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),Z4460,(R Z7452 u98 98),(R u79 Z751 79)⟩,⟨Z1820,(R Z5046 u76 76),Z1820,Z1820⟩,⟨(R u49 Z2542 49),Z5750,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3366,(R Z6738 u98 98),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z6775,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4524 u103 103),Z7629,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5113,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2607 49),Z5776,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3724,Z6945,(R u1 Z200 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4738 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5368 u86 86),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R Z2855 u103 103),(R Z5992 u98 98),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z406,Z4009,(R (R Z7134 u98 98) u116 116),Z406⟩,⟨(R u94 Z1333 94),(R Z4878 u103 103),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2242,Z5515,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R Z6222 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4262 u86 86),Z7278,(R u79 Z656 79)⟩,⟨Z1553,(R Z4990 u76 76),Z1553,Z1553⟩,⟨Z2365,(R Z5636 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3534,(R (R Z6845 u98 98) u116 116),Z35⟩,⟨(R Z914 u84 84),Z4584,(R Z7754 u98 98),(R Z914 u84 84)⟩,⟨(R Z1923 u103 103),(R Z5150 u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2706 49),Z5810,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7014,(R u65 Z239 65)⟩,⟨Z1174,Z4763,Z1174,Z1174⟩,⟨Z2121,(R Z5387 u86 86),Z2121,Z2121⟩,⟨(R u49 Z2929 49),Z6036,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z460,(R Z4052 u76 76),(R Z7164 u116 116),Z460⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z4910 u76 76),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5552 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6280,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u94 Z703 94),Z4348,(R Z7304 u116 116),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5012 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z5690 u106 106),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3262 127),Z6676,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z6884,Z88⟩,⟨(R Z967 u84 84),(R Z4630 u103 103),Z7775,(R Z967 u84 84)⟩,⟨(R u40 Z1939 40),(R Z5176 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2753,(R Z5842 u106 106),Z2753,Z2753⟩⟩,⟨⟨Z282,Z3830,Z7040,Z282⟩,⟨Z1259,Z4815,Z1259,Z1259⟩,⟨Z2146,(R Z5411 u86 86),Z2146,Z2146⟩,⟨Z2981,Z6106,Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4090 u76 76) u103 103),(R Z7185 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R (R Z4946 u76 76) u86 86),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2326,Z5578,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6348,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4420,(R Z7395 u116 116),(R u15 Z732 15)⟩,⟨Z1786,(R (R Z5031 u76 76) u103 103),Z1786,Z1786⟩,⟨(R u113 Z2529 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z6714,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z139,Z3665,Z6912,Z139⟩,⟨Z1037,(R Z4668 u106 106),Z7833,Z1037⟩,⟨(R u40 Z1978 40),(R Z5339 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2800,Z5918,Z2800,Z2800⟩⟩,⟨⟨(R u79 Z331 79),Z3879,Z7069,(R u79 Z331 79)⟩,⟨(R u28 Z1292 28),Z4850,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R Z2212 u47 47),(R Z5465 u103 103),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3014 u106 106),Z6174,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u28 Z579 28),Z4148,Z7226,(R u28 Z579 28)⟩,⟨(R u94 Z1527 94),(R (R Z4971 u76 76) u103 103),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u48 Z2349 48),Z5607,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3203 u30 30),(R Z6552 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z755 79),Z4472,(R Z7480 u116 116),(R u79 Z755 79)⟩,⟨(R u40 Z1824 40),(R Z5054 u76 76),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2546 49),Z5756,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z6745 u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z6783 u98 98),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4536,(R Z7735 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5125,Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R (R Z5789 u103 103) u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R Z6993 u98 98),(R u1 Z211 1)⟩,⟨Z1141,(R (R Z4744 u76 76) u106 106),Z1141,Z1141⟩,⟨(R u40 Z2049 40),(R Z5373 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2870,Z6000,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z426 1),(R Z4020 u103 103),Z7140,(R u1 Z426 1)⟩,⟨(R u28 Z1343 28),(R Z4884 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u48 Z2248 48),Z5532,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3079,Z6230,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z660 79),(R Z4280 u86 86),Z7282,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4996 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2382,Z5652,Z2382,Z2382⟩,⟨(R u127 Z3250 127),(R Z6618 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R Z6853 u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z923 20),(R Z4596 u106 106),(R Z7758 u98 98),(R u20 Z923 20)⟩,⟨(R u40 Z1927 40),(R Z5158 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2717 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z255,Z3794,Z7025,Z255⟩,⟨(R u88 Z1218 88),(R Z4785 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),(R (R Z5392 u86 86) u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6064 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z474,(R Z4064 u76 76),Z7169,Z474⟩,⟨(R u28 Z1400 28),(R Z4918 u76 76),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5558,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6288,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u94 Z709 94),Z4368,(R Z7357 u98 98),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5018 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),Z5706,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6684,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z6895,(R u1 Z101 1)⟩,⟨(R u20 Z974 20),(R Z4640 u103 103),Z7792,(R u20 Z974 20)⟩,⟨Z1943,Z5190,Z1943,Z1943⟩,⟨Z2769,(R Z5850 u106 106),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u86 86),Z3847,Z7049,(R Z294 u86 86)⟩,⟨Z1264,(R Z4819 u106 106),Z1264,Z1264⟩,⟨Z2150,Z5418,Z2150,Z2150⟩,⟨Z2989,(R Z6132 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z517 15),(R Z4098 u76 76),(R Z7192 u98 98),(R u15 Z517 15)⟩,⟨Z1465,(R (R Z4951 u76 76) u86 86),Z1465,Z1465⟩,⟨Z2330,Z5585,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6420,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4428,(R Z7420 u116 116),(R u79 Z743 79)⟩,⟨Z1800,(R (R Z5036 u76 76) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2533 113),(R Z5731 u103 103),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6721 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3689,Z6916,(R u20 Z161 20)⟩,⟨Z1064,Z4692,Z7839,Z1064⟩,⟨(R u40 Z1984 40),(R (R Z5344 u86 86) u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2804 u86 86),Z5954,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z349 u103 103),Z3883,Z7081,(R Z349 u103 103)⟩,⟨(R u28 Z1302 28),Z4859,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,(R (R Z5481 u103 103) u106 106),Z2219,Z2219⟩,⟨Z3018,(R Z6194 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z587,(R Z4158 u103 103),(R Z7252 u98 98),Z587⟩,⟨(R u94 Z1533 94),(R Z4976 u76 76),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2353,Z5615,Z2353,Z2353⟩,⟨Z3211,(R Z6564 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z761 15),(R Z4484 u103 103),Z7485,(R u15 Z761 15)⟩,⟨Z1828,(R Z5078 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2550 49),(R (R Z5761 u103 103) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,Z6749,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z6760,(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4508,(R Z7596 u98 98),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1833,(R Z5087 u86 86),Z1833,Z1833⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5767 u103 103),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3697,(R Z6929 u116 116),(R Z189 u76 76)⟩,⟨(R Z1074 u86 86),Z4721,(R Z7847 u116 116),(R Z1074 u86 86)⟩,⟨(R u40 Z2037 40),(R Z5351 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z2820 63),Z5964,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3980,(R Z7104 u116 116),(R u88 Z382 88)⟩,⟨(R u94 Z1320 94),Z4866,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2230,Z5506,Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z6204,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4170,Z7257,(R u15 Z632 15)⟩,⟨(R u94 Z1545 94),(R Z4982 u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2358,Z5624,Z2358,Z2358⟩,⟨(R u94 Z3218 94),Z6582,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,Z6813,(R u65 Z27 65)⟩,⟨(R u20 Z875 20),(R Z4560 u103 103),(R Z7740 u98 98),(R u20 Z875 20)⟩,⟨Z1894,(R Z5141 u106 106),Z1894,Z1894⟩,⟨(R u20 Z2654 20),(R Z5796 u106 106),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z6999 u98 98),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z4750 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2086,(R Z5379 u86 86),Z2086,Z2086⟩,⟨(R u88 Z2889 88),(R Z6018 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,Z7151,(R u65 Z446 65)⟩,⟨Z1387,Z4901,Z1387,Z1387⟩,⟨(R u48 Z2254 48),Z5539,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u28 Z3087 28),Z6244,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z689,Z4318,(R Z7287 u116 116),Z689⟩,⟨Z1606,(R (R Z5004 u76 76) u103 103),Z1606,Z1606⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5664 u103 103),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z6654,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,Z6876,(R u1 Z45 1)⟩,⟨Z943,Z4616,(R (R Z7763 u98 98) u116 116),Z943⟩,⟨Z1932,(R (R Z5165 u103 103) u106 106),Z1932,Z1932⟩,⟨(R u113 Z2733 113),(R Z5831 u103 103),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z264,Z3814,(R Z7031 u116 116),Z264⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4791 u86 86) u103 103),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2139,(R (R Z5398 u86 86) u106 106),Z2139,Z2139⟩,⟨(R u113 Z2956 113),Z6088,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z482,(R Z4074 u76 76),Z7175,Z482⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z4939 u76 76) u86 86),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2302,(R Z5564 u103 103),Z2302,Z2302⟩,⟨(R u63 Z3136 63),Z6320,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4392 u103 103),Z7368,(R u94 Z716 94)⟩,⟨Z1735,(R Z5023 u76 76),Z1735,Z1735⟩,⟨(R u49 Z2518 49),Z5715,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6700,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z6901,(R u65 Z117 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z4652 u106 106),Z7804,(R u28 (R u20 Z985 20) 28)⟩,⟨Z1970,(R Z5329 u86 86),Z1970,Z1970⟩,⟨Z2781,Z5866,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R Z7058 u98 98),(R u15 Z308 15)⟩,⟨Z1283,Z4827,Z1283,Z1283⟩,⟨Z2155,Z5434,Z2155,Z2155⟩,⟨Z2998,Z6152,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z551 79),(R Z4114 u76 76),(R Z7199 u116 116),(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),(R Z4963 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2341,Z5598,Z2341,Z2341⟩,⟨Z3188,(R Z6440 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z748 79),Z4446,(R Z7448 u98 98),(R u79 Z748 79)⟩,⟨(R Z1817 u103 103),(R Z5042 u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2538 113),(R Z5737 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z6729,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,Z6764,(R u1 Z9 1)⟩,⟨(R u79 Z792 79),Z4518,(R Z7624 u116 116),(R u79 Z792 79)⟩,⟨Z1838,Z5106,Z1838,Z1838⟩,⟨(R u49 Z2597 49),(R Z5772 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3718,Z6941,(R (R Z193 u76 76) u84 84)⟩,⟨Z1086,(R Z4733 u76 76),Z7851,Z1086⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5364 u86 86),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z2841 127),Z5978,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4002,(R Z7131 u98 98),(R u88 Z393 88)⟩,⟨Z1324,Z4873,Z1324,Z1324⟩,⟨Z2238,Z5512,Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6216,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4184,Z7263,(R u79 Z646 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z4986 u76 76),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u48 Z2362 48),(R Z5631 u103 103),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u94 Z3223 94),(R Z6592 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R Z6842 u98 98),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4578,(R (R Z7745 u98 98) u116 116),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1919 u103 103),Z5147,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u20 Z2667 20),(R Z5801 u106 106),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7007,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z4759,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,(R (R Z5383 u86 86) u106 106),Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z6028,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4044,Z7161,(R u65 Z452 65)⟩,⟨(R Z1392 u92 92),(R Z4907 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2261 48),Z5548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3100,Z6264,Z3100,Z3100⟩⟩,⟨⟨(R Z695 u30 30),Z4336,(R Z7291 u116 116),(R Z695 u30 30)⟩,⟨Z1659,(R Z5009 u76 76),Z1659,Z1659⟩,⟨(R (R Z2400 u106 106) u112 112),Z5679,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z6668,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R Z6881 u116 116),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R Z4622 u103 103) u106 106),(R (R Z7767 u98 98) u116 116),(R Z964 u84 84)⟩,⟨(R u40 Z1936 40),(R Z5172 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2744 113),(R Z5838 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z272,Z3826,Z7036,Z272⟩,⟨Z1241,(R Z4798 u86 86),Z1241,Z1241⟩,⟨Z2143,(R Z5405 u86 86),Z2143,Z2143⟩,⟨Z2971,Z6100,Z2971,Z2971⟩⟩,⟨⟨(R Z506 u76 76),(R Z4084 u76 76),Z7182,(R Z506 u76 76)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z4943 u76 76) u86 86),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2317 u47 47),(R Z5570 u106 106),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3152 127),Z6336,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4410,Z7391,(R u15 Z727 15)⟩,⟨Z1782,(R Z5028 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2526 113),Z5722,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6708 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z6908,(R u65 Z128 65)⟩,⟨Z1023,(R Z4661 u106 106),Z7814,Z1023⟩,⟨(R Z1974 u104 104),(R Z5335 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2791,Z5886,Z2791,Z2791⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R Z7065 u116 116),(R u15 Z318 15)⟩,⟨Z1288,Z4846,Z1288,Z1288⟩,⟨Z2203,(R Z5457 u106 106),Z2203,Z2203⟩,⟨Z3009,Z6168,Z3009,Z3009⟩⟩,⟨⟨(R Z562 u76 76),Z4132,Z7223,(R Z562 u76 76)⟩,⟨Z1490,(R Z4968 u76 76),Z1490,Z1490⟩,⟨Z2345,Z5603,Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R Z6536 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z752 79),Z4464,(R Z7458 u116 116),(R u79 Z752 79)⟩,⟨Z1821,(R Z5048 u76 76),Z1821,Z1821⟩,⟨(R u49 Z2543 49),(R Z5753 u103 103),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z6742,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R Z6776 u116 116),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4528 u106 106),(R Z7630 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5116,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u49 Z2610 49),Z5777,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3729,(R Z6968 u116 116),(R u1 Z201 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4740 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5370 u86 86),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2859,Z5994,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),Z4014,(R Z7135 u98 98),(R u1 Z411 1)⟩,⟨Z1334,(R Z4880 u103 103),Z1334,Z1334⟩,⟨(R u48 Z2243 48),Z5518,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,(R Z6224 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),(R Z4272 u86 86),Z7279,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2366,(R Z5637 u106 106),Z2366,Z2366⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6610,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R Z6846 u98 98),(R u1 Z37 1)⟩,⟨(R Z915 u86 86),(R Z4590 u103 103),(R Z7755 u98 98),(R Z915 u86 86)⟩,⟨Z1924,Z5154,Z1924,Z1924⟩,⟨(R u49 Z2707 49),Z5814,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3773,Z7015,Z244⟩,⟨Z1181,Z4765,Z1181,Z1181⟩,⟨Z2125,(R Z5388 u86 86),Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6038,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,(R (R Z4058 u76 76) u86 86),Z7165,Z463⟩,⟨(R u28 Z1397 28),(R (R Z4913 u76 76) u103 103),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5554,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3120 u92 92),(R Z6282 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u94 Z705 94),Z4352,Z7306,(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5013 u76 76) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5692 u106 106),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3263 127),(R Z6678 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,Z6886,(R u1 Z91 1)⟩,⟨Z969,(R Z4632 u103 103),Z7786,Z969⟩,⟨(R u40 Z1940 40),(R Z5177 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2762,(R Z5844 u106 106),Z2762,Z2762⟩⟩,⟨⟨Z284,Z3831,(R Z7043 u98 98),Z284⟩,⟨Z1260,Z4816,Z1260,Z1260⟩,⟨Z2147,(R Z5415 u86 86),Z2147,Z2147⟩,⟨Z2984,Z6108,Z2984,Z2984⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4092 u76 76) u103 103),Z7186,(R Z510 u106 106)⟩,⟨(R u28 Z1413 28),(R (R Z4947 u76 76) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2327,Z5579,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6410 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4422,(R Z7396 u116 116),(R u15 Z738 15)⟩,⟨Z1788,(R (R Z5033 u76 76) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R Z5727 u103 103),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),Z6715,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z6913,Z141⟩,⟨Z1046,(R Z4672 u106 106),Z7835,Z1046⟩,⟨(R u40 Z1980 40),(R Z5340 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2801 u86 86),Z5922,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,Z7077,(R u79 Z334 79)⟩,⟨Z1296,(R Z4851 u103 103),Z1296,Z1296⟩,⟨(R Z2214 u47 47),(R Z5466 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3015 u106 106),Z6176,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z580,Z4150,(R Z7248 u98 98),Z580⟩,⟨(R u94 Z1529 94),(R (R Z4972 u76 76) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u48 Z2350 48),Z5608,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,(R Z6556 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4476,Z7481,(R u79 Z757 79)⟩,⟨(R u40 Z1825 40),(R Z5055 u76 76),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2547 49),Z5758,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,Z6746,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z6784,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4542,(R Z7736 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5126,Z1873,Z1873⟩,⟨(R u113 Z2635 113),(R Z5791 u103 103),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R Z6995 u98 98),(R u1 Z212 1)⟩,⟨(R Z1150 u24 24),(R Z4745 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5374 u86 86) u103 103),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u40 Z2871 40),Z6008,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4022 u106 106),Z7141,(R u65 Z434 65)⟩,⟨(R u28 Z1345 28),(R Z4886 u106 106),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨(R u48 Z2249 48),Z5533,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u28 Z3080 28),Z6232,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z669,(R (R Z4288 u86 86) u106 106),Z7283,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4999 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2383,Z5654,Z2383,Z2383⟩,⟨(R u127 Z3251 127),(R Z6620 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,Z6854,(R u1 Z41 1)⟩,⟨(R u20 Z924 20),Z4600,(R Z7759 u98 98),(R u20 Z924 20)⟩,⟨(R u40 Z1928 40),Z5160,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2719 49),(R (R Z5820 u103 103) u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z259,Z3795,Z7026,Z259⟩,⟨(R u88 Z1228 88),(R Z4787 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R (R Z5394 u86 86) u103 103),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6068,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z475,(R Z4066 u76 76),(R Z7170 u116 116),Z475⟩,⟨(R u28 Z1401 28),(R Z4919 u76 76),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5559 u103 103) u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3124,Z6290,Z3124,Z3124⟩⟩,⟨⟨(R u94 Z711 94),Z4370,(R (R Z7359 u98 98) u116 116),(R u94 Z711 94)⟩,⟨Z1729,(R Z5019 u76 76),Z1729,Z1729⟩,⟨(R u49 Z2514 49),Z5708,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z6686,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z6896,(R u1 Z103 1)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4642 u103 103),Z7793,(R u28 (R u20 Z978 20) 28)⟩,⟨Z1944,Z5191,Z1944,Z1944⟩,⟨Z2773,(R Z5851 u106 106),Z2773,Z2773⟩⟩,⟨⟨(R Z296 u86 86),Z3848,(R Z7050 u116 116),(R Z296 u86 86)⟩,⟨Z1265,Z4820,Z1265,Z1265⟩,⟨Z2151,(R Z5424 u106 106),Z2151,Z2151⟩,⟨Z2990,Z6136,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z518 15),(R Z4100 u76 76),Z7193,(R u15 Z518 15)⟩,⟨(R Z1470 u30 30),(R Z4952 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2331,Z5586,Z2331,Z2331⟩,⟨Z3175,Z6428,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4436,Z7421,(R u79 Z744 79)⟩,⟨(R Z1812 u103 103),(R (R Z5037 u76 76) u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2534 113),(R Z5732 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z6722,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,Z3690,Z6917,Z163⟩,⟨Z1065,Z4698,(R Z7841 u116 116),Z1065⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5345 u86 86) u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R Z2805 u86 86),Z5956,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z353,Z3885,(R Z7097 u98 98),Z353⟩,⟨(R u28 Z1303 28),(R Z4860 u103 103),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2223,(R Z5489 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R Z6196 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4160 u103 103),(R Z7253 u98 98),Z618⟩,⟨(R u94 Z1536 94),(R Z4977 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2354,Z5616,Z2354,Z2354⟩,⟨(R u94 Z3212 94),(R Z6566 u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4488 u106 106),(R Z7486 u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1829 40),(R (R Z5080 u86 86) u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2551 49),(R Z5762 u103 103),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R Z6754 u98 98),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z6761 u116 116),(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4512,Z7604,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1834,Z5093,Z1834,Z1834⟩,⟨Z2594,(R Z5768 u106 106),Z2594,Z2594⟩⟩,⟨⟨(R Z190 u84 84),Z3701,Z6930,(R Z190 u84 84)⟩,⟨Z1075,Z4724,Z7848,Z1075⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5356 u86 86) u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z2826 63),Z5968,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3992,Z7105,(R u88 Z385 88)⟩,⟨(R u94 Z1321 94),Z4867,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2235,Z5509,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6210,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4172,Z7260,(R u15 Z633 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z4983 u76 76) u103 103),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u48 Z2359 48),(R (R Z5625 u103 103) u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3220,Z6584,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3510,Z6816,(R u65 Z28 65)⟩,⟨(R u20 Z876 20),(R Z4562 u106 106),(R Z7742 u98 98),(R u20 Z876 20)⟩,⟨Z1896,Z5143,Z1896,Z1896⟩,⟨(R u20 Z2660 20),(R Z5797 u106 106),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R Z7000 u98 98),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4752 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2089,(R Z5380 u86 86),Z2089,Z2089⟩,⟨(R u88 Z2900 88),(R Z6020 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,Z7158,(R u65 Z447 65)⟩,⟨(R Z1388 u92 92),Z4902,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 Z2255 48),Z5540,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3088,(R Z6254 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R Z692 u30 30),Z4320,Z7288,(R Z692 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5005 u76 76) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5667,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),Z6656,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z6877,(R u65 Z62 65)⟩,⟨Z960,Z4617,(R Z7764 u98 98),Z960⟩,⟨Z1933,(R Z5166 u103 103),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R Z5835 u103 103),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z267,Z3816,Z7032,Z267⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4792 u86 86) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2140,(R (R Z5400 u86 86) u106 106),Z2140,Z2140⟩,⟨(R u113 Z2958 113),(R Z6090 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z483,(R Z4076 u76 76),(R Z7178 u98 98),Z483⟩,⟨(R u28 Z1406 28),(R (R Z4940 u76 76) u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2303,(R Z5566 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3138 63),Z6328,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4396 u106 106),(R Z7374 u116 116),(R u94 Z717 94)⟩,⟨Z1736,(R Z5024 u76 76),Z1736,Z1736⟩,⟨(R u49 Z2520 49),Z5716,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),(R Z6702 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z6902,(R u65 Z118 65)⟩,⟨(R u20 Z986 20),(R Z4653 u106 106),Z7807,(R u20 Z986 20)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5330 u86 86),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2782,Z5868,Z2782,Z2782⟩⟩,⟨⟨(R u15 Z309 15),Z3868,Z7062,(R u15 Z309 15)⟩,⟨Z1285,(R Z4831 u106 106),Z1285,Z1285⟩,⟨Z2156,(R Z5436 u106 106),Z2156,Z2156⟩,⟨Z3002,Z6156,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R Z4116 u76 76),Z7200,(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),(R Z4964 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2342,Z5599,Z2342,Z2342⟩,⟨Z3189,Z6444,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z749 79),Z4448,(R (R Z7450 u98 98) u116 116),(R u79 Z749 79)⟩,⟨Z1818,(R Z5044 u76 76),Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z5740,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z6730,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R Z6769 u98 98),(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4520,Z7625,(R (R Z810 u76 76) u112 112)⟩,⟨Z1853,(R Z5108 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2598 49),(R Z5773 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z194,Z3719,Z6942,Z194⟩,⟨Z1095,(R (R Z4735 u76 76) u86 86),(R Z7852 u116 116),Z1095⟩,⟨(R u40 Z2042 40),(R (R Z5365 u86 86) u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z2847 127),Z5980,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4006,(R Z7132 u98 98),(R u88 Z396 88)⟩,⟨(R u94 Z1331 94),Z4874,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2240,(R Z5513 u103 103),Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6218,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R Z7269 u116 116),(R u79 Z647 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z4988 u76 76),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u48 Z2363 48),(R Z5632 u106 106),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3224,Z6596,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z6843 u98 98),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4580,(R Z7746 u98 98),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1920 u103 103),Z5148,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2668,Z5804,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7008,(R u65 Z237 65)⟩,⟨Z1167,(R Z4760 u103 103),Z1167,Z1167⟩,⟨Z2107,(R Z5384 u86 86),Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6032,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z4046,Z7162,Z455⟩,⟨Z1393,(R Z4908 u76 76),Z1393,Z1393⟩,⟨Z2266,Z5549,Z2266,Z2266⟩,⟨Z3109,Z6272,Z3109,Z3109⟩⟩,⟨⟨(R Z696 u30 30),(R Z4340 u103 103),Z7292,(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5685 u103 103),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z6672,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R Z6882 u116 116),(R u65 Z67 65)⟩,⟨(R Z965 u84 84),(R (R Z4624 u103 103) u106 106),(R Z7768 u98 98),(R Z965 u84 84)⟩,⟨(R u40 Z1937 40),(R Z5173 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2745 113),(R Z5840 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3827,Z7037,Z275⟩,⟨Z1242,(R Z4806 u106 106),Z1242,Z1242⟩,⟨Z2144,(R Z5409 u86 86),Z2144,Z2144⟩,⟨Z2977,Z6102,Z2977,Z2977⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4086 u76 76),Z7183,(R (R Z507 u76 76) u106 106)⟩,⟨(R u28 Z1410 28),(R (R (R Z4944 u76 76) u86 86) u103 103),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2318 u47 47),(R Z5571 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3153 127),(R Z6338 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4413,(R Z7392 u116 116),(R u15 Z728 15)⟩,⟨Z1783,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2527 113),Z5723,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z6712,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z6909,(R u65 Z129 65)⟩,⟨Z1025,(R Z4662 u106 106),(R Z7815 u116 116),Z1025⟩,⟨(R Z1975 u98 98),(R Z5337 u86 86),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2793,Z5902,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z320 15),Z3877,Z7066,(R u15 Z320 15)⟩,⟨(R u28 Z1290 28),Z4848,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2204,Z5462,Z2204,Z2204⟩,⟨(R Z3012 u106 106),Z6170,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u28 Z568 28),Z4136,(R Z7224 u116 116),(R u28 Z568 28)⟩,⟨Z1493,(R Z4969 u76 76),Z1493,Z1493⟩,⟨Z2347,Z5605,Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R Z6540 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z753 79),Z4466,Z7459,(R u79 Z753 79)⟩,⟨Z1822,(R Z5049 u76 76),Z1822,Z1822⟩,⟨(R u49 Z2544 49),(R Z5754 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z6743,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z6777,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4530,(R Z7631 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5118,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2632 113),Z5786,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,Z6970,(R u1 Z206 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4742 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5371 u86 86),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2860,Z5996,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z4016,(R Z7136 u98 98),(R u1 Z414 1)⟩,⟨(R Z1338 u92 92),(R Z4881 u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2246,Z5519,Z2246,Z2246⟩,⟨Z3071,Z6226,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),(R Z4274 u86 86),(R Z7280 u116 116),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4994 u76 76) u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2367,Z5644,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z6612,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,(R Z6847 u98 98),(R u1 Z38 1)⟩,⟨Z917,(R Z4592 u103 103),(R (R Z7756 u98 98) u116 116),Z917⟩,⟨(R u40 Z1925 40),Z5156,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2712 49),Z5816,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z247,Z3774,Z7022,Z247⟩,⟨(R u88 Z1216 88),Z4766,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),(R Z5389 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6040,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,(R (R Z4060 u76 76) u86 86),Z7166,Z471⟩,⟨(R u28 Z1398 28),(R (R Z4914 u76 76) u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5556,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6284 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z706,Z4360,Z7331,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5014 u76 76) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5700,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3265 63),(R Z6680 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z6888,(R u1 Z92 1)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4637 u103 103),Z7787,(R u28 (R u20 Z972 20) 28)⟩,⟨Z1941,Z5184,Z1941,Z1941⟩,⟨Z2767,(R Z5845 u106 106),Z2767,Z2767⟩⟩,⟨⟨Z286,Z3832,Z7047,Z286⟩,⟨Z1261,Z4817,Z1261,Z1261⟩,⟨Z2148,(R Z5416 u86 86),Z2148,Z2148⟩,⟨Z2986,Z6112,Z2986,Z2986⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4094 u76 76) u106 106),Z7187,(R (R Z511 u76 76) u106 106)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z4949 u76 76) u86 86),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2328,Z5580,Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6412 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4424,Z7397,(R (R u15 Z741 15) u47 47)⟩,⟨Z1789,(R (R Z5034 u76 76) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R Z5729 u103 103),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z6716,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3668,(R Z6914 u116 116),(R u20 Z158 20)⟩,⟨Z1048,Z4676,Z7836,Z1048⟩,⟨(R u40 Z1981 40),(R Z5341 u86 86),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z2802 u86 86),(R Z5942 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R Z7079 u116 116),(R u79 Z340 79)⟩,⟨Z1297,Z4856,Z1297,Z1297⟩,⟨Z2217,Z5478,Z2217,Z2217⟩,⟨(R Z3016 u106 106),Z6182,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u28 Z581 28),Z4152,(R Z7249 u98 98),(R u28 Z581 28)⟩,⟨(R u94 Z1530 94),(R Z4973 u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u48 Z2351 48),(R Z5609 u103 103),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3209,(R (R Z6558 u98 98) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z759 15),Z4480,(R Z7483 u116 116),(R u15 Z759 15)⟩,⟨Z1826,(R Z5056 u76 76),Z1826,Z1826⟩,⟨(R u49 Z2548 49),Z5759,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z6747,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z6788,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4544,(R Z7737 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5135,Z1885,Z1885⟩,⟨(R u113 Z2636 113),(R Z5793 u103 103),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R Z6996 u98 98),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),(R Z4746 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2053 40),(R (R Z5375 u86 86) u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2873 40),Z6010,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4024 u106 106),Z7144,(R u65 Z437 65)⟩,⟨Z1381,(R Z4887 u106 106),Z1381,Z1381⟩,⟨Z2251,(R Z5534 u103 103),Z2251,Z2251⟩,⟨Z3082,Z6234,Z3082,Z3082⟩⟩,⟨⟨Z671,(R Z4292 u86 86),(R Z7284 u116 116),Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5000 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,Z5660,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z6624,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,Z6870,(R u1 Z42 1)⟩,⟨Z934,Z4604,(R (R Z7760 u98 98) u116 116),Z934⟩,⟨Z1929,Z5162,Z1929,Z1929⟩,⟨(R u113 Z2727 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z261,Z3799,(R Z7028 u116 116),Z261⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4788 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2135,(R (R Z5395 u86 86) u103 103),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6072,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,(R Z4068 u76 76),(R Z7171 u116 116),Z478⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z4920 u76 76),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2295,(R Z5560 u103 103),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6292,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4372,(R Z7360 u98 98),(R u94 Z713 94)⟩,⟨Z1730,(R Z5020 u76 76),Z1730,Z1730⟩,⟨(R u49 Z2515 49),(R Z5709 u103 103),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6688,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z6898 u116 116),(R u1 Z104 1)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4644 u103 103),(R Z7794 u116 116),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1958,Z5192,Z1958,Z1958⟩,⟨Z2774,(R Z5852 u106 106),Z2774,Z2774⟩⟩,⟨⟨(R Z297 u86 86),Z3854,Z7051,(R Z297 u86 86)⟩,⟨Z1273,Z4821,Z1273,Z1273⟩,⟨Z2152,Z5429,Z2152,Z2152⟩,⟨Z2991,Z6140,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z519 15),(R Z4104 u76 76),Z7196,(R u15 Z519 15)⟩,⟨(R Z1471 u30 30),(R Z4953 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2338,Z5589,Z2338,Z2338⟩,⟨Z3177,Z6430,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),(R Z4440 u103 103),Z7422,(R u79 Z745 79)⟩,⟨(R Z1813 u103 103),(R (R Z5039 u76 76) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2535 113),(R Z5733 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z6723,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z174,Z3691,(R Z6922 u98 98),Z174⟩,⟨(R Z1070 u86 86),Z4700,(R Z7843 u116 116),(R Z1070 u86 86)⟩,⟨(R u40 Z2033 40),(R Z5347 u86 86),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2806,Z5958,Z2806,Z2806⟩⟩,⟨⟨(R u40 Z366 40),Z3886,Z7098,(R u40 Z366 40)⟩,⟨(R u28 Z1304 28),(R Z4861 u106 106),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2224,(R Z5491 u106 106),Z2224,Z2224⟩,⟨(R u63 Z3025 63),Z6198,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4162 u106 106),(R (R Z7254 u98 98) u116 116),(R u15 Z621 15)⟩,⟨(R u94 Z1538 94),(R Z4978 u76 76),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2355,(R Z5617 u103 103),Z2355,Z2355⟩,⟨Z3215,(R Z6568 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z763 15),Z4490,(R Z7487 u116 116),(R u15 Z763 15)⟩,⟨(R u40 Z1830 40),(R (R Z5081 u86 86) u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2572 113),(R Z5763 u103 103),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z6755,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,Z6762,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),Z4514,Z7611,(R u79 Z786 79)⟩,⟨(R u40 Z1835 40),(R Z5095 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2595 49),(R Z5769 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3703,(R Z6936 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,Z4726,(R Z7849 u116 116),Z1082⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5360 u86 86),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z2834 127),Z5970,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z390,Z3996,Z7106,Z390⟩,⟨Z1322,(R Z4868 u103 103),Z1322,Z1322⟩,⟨Z2236,Z5510,Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6212,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4178,Z7261,(R u15 Z634 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z4984 u76 76) u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u48 Z2360 48),(R Z5629 u103 103),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u94 Z3221 94),Z6588,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z6817,(R u65 Z29 65)⟩,⟨(R u20 Z877 20),(R Z4564 u106 106),(R Z7743 u98 98),(R u20 Z877 20)⟩,⟨Z1906,Z5145,Z1906,Z1906⟩,⟨(R u20 Z2665 20),(R Z5799 u106 106),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7004,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z4754,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,(R Z5381 u86 86),Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u116 116),Z6022,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,Z7159,(R u65 Z449 65)⟩,⟨(R Z1389 u92 92),(R (R Z4905 u76 76) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2259 48),Z5542,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u28 Z3091 28),(R Z6256 u98 98),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z693,Z4324,Z7289,Z693⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5006 u76 76),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2398 u112 112),Z5669,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3257 127),Z6660,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z6878 u116 116),(R u65 Z63 65)⟩,⟨Z961,Z4620,(R Z7765 u98 98),Z961⟩,⟨Z1934,(R Z5167 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R Z5836 u103 103),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z269,Z3817,(R Z7034 u116 116),Z269⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4796 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2141,(R (R Z5401 u86 86) u106 106),Z2141,Z2141⟩,⟨Z2961,(R Z6092 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z484,(R Z4078 u76 76),Z7179,Z484⟩,⟨(R u28 Z1407 28),(R (R Z4941 u76 76) u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2312,(R Z5567 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6330,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,Z4400,Z7387,Z719⟩,⟨Z1737,(R Z5026 u76 76),Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R Z5717 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6704 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z6904,(R u65 Z126 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4654 u106 106),Z7811,(R u28 (R u20 Z990 20) 28)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5331 u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2787,Z5872,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z315 15),Z3873,Z7063,(R u15 Z315 15)⟩,⟨Z1286,(R Z4841 u103 103),Z1286,Z1286⟩,⟨Z2189,Z5442,Z2189,Z2189⟩,⟨Z3004,(R Z6160 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),Z7201,(R u79 Z556 79)⟩,⟨(R u94 Z1482 94),(R Z4966 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2343,(R Z5600 u103 103),Z2343,Z2343⟩,⟨Z3194,Z6446,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),Z4452,(R Z7451 u98 98),(R u79 Z750 79)⟩,⟨(R u40 Z1819 40),(R Z5045 u76 76),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2541,Z5744,Z2541,Z2541⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,Z6774,(R u1 Z15 1)⟩,⟨Z811,(R Z4522 u103 103),Z7626,Z811⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5112,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2606 49),Z5774,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3722,(R Z6943 u116 116),(R u1 Z199 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4737 u76 76),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u40 Z2043 40),(R (R Z5366 u86 86) u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z2850 127),(R Z5990 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4008,(R Z7133 u98 98),(R Z401 u104 104)⟩,⟨(R u94 Z1332 94),(R (R Z4876 u103 103) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2241,(R Z5514 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6220,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4260 u86 86),Z7270,(R u79 Z648 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z4989 u76 76),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u48 Z2364 48),(R Z5635 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3232 63),Z6600,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,(R Z6844 u98 98),(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4582,(R Z7747 u98 98),(R (R Z913 u84 84) u86 86)⟩,⟨Z1922,(R Z5149 u103 103),Z1922,Z1922⟩,⟨Z2700,Z5808,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z7012,(R u65 Z238 65)⟩,⟨Z1168,(R Z4761 u106 106),Z1168,Z1168⟩,⟨Z2108,(R Z5385 u86 86),Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z6034,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4048,Z7163,Z459⟩,⟨(R u28 Z1395 28),(R Z4909 u76 76),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2276,(R Z5551 u103 103),Z2276,Z2276⟩,⟨(R Z3118 u116 116),Z6276,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4344 u106 106),(R Z7297 u98 98),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5688 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z6674,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z6883,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4628 u103 103),Z7774,(R Z966 u84 84)⟩,⟨(R u40 Z1938 40),(R Z5175 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2750,(R Z5841 u106 106),Z2750,Z2750⟩⟩,⟨⟨Z277,Z3829,Z7038,Z277⟩,⟨Z1256,Z4814,Z1256,Z1256⟩,⟨Z2145,(R Z5410 u86 86),Z2145,Z2145⟩,⟨Z2978,Z6104,Z2978,Z2978⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4088 u76 76),Z7184,(R (R Z508 u76 76) u106 106)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R Z2319 u47 47),Z5574,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3154 127),(R Z6340 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4415,Z7394,(R u15 Z731 15)⟩,⟨Z1785,(R (R Z5030 u76 76) u103 103),Z1785,Z1785⟩,⟨(R u113 Z2528 113),Z5724,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z6713,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z6911,(R u65 Z130 65)⟩,⟨Z1027,(R Z4664 u106 106),Z7817,Z1027⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5338 u86 86),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2796,(R Z5914 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z7067,(R u79 Z328 79)⟩,⟨(R u28 Z1291 28),Z4849,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2210 u47 47),Z5464,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3013,Z6172,Z3013,Z3013⟩⟩,⟨⟨(R u28 Z577 28),Z4140,Z7225,(R u28 Z577 28)⟩,⟨Z1499,(R Z4970 u76 76),Z1499,Z1499⟩,⟨Z2348,Z5606,Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z6548 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R Z7476 u116 116),(R u79 Z754 79)⟩,⟨(R u40 Z1823 40),(R Z5050 u76 76),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2545 49),Z5755,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,Z6744,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z6778,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4532,Z7632,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5124,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z5787,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3735,(R Z6992 u98 98),(R u1 Z207 1)⟩,⟨Z1129,(R (R Z4743 u76 76) u103 103),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5372 u86 86),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u40 Z2862 40),Z5998,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4018 u103 103),Z7139,(R u1 Z415 1)⟩,⟨Z1341,(R Z4882 u103 103),Z1341,Z1341⟩,⟨(R u48 Z2247 48),Z5530,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3073,Z6228,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),(R Z4276 u86 86),Z7281,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4995 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2368,Z5650,Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z6616,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3539,Z6851,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),(R Z4593 u106 106),(R Z7757 u98 98),(R u20 Z922 20)⟩,⟨(R u40 Z1926 40),(R Z5157 u103 103),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2713 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z250,Z3793,(R Z7024 u116 116),Z250⟩,⟨(R u88 Z1217 88),Z4767,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),(R (R (R Z5390 u86 86) u103 103) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6044,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,(R Z4062 u76 76),(R Z7167 u116 116),Z472⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z4916 u76 76),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5557,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6286,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u94 Z707 94),Z4362,(R Z7356 u98 98),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5015 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),Z5705,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6682,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R Z6891 u98 98),(R u1 Z100 1)⟩,⟨(R u20 Z973 20),(R Z4638 u103 103),(R Z7788 u116 116),(R u20 Z973 20)⟩,⟨Z1942,Z5186,Z1942,Z1942⟩,⟨Z2768,(R Z5846 u106 106),Z2768,Z2768⟩⟩,⟨⟨Z288,Z3842,Z7048,Z288⟩,⟨Z1262,(R Z4818 u103 103),Z1262,Z1262⟩,⟨Z2149,(R Z5417 u86 86),Z2149,Z2149⟩,⟨Z2987,Z6120,Z2987,Z2987⟩⟩,⟨⟨Z512,(R (R Z4096 u76 76) u106 106),Z7189,Z512⟩,⟨Z1447,(R (R Z4950 u76 76) u86 86),Z1447,Z1447⟩,⟨Z2329,Z5584,Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6416,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4426,(R Z7413 u98 98),(R u79 Z742 79)⟩,⟨Z1799,(R (R Z5035 u76 76) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2532 113),(R Z5730 u103 103),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z6718,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3670,Z6915,(R u20 Z160 20)⟩,⟨Z1063,Z4684,(R Z7837 u116 116),Z1063⟩,⟨(R u40 Z1983 40),(R Z5343 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2803 u86 86),Z5950,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7080,(R u79 Z343 79)⟩,⟨Z1298,Z4857,Z1298,Z1298⟩,⟨Z2218,Z5480,Z2218,Z2218⟩,⟨(R Z3017 u106 106),Z6184,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u28 Z585 28),Z4156,(R Z7251 u98 98),(R u28 Z585 28)⟩,⟨(R u94 Z1532 94),(R Z4974 u76 76),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u48 Z2352 48),Z5614,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u94 Z3210 94),(R (R Z6560 u98 98) u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4482 u103 103),Z7484,(R u15 Z760 15)⟩,⟨Z1827,(R Z5074 u86 86),Z1827,Z1827⟩,⟨(R u49 Z2549 49),Z5760,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,Z6748,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z6790 u116 116),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4548,(R (R Z7738 u98 98) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,Z5136,Z1886,Z1886⟩,⟨(R Z2645 u116 116),(R Z5794 u103 103),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z218,Z3758,(R Z6997 u98 98),Z218⟩,⟨(R Z1153 u24 24),(R Z4748 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R Z5376 u86 86),Z2083,Z2083⟩,⟨(R u40 Z2876 40),Z6012,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4028,Z7146,(R u65 Z440 65)⟩,⟨Z1382,(R Z4888 u106 106),Z1382,Z1382⟩,⟨Z2252,(R Z5535 u106 106),Z2252,Z2252⟩,⟨Z3085,Z6236,Z3085,Z3085⟩⟩,⟨⟨Z676,(R Z4306 u86 86),Z7285,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5002 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2394,Z5661,Z2394,Z2394⟩,⟨(R u127 Z3253 127),Z6625,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,Z6873,(R u1 Z43 1)⟩,⟨Z936,Z4610,(R Z7761 u98 98),Z936⟩,⟨Z1930,Z5163,Z1930,Z1930⟩,⟨(R u113 Z2731 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z262,Z3810,Z7029,Z262⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4789 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2137,(R (R Z5396 u86 86) u103 103),Z2137,Z2137⟩,⟨(R u113 Z2953 113),Z6080,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,(R Z4070 u76 76),Z7172,Z480⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R Z4937 u76 76) u86 86),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2300,(R Z5561 u103 103),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6312 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4388,(R Z7361 u98 98),(R u94 Z714 94)⟩,⟨Z1733,(R (R Z5021 u76 76) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2516 49),(R Z5710 u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6692 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z6899,(R u65 Z115 65)⟩,⟨(R u20 Z980 20),(R Z4646 u103 103),(R Z7795 u116 116),(R u20 Z980 20)⟩,⟨Z1959,(R (R Z5320 u86 86) u106 106),Z1959,Z1959⟩,⟨Z2776,Z5860,Z2776,Z2776⟩⟩,⟨⟨(R Z298 u86 86),Z3860,Z7052,(R Z298 u86 86)⟩,⟨Z1274,Z4823,Z1274,Z1274⟩,⟨Z2153,Z5431,Z2153,Z2153⟩,⟨Z2992,Z6148,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),(R Z4110 u76 76),Z7197,(R u15 Z525 15)⟩,⟨(R u94 Z1478 94),(R Z4954 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2339,(R Z5591 u106 106),Z2339,Z2339⟩,⟨Z3182,Z6432,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z746 79),(R Z4442 u106 106),(R Z7444 u98 98),(R u79 Z746 79)⟩,⟨(R Z1814 u103 103),(R (R Z5040 u76 76) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2536 113),(R Z5735 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z6726,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,Z3694,Z6923,Z180⟩,⟨(R Z1071 u86 86),Z4704,Z7845,(R Z1071 u86 86)⟩,⟨(R u40 Z2034 40),(R Z5349 u86 86),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z2814 63),Z5960,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u40 Z368 40),(R Z3943 u103 103),Z7101,(R u40 Z368 40)⟩,⟨Z1308,Z4863,Z1308,Z1308⟩,⟨Z2225,(R Z5492 u106 106),Z2225,Z2225⟩,⟨(R u63 Z3037 63),Z6200,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4164 u106 106),(R Z7255 u98 98),(R u15 Z622 15)⟩,⟨(R u94 Z1539 94),(R Z4980 u76 76),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2356,Z5622,Z2356,Z2356⟩,⟨(R u94 Z3216 94),Z6572,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z764 15),Z4496,Z7488,(R u15 Z764 15)⟩,⟨(R u40 Z1831 40),(R Z5083 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2574 113),(R Z5765 u103 103),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3432,Z6756,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33726 ok33726)
