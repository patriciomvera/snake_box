import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 8560199052099731406856) (lf 57349)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 828755797172748330) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 900815587818078254) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 12818939996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004101) (lf 3293533) (lf 945857086213472312) (lf 13490004101)) (node (lf 102816619602099) (lf 1116971880478670864) (lf 7453367414664683094076) (lf 102816619602099)) (node (lf 13893181585) (lf 8855364995867386429492) (lf 13893181585) (lf 13893181585)) (node (lf 16712114419) (lf 127550328922148) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 1044932977064558612) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9150404801462079504412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1080976068271767616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1098981670956818492) (lf 16846119099) (lf 16846119099))) (node (node (lf 103364630364300) (lf 1116999922052169780) (lf 1098979471933243428) (lf 103364630364300)) (node (lf 138551150198964) (lf 1080962874132037676) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852630117) (lf 8265123242996786741326) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 74769206771720) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3506497) (lf 9395994644) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 810727101253910544) (lf 1044928579286925354) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 7600977388355065577518) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 105014769303572) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3211625) (lf 1044942875085570116) (lf 11476885643)) (node (lf 33538661834773) (lf 8043708236831480463376) (lf 8560181070686570725444) (lf 33538661834773)) (node (lf 1080977173958426768) (lf 9298239976024551850036) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7986896951) (lf 909818390569893926) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182836931262867980292) (lf 837759151358033948) (lf 103361341259796) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 1134992876326354972) (lf 16711622837) (lf 16711622837)) (node (lf 68725718491165) (lf 1135039055815114816) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468946164) (lf 1004413780866187334) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1826977) (lf 1080966176089964602) (lf 108858899480612) (lf 1826977)) (node (lf 11806492703664705568800) (lf 109955995140140) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 891787497707962376) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3195211) (lf 134149814779940) (lf 1105927)) (node (lf 1351139264859291684) (lf 7895990169053459496976) (lf 8560199075189475590194) (lf 1351139264859291684)) (node (lf 1679437) (lf 837768491032854580) (lf 1679437) (lf 1679437)) (node (lf 1657395039200706664) (lf 122609103093780) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973579) (lf 3424627) (lf 93461307228180) (lf 1140973579)) (node (lf 93091568025198314593337364) (lf 837755296490553372) (lf 1044950569519480914) (lf 93091568025198314593337364)) (node (lf 8929206034056095482002) (lf 8265123229802647207990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 828755796300333098) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10738647176) (lf 112161125400620) (lf 134148203970580) (lf 10738647176)) (node (lf 138001260109979) (lf 8265069172313467502620) (lf 138001260109979) (lf 138001260109979)) (node (lf 8657838173) (lf 8265105225299742343240) (lf 8657838173) (lf 8657838173)) (node (lf 2105583) (lf 111063493083210) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 981894675969933347) (lf 6936741474914936373286) (lf 10805813393)) (node (lf 15369576645) (lf 927853678659469356) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757368004680) (lf 891787499385962504) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 765686710691774472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 882798994848776234) (lf 13355901063)) (node (lf 1433745) (lf 9297969740255699828752) (lf 7748515317645549535288) (lf 1433745)) (node (lf 43435743043599) (lf 7600959377255090946100) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 122606686879780) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784712) (lf 3473789) (lf 909818389160312852) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 6715425576528734748700) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 8265060181606887161914) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 1044957721042681906) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 927837191689322542) (lf 1044928579017981988) (lf 12550627467)) (node (lf 68723570860061) (lf 819750793317302316) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 8265069198701746569292) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 1099005860212703327) (lf 8658067553) (lf 8658067553))) (node (node (lf 10773348927599370608674) (lf 1135019267223158860) (lf 9002857875967457067046) (lf 10773348927599370608674)) (node (lf 127008023109831) (lf 1135026961187029036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 14966423572) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 828737105475076104) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548869) (lf 3326265) (lf 9003056017858387312648) (lf 548869)) (node (lf 12416508041) (lf 6420169578360718196752) (lf 7453331375972059414570) (lf 12416508041)) (node (lf 15638012103) (lf 981880382318706734) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 127552744915039) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1646729) (lf 3440993) (lf 1098979473544347704) (lf 1646729)) (node (lf 102816619585683) (lf 7896107262643771342864) (lf 891816086486958140) (lf 102816619585683)) (node (lf 15101173961) (lf 8265105214304626065460) (lf 15101173961) (lf 15101173961)) (node (lf 16980582645) (lf 134153237332004) (lf 16980582645) (lf 16980582645))) (node (node (lf 82814444134824463330082835) (lf 900809545336029200) (lf 882806686598234132) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 7527109337371195686940) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126021967331868826) (lf 1117005965339246656) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 909834883244310596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 100066497396790) (lf 945859281344233508) (lf 270351)) (node (lf 138551150149788) (lf 900819985864507436) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852564517) (lf 9150566962934502342742) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 846751500763037704) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 91268860657700) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 900799095143497744) (lf 828760195219259442) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 8265069182209072152622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 101159298072596) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 3342697) (lf 108861047275590) (lf 112709673787531)) (node (lf 64324987412501) (lf 8043744265628499492880) (lf 107759388033092) (lf 64324987412501)) (node (lf 1728595) (lf 918834384642506806) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 122606687322150) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 107758314094612) (lf 5838921751)) (node (lf 67623924949035) (lf 8043681221830785957916) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492372788972978204) (lf 8043699260418551283784) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105000128700) (lf 108858027245638) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1826971) (lf 112161125400640) (lf 1044946171204288548) (lf 1826971)) (node (lf 680003) (lf 119852807749676) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 76974941528072) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 1098953083654012936) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 846767998806491174) (lf 4764803079)) (node (lf 25841409253391) (lf 9297942718657935556624) (lf 1098976173398655026) (lf 25841409253391)) (node (lf 59929625468997) (lf 9150422829054728552500) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 12818546708) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 3309941) (lf 107756703219732) (lf 3154239499)) (node (lf 134702859460787) (lf 927827290380140572) (lf 134702859460787) (lf 134702859460787)) (node (lf 1999058) (lf 900822184887844922) (lf 1999058) (lf 1999058)) (node (lf 8658034745) (lf 105014769713194) (lf 8658034745) (lf 8658034745))) (node (node (lf 12349341832) (lf 123156241842220) (lf 765703198936973348) (lf 12349341832)) (node (lf 9224227824150619963546) (lf 9150548916650155622428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 8265123239698251857992) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 1044950569250971730) (lf 2056431) (lf 2056431))) (node (node (lf 15100813457) (lf 1008916274136809539) (lf 7231925408891845099558) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 1117004865827602476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 945860934235734024) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 7305712368694143107080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133315338245) (lf 3178841) (lf 93467884486698) (lf 40133315338245)) (node (lf 16107552912) (lf 9150404794865009737744) (lf 8560181064089500958776) (lf 16107552912)) (node (lf 13893198023) (lf 8855337974269622157364) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 105015977410596) (lf 16577880243) (lf 16577880243))) (node (node (lf 149535729000456) (lf 3383707) (lf 91266713174036) (lf 149535729000456)) (node (lf 93696104730989123407757334) (lf 7527082315773431414812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272585) (lf 918844280247222336) (lf 6510272585) (lf 6510272585)) (node (lf 8389615675) (lf 882810542673657912) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 1008901984982138926) (lf 891810587452260388) (lf 51129237069845)) (node (lf 35738221912093) (lf 927837185984806956) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 9150548943038434689100) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 76974941044744) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368103) (lf 1135020366734786638) (lf 8560199068592405823526) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1117024657037197356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 93467884380202) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 7453331357280361742344) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 93467883946004) (lf 286739)) (node (lf 1908873) (lf 7526974222785304559632) (lf 9002857878166480322602) (lf 1908873)) (node (lf 13490495625) (lf 7527172397661583638574) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630434348) (lf 134153237528692) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5033385995) (lf 3539297) (lf 945859285236727868) (lf 5033385995)) (node (lf 8929061900174174208146) (lf 9150485859658302554128) (lf 909830486070214716) (lf 8929061900174174208146)) (node (lf 15101173905) (lf 8265123228703135580212) (lf 15101173905) (lf 15101173905)) (node (lf 16980549861) (lf 801731997365321766) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 981874338628845584) (lf 1044936275599491092) (lf 14161240211)) (node (lf 1405189058732695604) (lf 900805692213428252) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 68725987057755) (lf 1117010363385823296) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 1044942872669577284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 1116992774085738550) (lf 1098981670956531748) (lf 188431)) (node (lf 516143) (lf 1116992771199516716) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 8855446081551400173658) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 1044909887320129544) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 103363488743460) (lf 4630585349)) (node (lf 1053937981793255562) (lf 981863889644126224) (lf 846774593728774194) (lf 1053937981793255562)) (node (lf 120410282221707) (lf 9150593962542034059310) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 122608163454996) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093893) (lf 3342701) (lf 1044950571666964562) (lf 112710479093893)) (node (lf 31339638464533) (lf 9150566924451595370512) (lf 1044943972181180486) (lf 31339638464533)) (node (lf 12470404365078690807826) (lf 8043681236124437119030) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 105014501408806) (lf 16577781975) (lf 16577781975))) (node (node (lf 1761431) (lf 1134996726765027356) (lf 1044943972181000212) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 9298059818845317169180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 9298077857433082495048) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 108864469827654) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 119857706909760) (lf 127550328897572) (lf 8191210140627507527822)) (node (lf 1728707) (lf 138546787123244) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 74773166325768) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 747672312182259720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 945847190608822310) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 7379508356586416799760) (lf 7231970454783723536440) (lf 11142328850567594819598)) (node (lf 1495254456089550916) (lf 927840484519837748) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 7852679219) (lf 127550328922132) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3424633) (lf 127550328438804) (lf 11745239183)) (node (lf 134152768102578) (lf 1080949679992438812) (lf 134152768102578) (lf 134152768102578)) (node (lf 5839151175) (lf 1008908577555349562) (lf 5839151175) (lf 5839151175)) (node (lf 136905775554745) (lf 860288695843356722) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 136352529055788) (lf 91265639432228) (lf 3959644179)) (node (lf 35738222026797) (lf 9298140883638609985564) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 8855446071655795523656) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 127556167467100) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 1117002666804314179) (lf 9002812839971183280166) (lf 352291)) (node (lf 98531217821735768226848834) (lf 1135020364117164076) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 1044909887320743944) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 9002812823478508863496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989884648439812) (lf 3342681) (lf 97865930866738) (lf 1188989884648439812)) (node (lf 63225610018867) (lf 8264979093723850162192) (lf 909828287046959160) (lf 63225610018867)) (node (lf 13893165199) (lf 8043699249423435006004) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 108858027065380) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 3506559) (lf 882798990016725012) (lf 9731940489)) (node (lf 135802102669463) (lf 8264952078723155656732) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956272712) (lf 1008916274136809536) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16980599027) (lf 105015709368376) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164982626875818004) (lf 837768497676632116) (lf 97863783039012) (lf 10478164982626875818004)) (node (lf 68723570810925) (lf 819754091852234796) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990851) (lf 9298140910026889052236) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 846753704886894600) (lf 17249050873) (lf 17249050873))) (node (node (lf 10847144907794593103878) (lf 1080981569252753494) (lf 6936777505910978658346) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 810743594733699118) (lf 4899528773) (lf 4899528773)) (node (lf 15772246187) (lf 107761535541316) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 846751503984590856) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 107761535320084) (lf 1204357)) (node (lf 32438747504683) (lf 8264843985735028801552) (lf 8560181056392919564330) (lf 32438747504683)) (node (lf 1663051) (lf 8265042160611307880494) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 14965571604) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 3260771) (lf 1098981672567603260) (lf 11476770955)) (node (lf 31339638579237) (lf 8043699229632225706000) (lf 103361341521980) (lf 31339638579237)) (node (lf 16174882961) (lf 8855446060660679245876) (lf 16174882961) (lf 16174882961)) (node (lf 2023543) (lf 1004406082137194534) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 1134996725959720976) (lf 891816085010481172) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 981870486714056732) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 1080987063388209216) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 1098986074036666436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 927843788759089210) (lf 1044942872669356068) (lf 1319067)) (node (lf 11806208975238779568160) (lf 1008908577555300396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 9298276025712291807322) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 801715503818375176) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 115458116829220) (lf 9463472261)) (node (lf 59926403964965) (lf 1134986279256424464) (lf 882803390747803698) (lf 59926403964965)) (node (lf 8043708269824413548682) (lf 7600878312461798129716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 70926084186217) (lf 108864469516308) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918820095555379338) (lf 3457393) (lf 127552744947816) (lf 918820095555379338)) (node (lf 64325524299813) (lf 9298275985030361579536) (lf 111057922916426) (lf 64325524299813)) (node (lf 16309215443) (lf 9298059833138968330294) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 1099000915765919782) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 102265520603180) (lf 111057922768916) (lf 14429642887)) (node (lf 103916399583387) (lf 8265060165114212745244) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 8855365006862502707272) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 1099000917913403462) (lf 909407) (lf 909407))) (node (node (lf 4362346513) (lf 138549404860480) (lf 1099005860212703268) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 1008916274136809516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 828737104602660872) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 7231889363602151653384) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 1098969577939697702) (lf 13355786375)) (node (lf 16040452263) (lf 8043591143241168617488) (lf 846777892263657528) (lf 16040452263)) (node (lf 13758931085) (lf 1080962874132135988) (lf 13758931085) (lf 13758931085)) (node (lf 8255332403) (lf 14966161428) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 3219847) (lf 801731996492808212) (lf 13892706439)) (node (lf 31339772796967) (lf 7379481341585722294300) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 8265042167208377647162) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 891817741525762098) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550643867) (lf 837765199141748782) (lf 828755793682972708) (lf 12550643867)) (node (lf 33539064504349) (lf 9150666010240467468316) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 9298239987019668127816) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 127556167499880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1466531) (lf 981896879892283468) (lf 7305757421183091310630) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 1135024762163740716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081641) (lf 1098983321566609416) (lf 16712081641) (lf 16712081641)) (node (lf 3195179) (lf 7453313342881852227592) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13490004103) (lf 3539291) (lf 846777894411141176) (lf 13490004103)) (node (lf 63225878437907) (lf 963849490866372624) (lf 1098979471933538360) (lf 63225878437907)) (node (lf 16174932173) (lf 9298077846437966217268) (lf 16174932173) (lf 16174932173)) (node (lf 13724918087124272316468) (lf 115461539381284) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715081) (lf 10939293740) (lf 1098971775351734292) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 819740898383806492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 927853678659469376) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 882808887433527356) (lf 16846315739) (lf 16846315739))) (node (node (lf 846764701413228684) (lf 1080962877555081268) (lf 909828284765110308) (lf 846764701413228684)) (node (lf 139100906021045) (lf 918833285130780716) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315726437) (lf 9150666036628746534988) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 76974941503496) (lf 17249018081) (lf 17249018081))) (node (node (lf 15503581351) (lf 1117012565295038554) (lf 6936804527508742930474) (lf 15503581351)) (node (lf 4899528713) (lf 9150395804158429397038) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478797) (lf 111063493345354) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408183) (lf 882780301003620360) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 945830695786921992) (lf 90117)) (node (lf 1515687) (lf 1135039058432458864) (lf 9002839863767970807850) (lf 1515687)) (node (lf 7047028745) (lf 918829986595995694) (lf 7047028745) (lf 7047028745)) (node (lf 62129722466349) (lf 9396019292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187977) (lf 3318163) (lf 101164465750072) (lf 1187977)) (node (lf 100617462112403) (lf 1134986279256588304) (lf 882808887232200764) (lf 100617462112403)) (node (lf 16175079631) (lf 9150512901047276126260) (lf 16175079631) (lf 16175079631)) (node (lf 16980549875) (lf 127558314950692) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 97863783038996) (lf 5570207763)) (node (lf 1515577) (lf 9297978754052024352796) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 1117004865827602496) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 891820491177246788) (lf 2072701) (lf 2072701))) (node (node (lf 103364831715468) (lf 1135006070465789987) (lf 882808885621522468) (lf 103364831715468)) (node (lf 1135011022429913244) (lf 1116991671687872556) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693637) (lf 9150593980134220103758) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 747672307484491784) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3522881) (lf 127552744914964) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 819734300642869264) (lf 6936804531906789441586) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 8265060175009817395246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 122606955347988) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3228009) (lf 107761535647812) (lf 13624500363)) (node (lf 64325524299827) (lf 8265069165716397735952) (lf 891820485607211076) (lf 64325524299827)) (node (lf 1080987069697327248) (lf 9298276004821570879540) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7986667575) (lf 1004413778718703654) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243022086335799300) (lf 89620667170844) (lf 1098981670956531732) (lf 1243022086335799300)) (node (lf 2039993) (lf 7527172387765978988572) (lf 2039993) (lf 2039993)) (node (lf 12839492374438441861196) (lf 1135043453861691456) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609606975676) (lf 945864786217418822) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269911) (lf 1116994973108994106) (lf 1098987168514752548) (lf 1269911)) (node (lf 565315) (lf 112155286831148) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 14965792788) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 74772964999176) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 765703205513674790) (lf 1006706695)) (node (lf 1351139265865949226) (lf 8043564121643404345360) (lf 9002920932959310135346) (lf 1351139265865949226)) (node (lf 51132458688581) (lf 7379535397975390371892) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 115461539381268) (lf 1974511) (lf 1974511))) (node (node (lf 1140973575) (lf 3178869) (lf 97859890610196) (lf 1140973575)) (node (lf 93091568025198314593222676) (lf 85766202294300) (lf 127550597431388) (lf 93091568025198314593222676)) (node (lf 16443400389) (lf 9150593966940080570422) (lf 16443400389) (lf 16443400389)) (node (lf 8121131065) (lf 882810541734133802) (lf 8121131065) (lf 8121131065))) (node (node (lf 12349341846) (lf 113260637044780) (lf 127550597431316) (lf 12349341846)) (node (lf 7010609527555859234970) (lf 8043744272225569259548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321697) (lf 8855401035659521736776) (lf 6510321697) (lf 6510321697)) (node (lf 2105567) (lf 111057922941002) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 981894675969933379) (lf 7305676356389798494246) (lf 15100813469)) (node (lf 13490495621) (lf 981896874993221676) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044872) (lf 1004411577682149384) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178789) (lf 6789203534629336137736) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 891806194103533610) (lf 13356032135)) (node (lf 1974447) (lf 819734301314039824) (lf 882806688208945208) (lf 1974447)) (node (lf 12322848423038629232654) (lf 7896107282434980642868) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 105014769303588) (lf 16443662547) (lf 16443662547))) (node (node (lf 149534722342920) (lf 3506557) (lf 945847186716147732) (lf 149534722342920)) (node (lf 65424633159703) (lf 6862999529118679597084) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 9298077849736501100602) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 105015306715186) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111115) (lf 963865988708352046) (lf 1098971775351734308) (lf 14698111115)) (node (lf 35738221977645) (lf 95661806960684) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 8043744298613848326220) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1099005867393450088) (lf 8658067521) (lf 8658067521))) (node (node (lf 10773348923200854310916) (lf 981897979403911246) (lf 882796793678037030) (lf 10773348923200854310916)) (node (lf 118211393151111) (lf 1080987063388209196) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 12818939940) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 9002839845076273135624) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 1098953083654602760) (lf 90119)) (node (lf 15637733513) (lf 6641530507245635469328) (lf 846770194608521258) (lf 15637733513)) (node (lf 13490512009) (lf 1008901980485582894) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630988) (lf 127558315245672) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1138699) (lf 3473761) (lf 882808890453426236) (lf 1138699)) (node (lf 6863008549520194945170) (lf 8043681215233716191248) (lf 8560181066288524214332) (lf 6863008549520194945170)) (node (lf 16174915785) (lf 8855401024664405458996) (lf 16174915785) (lf 16174915785)) (node (lf 139104933028021) (lf 134148203995172) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 918823943845543952) (lf 891813885987192852) (lf 12013723795)) (node (lf 66524816023605) (lf 8264979100320919928860) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126021967331803290) (lf 1135020364117164096) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366077) (lf 945863686705791044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 918834390481076278) (lf 103360267517988) (lf 778273)) (node (lf 532543) (lf 918834384642424876) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 8855446079352376918102) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 882780298318872584) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3227973) (lf 93467883946020) (lf 1089541)) (node (lf 129205167022219) (lf 918813493921415184) (lf 9002839868166017318962) (lf 129205167022219)) (node (lf 120410416455883) (lf 9150512897748741242926) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 105015708942356) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093899) (lf 3195245) (lf 111060070400074) (lf 112710479093899)) (node (lf 33538930286629) (lf 8265105194513416765456) (lf 1044942872938086468) (lf 33538930286629)) (node (lf 63228026216531) (lf 1008906378532094006) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 1044940128051331110) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237139) (lf 1008895937198424092) (lf 1044942872669356052) (lf 1237139)) (node (lf 94902964506261946789871642) (lf 8265042150715703230492) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441746460) (lf 8265060189303468556360) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 140754468896956) (lf 1044943978019749958) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1237135) (lf 112163272884288) (lf 111057922768932) (lf 1237135)) (node (lf 1614019) (lf 123151745286188) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 74773166194696) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 882796795825520678) (lf 2617368583)) (node (lf 61026049810471) (lf 6715425569931664982032) (lf 1044932977333436466) (lf 61026049810471)) (node (lf 1495245658989871172) (lf 9297996781644673400884) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 7986913395) (lf 6376095764) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239495) (lf 3342709) (lf 108856349065236) (lf 3154239495)) (node (lf 134702859493557) (lf 963856087935975452) (lf 134702859493557) (lf 134702859493557)) (node (lf 16376283332) (lf 918836583665762362) (lf 16376283332) (lf 16376283332)) (node (lf 8121032761) (lf 1044940128319766570) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 123158389325868) (lf 801731996492808228) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8265123215508996046876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 8855419050058031251528) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 1044957723190165586) (lf 2056415) (lf 2056415))) (node (node (lf 1335331) (lf 1080973872671359048) (lf 801731999311478822) (lf 1335331)) (node (lf 1630279) (lf 1135019264605519916) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 945830694914506760) (lf 16712016103) (lf 16712016103)) (node (lf 3309861) (lf 7453286321284087955464) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188959098322862084) (lf 3211609) (lf 1098971776962953258) (lf 1188959098322862084)) (node (lf 1466419) (lf 837748699823554576) (lf 891813888537444408) (lf 1466419)) (node (lf 16040714443) (lf 9150485879449511854132) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 107764957872164) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 3408255) (lf 1098969576328445972) (lf 9731956877)) (node (lf 101717107957927) (lf 7600869292068403839004) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967255) (lf 927851479636181056) (lf 8120967255) (lf 8120967255)) (node (lf 8255332411) (lf 882806688410271800) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129505521685) (lf 1080959579020197934) (lf 909824986230177828) (lf 51129505521685)) (node (lf 68723839311917) (lf 1008901980485435436) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 9298122895628379537484) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 765688911594078216) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239724199943) (lf 981902377450422358) (lf 9003056034351061729318) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 1135039055815114796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 105015306977330) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 7748479262460251439112) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 97865930522644) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 7600761199080276983824) (lf 7305793452179133595690) (lf 15637880969)) (node (lf 128106595131529) (lf 7600959373956556062766) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824868412175078228012) (lf 134149814779999) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5033517067) (lf 3162467) (lf 103363489005628) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 9298059812248247402512) (lf 945859282015502396) (lf 8929061901273685835922)) (node (lf 16174915729) (lf 8855419039062914973748) (lf 16174915729) (lf 16174915729)) (node (lf 16980549813) (lf 860285396503117862) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 101162317971476) (lf 14161436819)) (node (lf 12416639157) (lf 918820090991345692) (lf 12416639157) (lf 12416639157)) (node (lf 53332555816989) (lf 1008926169741606976) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 1044957722250641476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 1135007172595253302) (lf 891820483057057828) (lf 778263)) (node (lf 1564859) (lf 102258876825644) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 9150593986731289870426) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211529) (lf 74774038609928) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 107761535320100) (lf 2483200005)) (node (lf 1053944578863022218) (lf 1008885487811002384) (lf 9002857882564526833714) (lf 1053944578863022218)) (node (lf 129207314800843) (lf 9298167915131978907694) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 107764957872148) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3285391) (lf 1098993767195508818) (lf 702640716170477700)) (node (lf 64325255864357) (lf 9298140877041540218896) (lf 1044943972449714246) (lf 64325255864357)) (node (lf 12470512451469747699730) (lf 8265042165009354391606) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 91266713640998) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 95668450738220) (lf 1098987168514752532) (lf 12282159251)) (node (lf 103916399648939) (lf 7600977378459460927516) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 7896134315027861192776) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 108858899685446) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 123156241842240) (lf 7248511012) (lf 2214830097)) (node (lf 1613893) (lf 918844280247222316) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1004393985495842824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 9002758780282980319240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 91268861100070) (lf 9597689991)) (node (lf 11745452199) (lf 7527082309176361648144) (lf 7453331383668640809016) (lf 11745452199)) (node (lf 13758980293) (lf 963869282075672628) (lf 13758980293) (lf 13758980293)) (node (lf 7986896979) (lf 127558314950676) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 3449251) (lf 7248052244) (lf 11745222795)) (node (lf 134153036538034) (lf 1116978477548273692) (lf 134153036538034) (lf 134153036538034)) (node (lf 7986667591) (lf 1116994970222854202) (lf 7986667591) (lf 7986667591)) (node (lf 141303956283625) (lf 860290894866645042) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 138549404860460) (lf 1044926379994693668) (lf 6107389979)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 9150593976835685220424) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 127550328922204) (lf 2023615) (lf 2023615))) (node (node (lf 417827) (lf 1135017065582231587) (lf 6936804525309719674918) (lf 417827)) (node (lf 98530627489893313900199942) (lf 1008923970718318636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 1044957718224109576) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 6936804508817045258248) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885118226438) (lf 3359067) (lf 1044932979480920114) (lf 1188989885118226438)) (node (lf 63225878454323) (lf 900799095143661584) (lf 9002920936257845018680) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 8265060178308352278580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 122608834625572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 3539327) (lf 93464662720532) (lf 9731940489)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 189122443133000) (lf 1080973869248479296) (lf 189122443133000) (lf 189122443133000)) (node (lf 16980599019) (lf 1098983324787834936) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020239958042) (lf 98966985769012) (lf 1098976173398310948) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 837768490630152236) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 8855446073854818779212) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 882782501905924104) (lf 17249050865) (lf 17249050865))) (node (node (lf 10847144912192639614982) (lf 1117010366271782998) (lf 7231925411090868355114) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498567338) (lf 108864470089798) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375413) (lf 9002857859474782650376) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 108861046964244) (lf 1335429)) (node (lf 25841543503883) (lf 9150287701274697891856) (lf 891806191956049962) (lf 25841543503883)) (node (lf 50033081294923) (lf 8855337970971087274030) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 105014500835348) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 3309923) (lf 891820487754694724) (lf 13624254603)) (node (lf 31339638579221) (lf 8265060158517142978576) (lf 1044938474891575356) (lf 31339638579221)) (node (lf 16175079569) (lf 9150593965840568942644) (lf 16175079569) (lf 16175079569)) (node (lf 8121147507) (lf 882796792805621798) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891726479364) (lf 89620667007004) (lf 909830483788398612) (lf 1243008891726479364)) (node (lf 16711622839) (lf 1008892084880932892) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057741) (lf 1117015860944044096) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792886373586534460) (lf 1098986069003329604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 963872585778118714) (lf 107759387836452) (lf 1319063)) (node (lf 11806492703664705601592) (lf 1080966172666970156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 9150666047623862812768) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 828737101985251336) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 9395994660) (lf 13221568645)) (node (lf 59927477723179) (lf 783705504295010320) (lf 9002893911361545863218) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 8264961099116549947444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662171752) (lf 108858027065364) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918820095354028164) (lf 3482023) (lf 1099005861823414376) (lf 918820095354028164)) (node (lf 64325524299797) (lf 783712100156801052) (lf 1044946171472969802) (lf 64325524299797)) (node (lf 14430134419) (lf 8265060179407863906358) (lf 14430134419) (lf 14430134419)) (node (lf 8121147497) (lf 860285396771553322) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429905047) (lf 10939269164) (lf 1098989367538040852) (lf 14429905047)) (node (lf 138001394393259) (lf 8855355975473992138780) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 9150512912042392404040) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 1044946177043005514) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830161) (lf 918844286085726280) (lf 134148204101668) (lf 6509830161)) (node (lf 11953940559313576148996) (lf 1080973869248479276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 882810539452432392) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 7305676339897124077576) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 801734201555959850) (lf 11208351879)) (node (lf 16040452239) (lf 8264952072126085890064) (lf 9002857885863061717048) (lf 16040452239)) (node (lf 112713499443340) (lf 1116991671687970868) (lf 112713499443340) (lf 112713499443340)) (node (lf 7718199347) (lf 134153237331988) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 3375485) (lf 828753594659684372) (lf 13892968591)) (node (lf 31339772796951) (lf 7527055294175667142684) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 8855337977568157040698) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 1004411580500721714) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 95668450885678) (lf 846770192460890148) (lf 14698127515)) (node (lf 68723570860085) (lf 9298239962830412316700) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 9298276015816687157320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 127550597431391) (lf 2105473) (lf 2105473))) (node (node (lf 29140078338053) (lf 1008918477656555596) (lf 846767995585265702) (lf 29140078338053)) (node (lf 118211393167559) (lf 1008926169741606956) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145161) (lf 1098953083654496264) (lf 16175145161) (lf 16175145161)) (node (lf 3326251) (lf 7748461248061741924360) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490004103) (lf 3178845) (lf 882806691430170680) (lf 13490004103)) (node (lf 92484965266054652776169490) (lf 981863889644290064) (lf 1044936275868319800) (lf 92484965266054652776169490)) (node (lf 13893214353) (lf 7896134304032744914996) (lf 13893214353) (lf 13893214353)) (node (lf 13724936101522781798452) (lf 12818546724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187977) (lf 734172510832263184) (lf 828760191729549332) (lf 1187977)) (node (lf 9076653869361651925158) (lf 7379517370382741323804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 963882476215304256) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1044938474622804028) (lf 16846315707) (lf 16846315707))) (node (node (lf 87971467575436) (lf 1116991671687872547) (lf 101161244229668) (lf 87971467575436)) (node (lf 139100906021021) (lf 963869282075574316) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 9298239989218691383372) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 1044912088491556872) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282290311) (lf 1135026963804553306) (lf 7231952432688632627242) (lf 12282290311)) (node (lf 57729259986953) (lf 819750793988456494) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564993069) (lf 111060070424650) (lf 59930564993069) (lf 59930564993069)) (node (lf 3424567) (lf 891787499184635912) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 1044909887320719368) (lf 155653)) (node (lf 1368201) (lf 1135043456478969976) (lf 7231970447087142141994) (lf 1368201)) (node (lf 13490512069) (lf 927837185984954414) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 127552744915007) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490069641) (lf 3375457) (lf 1044936278015803448) (lf 13490069641)) (node (lf 133602945179827) (lf 7527172381168909221904) (lf 8560172059089269456956) (lf 133602945179827)) (node (lf 15101190289) (lf 9298086853637220974644) (lf 15101190289) (lf 15101190289)) (node (lf 16443662517) (lf 12818677796) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422740499) (lf 837759150552727568) (lf 1098976173398310932) (lf 3422740499)) (node (lf 35737953558581) (lf 837755296893321244) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021967331868874) (lf 1135019264605519936) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019293) (lf 891820484734795844) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270363) (lf 1135006073083625524) (lf 891816085010481188) (lf 270363)) (node (lf 138551150198940) (lf 1135006070465789996) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693605) (lf 8265123247394833252438) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 801715503818244104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3547567) (lf 9396125716) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 837748699420786704) (lf 7231952437086679138354) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 9150503890549486485550) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194343) (lf 97862910623764) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 108861047144518) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 9150512881256066826256) (lf 8560199085085080240196) (lf 29140480991253)) (node (lf 1080987069697294480) (lf 7527109351664846848054) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130803) (lf 945860936248999974) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 918823944650850332) (lf 891820483057057812) (lf 1237015)) (node (lf 1531963) (lf 7600959364060951412764) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 7600977402648716738632) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153060609606975676) (lf 945864779774967878) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269903) (lf 1135009371618508858) (lf 945866977925742628) (lf 1269903)) (node (lf 581699) (lf 113254932676652) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 122606687084582) (lf 16040911047) (lf 16040911047)) (node (lf 3522835) (lf 1044909887320260616) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 801732002532704294) (lf 1543577607)) (node (lf 1351139265865949220) (lf 8264925050528321617936) (lf 1044932977064902706) (lf 1351139265865949220)) (node (lf 59928551710789) (lf 7896044232040197341236) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 115455096930324) (lf 1974505) (lf 1974505))) (node (node (lf 3154255887) (lf 3195253) (lf 101158828146708) (lf 3154255887)) (node (lf 103916265447603) (lf 900805692213264412) (lf 1099005860212703324) (lf 103916265447603)) (node (lf 16376283332) (lf 9298167919530025418806) (lf 16376283332) (lf 16376283332)) (node (lf 8658034793) (lf 882798991828877354) (lf 8658034793) (lf 8658034793))) (node (node (lf 12349259912) (lf 117658683621420) (lf 1099005860212703252) (lf 12349259912)) (node (lf 9224227824150620029098) (lf 8265105201110486532124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 9150548940839411433544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1098989367538212938) (lf 2105535) (lf 2105535))) (node (node (lf 1319057) (lf 1008916274136809507) (lf 765703203366191142) (lf 1319057)) (node (lf 15369609413) (lf 1008918473160097836) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860028488) (lf 909832137216704520) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195173) (lf 6936777487219280986120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 909820592613048362) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 7379517363785671557136) (lf 8560172056890246201400) (lf 16174669969)) (node (lf 12322920488879339945998) (lf 8043681235024925491252) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 105015306240036) (lf 16443662515) (lf 16443662515))) (node (node (lf 149535729000462) (lf 3539325) (lf 91265639432212) (lf 149535729000462)) (node (lf 93696104730989123407855654) (lf 810733699129049116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 9298167921729048674362) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 1098976173398417458) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 828760191729549348) (lf 14698373275)) (node (lf 35738221977629) (lf 900815587817930796) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 8265105227498765598796) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 134148204101727) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348927598900822020) (lf 1008919577168183374) (lf 891803992932794406) (lf 10773348927598900822020)) (node (lf 8486466157489772093634) (lf 1117015860944044076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 122606687715366) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 7231970428395444469768) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 9395535892) (lf 155655)) (node (lf 1515657) (lf 702640711002193936) (lf 8560136020396645777450) (lf 1515657)) (node (lf 128106595147913) (lf 1116988373153087534) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824881924623630630956) (lf 12818940012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033287691) (lf 3490145) (lf 891816089708183612) (lf 5033287691)) (node (lf 8929061901273753084066) (lf 8265042144118633463824) (lf 909830484996472892) (lf 8929061901273753084066)) (node (lf 13758963857) (lf 9150548929844295155764) (lf 13758963857) (lf 13758963857)) (node (lf 16712114405) (lf 765703202493775910) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 927831143100301328) (lf 909828284765110292) (lf 14161207443)) (node (lf 1405189058262908980) (lf 9150422815860589019164) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956382669815962) (lf 1008923970718318656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 945863680263340100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 927841589735833654) (lf 1044938474622779428) (lf 221207)) (node (lf 516155) (lf 927841584031383596) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 891787497707831304) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 97865930522660) (lf 1409359877)) (node (lf 837765199679471754) (lf 927820693310373904) (lf 846774592655032370) (lf 837765199679471754)) (node (lf 113813212455051) (lf 9298086850338686091310) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 101161445556244) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3244397) (lf 1044946173620453450) (lf 86321394720901)) (node (lf 33538930286613) (lf 8265123208911926280208) (lf 9003056050843736145988) (lf 33538930286613)) (node (lf 63228026183699) (lf 1135007169977516086) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 1044926379995160614) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237127) (lf 1080953531236483100) (lf 107759387836436) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 8855337961075482624028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 8855355999663247949896) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1044943972181205062) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 113260637044800) (lf 1044950569250865188) (lf 1564823)) (node (lf 1630403) (lf 131948912050220) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 122604673466376) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 6567788562548890320904) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 891803995080278054) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 6862999522521609830416) (lf 9003056040948131495986) (lf 11142112669538808283150)) (node (lf 1495254455082893380) (lf 900818886352961588) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8255348851) (lf 14966030356) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301985295) (lf 3252619) (lf 111055640756244) (lf 5301985295)) (node (lf 103366442524850) (lf 981870486713892892) (lf 103366442524850) (lf 103366442524850)) (node (lf 1999044) (lf 927843783054721082) (lf 1999044) (lf 1999044)) (node (lf 113643749955258445950943288) (lf 1044957720505810986) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 131952334995500) (lf 846767993437601828) (lf 3959660571)) (node (lf 1548349) (lf 8855419025868775440412) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 9150566955237920948296) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 1098993770618060882) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 1117002666804314147) (lf 8560090982201348735014) (lf 303139)) (node (lf 47834058006599) (lf 1008919572671741996) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 74773166784520) (lf 15638257865) (lf 15638257865)) (node (lf 3326245) (lf 8560090965708674318344) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 828760197366743090) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 7379535378184181071888) (lf 909828285973217336) (lf 32439284441139)) (node (lf 13893197967) (lf 9298059832039456702516) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 107758515421220) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 3441023) (lf 828755793682972692) (lf 9731956873)) (node (lf 101717107957911) (lf 7896017197248293535772) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885321) (lf 963880277192015936) (lf 8120885321) (lf 8120885321)) (node (lf 8255266875) (lf 1004411580903374904) (lf 8255266875) (lf 8255266875))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 97862709297188) (lf 51131384569877)) (node (lf 68723839311901) (lf 1116988373152940076) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 8265123241897275113548) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 801717708613107720) (lf 8657969217) (lf 8657969217))) (node (node (lf 10846928735012479320070) (lf 1008923975214694486) (lf 1098969576329019430) (lf 10846928735012479320070)) (node (lf 8486466157489704943750) (lf 1135043453861691436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 105015709630520) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 846751502910849032) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 101164465455124) (lf 1106053)) (node (lf 127555698213000) (lf 7895909104260166680592) (lf 8560172049193664806954) (lf 127555698213000)) (node (lf 15638012041) (lf 7896107279136445759534) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623227781164) (lf 12818087956) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9597722763) (lf 3195235) (lf 1044938477039059004) (lf 9597722763)) (node (lf 1482805) (lf 7600977371862391160848) (lf 8560235109484052758588) (lf 1482805)) (node (lf 16175079625) (lf 9150566944242804670516) (lf 16175079625) (lf 16175079625)) (node (lf 16443547829) (lf 1004400584578973734) (lf 16443547829) (lf 16443547829))) (node (node (lf 945853788618670227) (lf 1080953530431176720) (lf 1098979471933243412) (lf 945853788618670227)) (node (lf 12416639157) (lf 927827290380304412) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605901) (lf 1117012562409111616) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 107764958199876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778255) (lf 102265520652346) (lf 909834881834975268) (lf 778255)) (node (lf 1564855) (lf 900822184887795756) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 9298167939321234718810) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1098953083653881864) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 108861046964260) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 1080943082922672144) (lf 7305793456577180106802) (lf 8633913991695749628042)) (node (lf 120410416439435) (lf 819754092523339828) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 107758515421204) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 127552744915036) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 9150593946049359642640) (lf 8560235117180634153034) (lf 64325255864341)) (node (lf 12470512453668770955282) (lf 8855337975369133785142) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 122606687453222) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 98966985670700) (lf 111056849027092) (lf 14429642899)) (node (lf 103916399648923) (lf 7896125283639350624284) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 8043708267617806041160) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 1098987173548294214) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 131952334995520) (lf 134148203970596) (lf 4362346525)) (node (lf 11953940561512800755778) (lf 963880277192015916) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66527500755017) (lf 860280996443275272) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473693) (lf 6789167505832317108232) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 1044926382411153446) (lf 10134560903)) (node (lf 11745452175) (lf 7600869285471334072336) (lf 846777891189915704) (lf 11745452175)) (node (lf 13758980237) (lf 981883680853590068) (lf 13758980237) (lf 13758980237)) (node (lf 7986896947) (lf 12818677780) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 3539321) (lf 134148203511828) (lf 13892706443)) (node (lf 134153036562613) (lf 1134992876326191132) (lf 134153036562613) (lf 134153036562613)) (node (lf 5839052823) (lf 1135009369000771642) (lf 5839052823) (lf 5839052823)) (node (lf 141303956283577) (lf 882810542271004722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 810743601377476654) (lf 91266713174052) (lf 10537361555)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 843843) (lf 9298167929425630068808) (lf 843843) (lf 843843)) (node (lf 1958111) (lf 127558314950748) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 1135017065582231619) (lf 828753598149492774) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 1080981565829988396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 105012488142856) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 7231952413996934955016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989885118226436) (lf 3391835) (lf 97865930997810) (lf 1188989885118226436)) (node (lf 63225475784723) (lf 918813493921579024) (lf 1044936275599786040) (lf 63225475784723)) (node (lf 13893214409) (lf 8855355988668131672116) (lf 13893214409) (lf 13893214409)) (node (lf 13724936103172250681444) (lf 111063492804644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805715085) (lf 89619861889040) (lf 1044928579017981972) (lf 10805715085)) (node (lf 135801968418967) (lf 9150395794262824747036) (lf 135801968418967) (lf 135801968418967)) (node (lf 189124053827670) (lf 1117002666804314176) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980599003) (lf 1098979471933562936) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 927840490224205876) (lf 846777889042399268) (lf 103914386186381)) (node (lf 68723570745373) (lf 98960341893164) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 9150593979034708475980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 891789701160681480) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282355879) (lf 1008926174237950042) (lf 8560090984400371990570) (lf 12282355879)) (node (lf 40136939708425) (lf 7600869301964008489006) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 108861047169094) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 7305793433487435923464) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 111060070252564) (lf 1138823)) (node (lf 58827026571307) (lf 9297861653864642740240) (lf 8560199070791429079082) (lf 58827026571307)) (node (lf 58829174317131) (lf 9150485876150976970798) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 91265840758804) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3342691) (lf 909834886264209476) (lf 11476787339)) (node (lf 64325255864371) (lf 9150503874056812068880) (lf 9003056046445689634876) (lf 64325255864371)) (node (lf 1080987069697327304) (lf 9298167918430513791028) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8121147479) (lf 1004410480183771174) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022086335799314) (lf 783715955829489692) (lf 103360267517972) (lf 1243022086335799314)) (node (lf 1515701) (lf 1080949679992602652) (lf 1515701) (lf 1515701)) (node (lf 53332555702301) (lf 1135030259721961536) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245757) (lf 909835989198389318) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 981886984287633466) (lf 909835981346619428) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 1116994970222805036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 846751500763168776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 127552744914980) (lf 13221601413)) (node (lf 59927477723173) (lf 7379481334988652527632) (lf 8560181060790966075442) (lf 59927477723173)) (node (lf 8634058123378647646346) (lf 9150404814656219037748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723052) (lf 122608834625556) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918820095555379332) (lf 3506545) (lf 134149814780012) (lf 918820095555379332)) (node (lf 64324987297813) (lf 810733698323677212) (lf 9003056054142271029322) (lf 64324987297813)) (node (lf 16309248211) (lf 9150503894947532996662) (lf 16309248211) (lf 16309248211)) (node (lf 8658034805) (lf 801734198536060970) (lf 8658034805) (lf 8658034805))) (node (node (lf 12416376969) (lf 109962102112300) (lf 127550328897556) (lf 12416376969)) (node (lf 102816351084699) (lf 9150503880653881835548) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 9298086864632337252424) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 1044946171204460618) (lf 2105595) (lf 2105595))) (node (node (lf 6510092321) (lf 927851485340483656) (lf 6567806593440074252326) (lf 6510092321)) (node (lf 11953940561512599404548) (lf 1117002666804314156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 882780300131205128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 7748398197666958622728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 828755799320231978) (lf 13355835527)) (node (lf 96218744414351) (lf 8855247882485865283600) (lf 7305793459875714990136) (lf 96218744414351)) (node (lf 1695823) (lf 1135006070465888308) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 134155384815636) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 846767993437601812) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 8043564128240474112028) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 9150485882748046737466) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 105015306584114) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 900815593925050414) (lf 882798990016725028) (lf 12550627475)) (node (lf 33539064438813) (lf 9298275991627431346204) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 7896134317226884448332) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 127558314983528) (lf 8658067577) (lf 8658067577))) (node (node (lf 55528894341157) (lf 1080976071694614604) (lf 8560136018197622521894) (lf 55528894341157)) (node (lf 127007486189767) (lf 1080983764853276716) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016073) (lf 12818939924) (lf 16712016073) (lf 16712016073)) (node (lf 3375405) (lf 828737104401334280) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122437) (lf 3244381) (lf 891813890684928056) (lf 1122437)) (node (lf 92487031301390908245950482) (lf 1008885487811166224) (lf 1098979471933669432) (lf 92487031301390908245950482)) (node (lf 15101190345) (lf 8043708256622689763380) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250566708) (lf 6376095780) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1319057) (lf 89619861700624) (lf 846774590507466772) (lf 1319057)) (node (lf 9076653869361651925142) (lf 7527091322972686172188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 981896874993221696) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 1044940129527726140) (lf 16846250203) (lf 16846250203))) (node (node (lf 103364831715482) (lf 1116991674574110772) (lf 1044936275599491108) (lf 103364831715482)) (node (lf 139100905971869) (lf 981883680853491756) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258181) (lf 9298276018015710412876) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281824) (lf 76974941634568) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 15503646887) (lf 1080987066810892384) (lf 828755796099006506) (lf 15503646887)) (node (lf 7047028805) (lf 7379517380278345973806) (lf 7047028805) (lf 7047028805)) (node (lf 62129722662957) (lf 115461539856466) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473719) (lf 8560181037701221892104) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 1044909887589253128) (lf 286725)) (node (lf 1908903) (lf 702640709660016656) (lf 7305757423382114566186) (lf 1908903)) (node (lf 110514274869385) (lf 963865983540789294) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930162339885) (lf 127556167762024) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13490069641) (lf 3408225) (lf 101164465881144) (lf 13490069641)) (node (lf 133603213615283) (lf 7600959357463881646096) (lf 882808888305942588) (lf 133603213615283)) (node (lf 16174932113) (lf 8043744285419708792884) (lf 16174932113) (lf 16174932113)) (node (lf 139104933028069) (lf 7248535588) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 89619861864464) (lf 846777889042399252) (lf 5570453523)) (node (lf 66524279136309) (lf 7379535384781250838556) (lf 66524279136309) (lf 66524279136309)) (node (lf 999919527894007962) (lf 1008919572671742016) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889492573) (lf 1004411581708681284) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 270359) (lf 1135006070465912884) (lf 909830483788398628) (lf 270359)) (node (lf 1135011022429913244) (lf 100059853537324) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852564549) (lf 8855419057754612645974) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 828737101985120264) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3178821) (lf 134149814779924) (lf 1335443)) (node (lf 102816082649227) (lf 79169132527632) (lf 8560118010396182773810) (lf 102816082649227)) (node (lf 99740291233316286277107722) (lf 9298077843139431333934) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 122607492284436) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3309929) (lf 1044943974597197894) (lf 86321394720907)) (node (lf 64324987412517) (lf 9298086833846011674640) (lf 1044942872669552708) (lf 64324987412517)) (node (lf 1080987069563076752) (lf 900819985864589366) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16712130791) (lf 1004418176765280294) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 909834881834975252) (lf 3691175955)) (node (lf 33539064487979) (lf 7896107269240841109532) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861148) (lf 7896125307828606435400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754468946108) (lf 1004418178912763974) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1564827) (lf 109962102112320) (lf 111056849027108) (lf 1564827)) (node (lf 614467) (lf 117653516058668) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 105012756807688) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 74774038741000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 828753600296976422) (lf 2617319431)) (node (lf 1433647) (lf 9150368766067990708240) (lf 97863783383090) (lf 1433647)) (node (lf 59929625469003) (lf 8264979113515059462196) (lf 59929625469003) (lf 59929625469003)) (node (lf 2105585) (lf 122609640030228) (lf 2105585) (lf 2105585))) (node (node (lf 5301739535) (lf 3277173) (lf 103358119837716) (lf 5301739535)) (node (lf 134702591025331) (lf 918820090991181852) (lf 1099005860212736104) (lf 134702591025331)) (node (lf 1720516) (lf 9298276005921082507318) (lf 1720516) (lf 1720516)) (node (lf 70926621024313) (lf 891817740988891178) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 101165808402568) (lf 119857706909740) (lf 134148204101652) (lf 101165808402568)) (node (lf 9224227824150620029082) (lf 8855401011470265925660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 9298122893429356281928) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056439) (lf 1044950575089516626) (lf 2056439) (lf 2056439))) (node (node (lf 1843361) (lf 1008916278633300040) (lf 6936777503711955402790) (lf 1843361)) (node (lf 13758931077) (lf 1080976068271767596) (lf 13758931077) (lf 13758931077)) (node (lf 136905372803303) (lf 909801897895477256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 7231925392399170682888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1044928581434409002) (lf 1122313)) (node (lf 1974417) (lf 8264961079325340647440) (lf 882806689282687032) (lf 1974417)) (node (lf 12322920488879339913230) (lf 8265042163909842763828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 105015708942372) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 1044926379994693652) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 7379508363183486566428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9298276008120105762874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1098976173398679602) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 981880387217866798) (lf 846774590507466788) (lf 1286173)) (node (lf 68723839311925) (lf 918829986595848236) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 8855401037858544992332) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 76974940913672) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274414894044026257412) (lf 1080977171206242382) (lf 9002902911963730853926) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 1135030259721961516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 105014770106410) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 7305757404690416893960) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 91268860657684) (lf 155659)) (node (lf 1908921) (lf 7379400270195359711248) (lf 846770195682263082) (lf 1908921)) (node (lf 15638012101) (lf 1135002771931004974) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 9396125791) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885902347) (lf 3514795) (lf 909830488217698364) (lf 2885902347)) (node (lf 8929043885775664726162) (lf 8855337954478412857360) (lf 8560199080687033729084) (lf 8929043885775664726162)) (node (lf 16175079629) (lf 9298122882434240004148) (lf 16175079629) (lf 16175079629)) (node (lf 16712114357) (lf 1004396186532397094) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 963859940119330832) (lf 101161244229652) (lf 12013756563)) (node (lf 1405189058732695606) (lf 9297996768450533867548) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332555817037) (lf 1080981565829988416) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 1044942878508122180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 1008906383028650038) (lf 103361341259812) (lf 221199)) (node (lf 516151) (lf 1008906378532012076) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 9150666042126304673878) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 909801896485748744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 101164465455140) (lf 2483101701)) (node (lf 1053944579064422562) (lf 963849490866208784) (lf 8560136024794692288562) (lf 1053944579064422562)) (node (lf 129207314784459) (lf 8265105211006091182126) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 105015977410580) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 3260781) (lf 111060070531146) (lf 112710479126669)) (node (lf 64325524332597) (lf 8855419019271705673744) (lf 8560199086184591867974) (lf 64325524332597)) (node (lf 12470512453668972421186) (lf 7527172402059630149686) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 1044957720237375526) (lf 16577880247) (lf 16577880247))) (node (node (lf 1499287) (lf 1116982328255512604) (lf 1098986069003108372) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 9150485866255372320796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 9150503904843137646664) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1044957722384859206) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 117658683621440) (lf 115455969345572) (lf 1826967)) (node (lf 1663171) (lf 136347495432236) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 105012487553032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 6936723444023752441864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 909818393589792806) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 810727102059282448) (lf 1098976173398786098) (lf 11142328850567594852366)) (node (lf 1495254456089550922) (lf 918833285130879028) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 7852679251) (lf 127556167467028) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 3375481) (lf 6174310420) (lf 9731956875)) (node (lf 1098981675520925874) (lf 1008892084880769052) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 963872580610555962) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098971775352168490) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 136350381572140) (lf 909818389160312868) (lf 6107144219)) (node (lf 35738222026805) (lf 9150566931048665137180) (lf 35738222026805) (lf 35738222026805)) (node (lf 827459) (lf 9298140907827865796680) (lf 827459) (lf 827459)) (node (lf 2023663) (lf 1098993765584724050) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 1117002669690388552) (lf 801732000385220646) (lf 319523)) (node (lf 56630687948871) (lf 1117005965339246636) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 1044940126038065160) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 801715507710803976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3293529) (lf 846774595876257842) (lf 9740205138888510980100)) (node (lf 30240126951443) (lf 8043618164838932889616) (lf 8560199078488010473528) (lf 30240126951443)) (node (lf 16040714439) (lf 7896125296833490157620) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 108864469516324) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 3473791) (lf 846770192460890132) (lf 88520417976457)) (node (lf 135802102669491) (lf 8043591149838238384156) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967241) (lf 981894675969933376) (lf 8120967241) (lf 8120967241)) (node (lf 8255135803) (lf 1044940129259290680) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478020867438799962132) (lf 1135002774548742190) (lf 1044932977064558628) (lf 10478020867438799962132)) (node (lf 33538661785629) (lf 1135002771930857516) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 9150566957436944203852) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 828739306377379848) (lf 8657838145) (lf 8657838145))) (node (node (lf 10847144912193109418018) (lf 1008923977362178134) (lf 6789203553321033809962) (lf 10847144912193109418018)) (node (lf 1646665) (lf 6715425586424339398702) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 107764958462020) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 8560136001704948105224) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 103363488743444) (lf 1138821)) (node (lf 1400875) (lf 8043483056850111528976) (lf 882798992701292586) (lf 1400875)) (node (lf 1044945627757707400) (lf 8043681231726390607918) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 6375637012) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3228003) (lf 103363489136700) (lf 10403029131)) (node (lf 33538930286643) (lf 7896125277042280857616) (lf 1044938474623041596) (lf 33538930286643)) (node (lf 15101141137) (lf 9298140896832749518900) (lf 15101141137) (lf 15101141137)) (node (lf 9298276040563618513076) (lf 1004403883113906214) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004465171) (lf 1116982327450206224) (lf 882808885621522452) (lf 29139004465171)) (node (lf 1515703) (lf 963856087936139292) (lf 1515703) (lf 1515703)) (node (lf 51133398229021) (lf 1135026961187029056) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 107759388057668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 918836589504331834) (lf 107758314094628) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 918836583665713196) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 9150666044325327929434) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 765686706262540296) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 111060070252580) (lf 4630814725)) (node (lf 33538124898341) (lf 1116971880478507024) (lf 8560172053591711318066) (lf 33538124898341)) (node (lf 8634058124478226456770) (lf 7379517383576880857140) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 122608700391444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 3408241) (lf 9396125788) (lf 918813498284261508)) (node (lf 33538661720085) (lf 9298167898639304491024) (lf 1044946171204436042) (lf 33538661720085)) (node (lf 14698602707) (lf 9150485880549023481910) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 1098983323579875366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 100066497314860) (lf 1044946171204288532) (lf 12282159239)) (node (lf 138001394393267) (lf 8043699236229295472668) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 8265069196502723313736) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 1098987168514957382) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 136350381572160) (lf 127550597431332) (lf 6509830173)) (node (lf 11953832472922519257092) (lf 981894675969933356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 860285394489851912) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 6936741458422261956616) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 91268861231142) (lf 11208302727)) (node (lf 16040452267) (lf 7896017190651223769104) (lf 8560136028093227171896) (lf 16040452267)) (node (lf 112713566560397) (lf 1008905279020466228) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255332435) (lf 7248535572) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 3187075) (lf 765703198936973332) (lf 11745222791)) (node (lf 1499191) (lf 783712101364776988) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 7896107285733515526202) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238713) (lf 882803389875388466) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 819750800632234030) (lf 1098969576328445988) (lf 10537361547)) (node (lf 33539064504365) (lf 9298167905236374257692) (lf 33539064504365) (lf 33539064504365)) (node (lf 843811) (lf 9150666034429723279432) (lf 843811) (lf 843811)) (node (lf 1958079) (lf 134148203995228) (lf 1958079) (lf 1958079))) (node (node (lf 1400995) (lf 927853684363739212) (lf 7231970444888118886438) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1117010363385823276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 74774039224328) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 7305739390291907379208) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3473755) (lf 1098976175009464370) (lf 1122439)) (node (lf 32439284424723) (lf 927820693310537744) (lf 101162318266424) (lf 32439284424723)) (node (lf 15101190349) (lf 9150503893848021368884) (lf 15101190349) (lf 15101190349)) (node (lf 13724936103172250681396) (lf 111057050353700) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187981) (lf 89620667195420) (lf 93465736462356) (lf 1187981)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 1135017065582231616) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 882810542942093372) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 1008905283517022260) (lf 882806686598234148) (lf 103914654638221)) (node (lf 103916399665309) (lf 900818886352863276) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 909804099670196232) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745419399) (lf 1080983768276009050) (lf 9002812842170206535722) (lf 11745419399)) (node (lf 7047028807) (lf 8264952088618760306734) (lf 7047028807) (lf 7047028807)) (node (lf 62129722712109) (lf 122608835199046) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359031) (lf 8560172030501967134728) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 115458116829204) (lf 1204359)) (node (lf 58827831894059) (lf 783705503087034384) (lf 1044928579018391594) (lf 58827831894059)) (node (lf 99740291233317385855918146) (lf 9298059828740921819182) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 122606686879764) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3178857) (lf 107761535516740) (lf 13624270987)) (node (lf 33538661834789) (lf 9298077826646756917264) (lf 1098981670956924988) (lf 33538661834789)) (node (lf 1008919579920498832) (lf 9150666023434607001652) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147447) (lf 1004411579695415334) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022085866012676) (lf 810737553593761820) (lf 1044938474622779412) (lf 1243022085866012676)) (node (lf 16711622837) (lf 1116978477548437532) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 1117024657037197376) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 909835982755938374) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 1008908582051905594) (lf 1044943972181000228) (lf 1564833)) (node (lf 11806492703664705601568) (lf 1135009369000722476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 882780298319003656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 107761535877253) (lf 3162443) (lf 9396125732) (lf 107761535877253)) (node (lf 1351112876580225060) (lf 7527055287578597376016) (lf 9002902918560800620594) (lf 1351112876580225060)) (node (lf 8634058124478159274122) (lf 9297978767246163886132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 111057050353684) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3539313) (lf 91262015537172) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 819740897712635932) (lf 1044950569250947154) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 9150548930943806783542) (lf 14698569875) (lf 14698569875)) (node (lf 8121131113) (lf 860288695306485802) (lf 8121131113) (lf 8121131113))) (node (node (lf 101165808402568) (lf 109964249595948) (lf 7248510996) (lf 101165808402568)) (node (lf 138001260109995) (lf 9298077833243826683932) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 8043744296414825070664) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 1044957722653294666) (lf 2105591) (lf 2105591))) (node (node (lf 1319069) (lf 963880282359513160) (lf 6789167522324991524902) (lf 1319069)) (node (lf 13758963909) (lf 1135017065582231596) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960349040712) (lf 891817738707189768) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 8560054936911655288840) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 846770197829746730) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 9150395787665754980368) (lf 7453367412465659838520) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 7527172400960118521908) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 105014500835364) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3416479) (lf 882796790993436692) (lf 1187857)) (node (lf 30239992635415) (lf 8264925057125391384604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 9298059835337991585850) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 1044940128856637490) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 918829992434565166) (lf 909820588183601188) (lf 14698111123)) (node (lf 68723570860077) (lf 810743593928343596) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 8043708269816829296716) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 1099005865245966440) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773132750418740527108) (lf 1117004868713644108) (lf 846767996659007526) (lf 10773132750418740527108)) (node (lf 127008023060679) (lf 1117012562409111596) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 9396019220) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391789) (lf 8560117987306438590472) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490004101) (lf 3277149) (lf 909828289194442808) (lf 13490004101)) (node (lf 92487031319405306755432466) (lf 1080943082922835984) (lf 7305793462074738245692) (lf 92487031319405306755432466)) (node (lf 16174932169) (lf 8265069185507607035956) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028083) (lf 127556167467044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 783715955024183312) (lf 891810587452260372) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8264961085922410414108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1008918473160097856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1044957721713770556) (lf 16846250171) (lf 16846250171))) (node (node (lf 846764701413228684) (lf 1116991671687995444) (lf 101162317971492) (lf 846764701413228684)) (node (lf 103916332548252) (lf 1008905279020367916) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047258149) (lf 8265105228598277226574) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 1098955284020101128) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 1117015863829921888) (lf 8560118005998136262698) (lf 15503515783)) (node (lf 4899512329) (lf 9150404811357684154414) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930637) (lf 115458116935762) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 891787500258377736) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p36857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac1e445058a72141221fc3af087d10e61d78438886f0ebc21b42fb872a0bea17fc39505fd0c061ca830086970e4c1a5434587260d121a1c393068508060ea82008467075c119428b83b20a2a147c1d9051d13061d884c087d70eb41f544e78a76139a272c53b09c9138e29d84e285f30e5417c42fd872a0bf2149c1d905250a360ec828c85230764148423583ae08d21f6c3ad07d90fa61d683e887cb0eb41f243e7875a0f9a21dc3af087510f61d7843c89bf14ec26f44e18a761382286c5390a19142629c85088a0f14e4283450b8a72142a06bc3ad01ad4e6e0eb939aa61b14ec986418383b2060a98cc39526314bae01e92eaa79f163434b47bd8f7a065a9e6c03507754f2e08193b4a79315a434b47fb91a61fea9e3c7ad1191035e03185ad07d9034e06b80d300510eee1d183baa78b04c49d547b9904a1ee29e1c6f706894f0631286230ae94efe1ca812f05f1234646988d0a77b031c61053bb9ee24ee67bc816d1ecd4ede39f87470e414ed61d18035023e4e041dd4b9d973a2c7c586835115a54eae29d86b107be13925ced3ab175e0d4c5ce45478a6e071c3ba8546868f0e4c1a353b3838e151a3edc8170fb54ec69d693af837e068c0be45ab852600a411381610691169e2d585a70eb109f60e9827ca75b06fc09f53ab86ba0da466953a98dee0d1a9a2c77326894e9e2cb80490b824e9603893a3914e1e5e4418796a60b07140a351638476458c04c90408fc74c143f153a1818a09421a4c39306914e7e1c986f706914e760ac817ea73717c40518232a7331d743398714a72b15f42e0509f8c5e18ac2ba509da13a4e5484f8445216d4e5684e93950886428a9cbc4010afa0eea9cac447213942ae235843ea13b42bc855844921394e4e3a3873d0dc14e4609884e2a71f0e4c330866506954e360cc81a302814e2e1c986610cca0d129c4c1d10126088a9c3c663098d0ef62c183bc905f220c41753858332068c0a35383a612047a3d6c8830f594e0641887af902e1eba9bfc61f07220314127537d8ebe1b9c2ff85150e2e18f446e88df116d0e7e3b0838b037a0dac1cf537b8c3e180431e53798ec60e729bbc52f0ed615129bac3ad0a7a14ec1f65373812608823e7c651020219ec3e7827e8fdb235c3f64149829218043018d7682932f142ff8be6828b05140cd8148a6e3044c26042e7871e0b9a9b7c79310514d2e1c5934aa6db00c41dc536b813610e29b4c81926cf23a43f15365910e1ece46f87b2a6c704c40a353618ed614bc30e846726bf18fc9aed30510a52f0e37986f10ae902f62898bc2817302e400b80bca6b7026c21d5359831e03929abc6f50e4d4d560a78500a6a7187c31f5351813610f29a7c6f9097a14229a6c52f037a4d2c2a28821111b223c446534b837a0e829a4c6ef02a60cba9a3c3930dfe4d163118758a68714dc2a353418a720e4c3808758a67f172436c47258d121c920c1c66f02260a3a0c0c1810332060a99ec10102414cee2bf81e4a673166c02883d6a66f1f143c9c8d90f254cd607b80b68dc71bdc3ac46df8dc61cfc36f53338ee61c82998c8ad0f8d4cbe4198826876b0e8c1da532d8ac6157420583e8a6571c2433d53298bc6183a991c03926454c9e1d183bca64b06fc0a1532381e602da990c82b115b233445640ef82ee03bc059531f85721c2c33d531d837e0dfa98dc23903c51e2e417878b0f96078a3c3c787118e19ea98cc6b502760bf241fc83f11ae209a98bc83f11ae1f0a98ac587006a0ef2989c66d0e020a42988c10302414c3e2c482bd03cd4c3635a813b09c54c2e1d4864f020612d2984c7c90f5722cc3d553018d9e1b4c3ac52ff807a0f2297ec6f50a114bc604c80b28c2b0ebc97846118c2a152c30852fb8bc6111c30952f18be2028c21d50cd8132094c118406980d200bc01690d28f9f1fb446b88c28f03166400385c10e574c043e74069818a01a406380df25d21cac97f92fb08b200bc0168067005602dc04c809b2182457c8668781217e080c0df81488fb314f431884728e5700bc016802b25fe4bac86847298e521cf439547d580c200a23e8d2dd03610026004800325e11e160978315027d1e062bc80090006166400387cf0fa21e043c2889f0fb221042df92fd0c06108a3c7c78f0fa920ee3e9888310754c1e39d863f11ce4c1647488b4a607235c41f48338f0220ca003c007000216640f8530191ae227a427c8bb109d457e2f285e322bd1f5e46b87d6a5ff00c4017802d21914bf600380030bca088297dc02b08b202f297cc131036120263c7880890c71e1c43152f78012000497ac59707a922863c288a0a5e717042a98674a5d7163c97548358f0a20d2978c5e308454bbe3af863ea5db23643e852eb8756103c22c83c8a5d300bc016900c908f1e2c42352e791ae1f3a401c7cf11ae200a972c5990b814b8e07492e191161e7e45d879ea5bf04d409c8028826f04dc0998028a5bb04b40958028a5b71bd40ad8508a5b3031407352d787160e7a96ac1bf25a704bc0a352d1a12e112484941e3839a078a967d2d1259e4b4c8c8829924654b4696882af052e0aac8b952d3853a0acc8b352cfa59e4b4696882a305724592968d181053e48aa967d17524460a9c92d52cd80b6017c0d852cb862e04bc0a243b787460eda964d2c9259600bc80652cb9ece4b2601680331ed1) (ReplayFast.packedGroup 6 0x1dc01454079946326c1a6940718ee146c62d947d837a4f62a03cca31936327c9ee834d18b606f49ec85112836325440f815b1172501aa3dc4b72721513e058817aa83f187ca2953dd87124f742a38c9a9157228445553dd95ea0d340db93dd193e099c1318c5b14be2fe43b79458a7bb2bd40db8389069a507c63b93dd14be09841bf8bf918b61bdc30f942127b220842898817192a513c0b28c830a16033420c8464a7bb2bd43b58389283e31dc0db834d28f6144c64a86f527ba316aa3dcaf5069a518aa29c76d28a551e637a9434a8ef063ca2b53dd86fe515ca2793dca8eb1f344185473818a0864072937f28e34d9c3cd546f8dde106c280546d819a119aa1bcc9b07de13a4a1b84a4a8d718049b65469a6aa0392a33c51f28c551960da851f27b11436380850ca8c706dc9ea93651116063ca30c79f01c9517e09782fca81b1874a06545d891211dc6358c830c3a516e063846707f618faa2cc0c528af4b5ca2ad41501c9514ea109451a7f618f2a27c42b289b059428547bd8f661ef2a25c7b911c951260a986ef0661505e9b3880b282e093aa23c7b501c951163418720a88706740d58140a88304bc17f543f8856141a9f2d3e50a8950f6a0a92d6a8771d8c96b543982b6142aa1bcc8d085650d625b8504a867187423254318b5a0faaa17c42b0a1550b69988612a6cb06dc9b2542b837e05eaa03cca30ebe2e0c1c086010e0218f4285861d280d50763af941d27a94fde37488f30c3e086445a936710164fdc1275429a6ce093aa13c42b284b0594380850a8c831d3c272463b8c821cbc31d5423836e1512a10c1b52835507e1a681b70a3a4f6462d541d910e222c46388b92831506e3b692d6a8331c5c39a863ca82f1cd419854158f422082a09c1bd27b213a42878c8d192a4b6e29d84b725b550463b792d6a81f1a443905365a7aa4d940b953d98ede4f62a06c0c708c9502e45c863ea81305340b954078856320aa02c17326ca1512a01c63d0c062e0aa00c6f50a154ffe30e83cd08cd4ff639692d6a7f7208c45f53f98c0609129fbc18f06614fd62a293f3911a22f29f8d35501cd4fbe429879aa7db188412847b58f3e1ed29f5c86310594fa637384fea7cf06ac0a353e58e2e4f8e4638886a7c34f549efd2e101cd4f669ec92d6a7bb031c64153db873a4f6641093d7911a15129d3c82f0f754e860ad8c94a72f06ec971d2e30a890156029805503614dee3c487baa6b34d640b95379a5c64f529b9c19711354db6072863d26ab1e8c45f534d837e05029a2c0ab00514cfe1ed84e4a6771b9c469532b99064c7e06380e6a61f085c19850ab822619bc14845ab83b216aa1d7c3af21554bce2bd92f2a5eb0fec9d347cf83a61f3a8b1c23d22c54336016811e91e71d7c9bd48f18b024caa477c589263d23b61c5934c91d706cc07048e980624e5a473c6f32689237e1c893a091bb0e2c9bc43bd87460ef246cc3a326d9235e2f3937291a714c49aa48cd874a4bd245dc033261d223e0e6933a81df00e407748838d4e4cfa392c7710e4921660eb90cc84f7074c13d41df839a077a1d0c38b0741093e1c8824e84470744111422583a20892110c1d1044110a61d38428904b06e496c45458a5e15121e8c3a507a10f5e1d283d685d30e3c17441f3839e07ca0f7c1cf03dd07c60e781f083db073c0f6425187220942126c3910499108e1d3842285cb0e3c172432d871a0cb20f2c1cd03c907860e681e083cf07340f3427f83a609fa1cec38b07390e6e1c5839a87330e2c1cc43b987460ee2259c3a909650f4e1d283d287ab0e941ea43d9874a0f62257c3a9095d12c61d484b089fb14c427e45018a621402232c53508c904264128108904720944114815904a2052400c82510011fae41287ea8f4720943d14197911e065a3dbc88f0f6d21464478850902f223c42c47a1911e1e82009c81700251f3640b87cc8f33205c3cc47f1902e1fc23c4c8830f112206441888090df220c43748659106219245cc8bb1171215e45d88568fcf22ec3f347e191761f8232ec8d30cb91fd646987f490cf234c43348c791be237243ac8df10e9213646f884c901b237c40647df91be1f7a44bc8e9112d1e36474878c90e723a4439485391d2214a405c8e910151fde47487f6916722cc463487f916621fa436c8b310d9201e459880690fb233443e4843919a210a435c8d910d5201646c88048f83235c3e0477f91ae1dfa42ec8d710b91cee477873a918323cc39d489d91d61cea44dc8f10e752266476873a912f239c39d465d918219722adc8990ab5225644b855a912722542ad47c19126156a3dfc89d0ab51eee44d855a832f1f040cb47a58f7e065a3c6c7bb032d04263d2810880271e3400947898f12004a3c1c78300251dfe3bf801286570e34195432f871a0cba198c38d066113fe29884fe89af14cc26b44638a6a118a233c53508cd10861d38420884f0e9c213441f874e107a25ac3a909694f0e1c993c2a5fb14e497e53b38a6e4eca9c8c53b27214ea61c993a8a7ab06ec9bb53d38ede4d2a9c4c5e727114dae1d7936aa6e319bc9b85351875e4d4298ac3a326294f460e19342a65b0164996531383b24c4a9a4c38d26914d6e1d7935aa6730e9499c52ff87564bfa9a7c539269d097e1cb825e88e714f4239422d83ae08b2118c1d7046108be0eb822e8793)) (q (ReplayFast.packedGroup 6 0x208ca0d836906a2530c57a4c3d98b606d457a8189193e109452f8485190618742488c7727fe119c2328c8d0796106420d8131192a13940ad87470a15297e64d8c3d14be31dc64f8c9b0ed61094a4e8af5038203dc9ce8545111622e45c18603290a18f29d0c15502ae00a29cec7d10a1e4e8252fcc9b14be30f60de8c5a94bf326c212847b1906297c066947294bf109423d8c83091a31ac64f87d114be30f40e080af18b65044a558b82987b327c212848d18d611ec6418a5f15ea316ca1b941094bf18743b58821103e205c45c84ab88ce0fdc31f442594be30f421284ab091e191c2418c771906517406387d1170603943cd885318b65314651872729261bdc3978c4906a2522a0bfc15b02fd12ae52f945d193e52a461e84250386501c52f8c9f095631dc5c18603084a4e740638c8308fa31ac62d8ca306d64b5c410881f0f4222e407484030c754e7652f8b83187a10940e187d118b6522c1a88c49265705640be47a58f3e1e9242ac87510a94a4645a863c8957297ca2e8a5f084a327c5c1932b18b5109661e8a5f193610943238b83095631dc4bf94ad03761f4406280e50f361e7c9b3888b0a8a1cbc3b0824f1946085c10c8c49130305649cf497f8fa2146c2878ca326ae3252255c425295a297c212847919062e0c64d8c3d018e06ec3e881bf02fa05640728c490f3608649b394b4884b297c64d8c3d0fa2327c5c18269084a31dc25184a70c62036c255850f192a25f60ad897b837e05f2255c3ef08ba180c3b581bb12fe25ec9ea93971112221c4458867109a1e7c45c844f08a2039431e863b083200c42be819101821cdc30c861b08e60f2c1ed8c8d09ae0eec41393030f8212ac2144425993609a45c18c9f0ed630f49ce84251946316c94881bf0fa21ca422c8455187a02ac0588a5f037626044be949f034a056c0aa8159005231241a894570d06131c06384c119060f8c3ec549f987a1f440be52918fa2060461e442588821dac52f81bb187a1f44300851118b60e7c1b5949f1042206c40f845508b21e843ef88b9048a090ca2b9291250e03a431d857f005e179c04980c7084a0ffca66c83f07754e761348b83193e1dac52f81bb187a1f444c0897d27aa222c448879f1046316c47693d9073e0c0c1a88ca3189205649d4939f04aa095c1298229273a115407293790e52031c033866519060854239858d0b4215d29cec1bf2739532e1e58466a9930314a30d4611115531e39f87470e4d53163b1836b29154cae3b687d12656506c1a8836b1892328c3ba94a6a9874e7462454c190a61192a5fc51b194552f63568758a977106ca5cc62108c952de3348758a96b1884127549f86d6527c9ec54b38b8252c645087c4a95f211c3dd54aba73a0d44624549f837e527aa52c4b70a121d1c271549f8fa214449d0d3a102fd30f652f8af5187a31dca4f94a50c8e120c64194ab295b098c5fc54ab8366031c072879f103e1e6c42987d10c42119420d8c9518b650ec9ab8ca2a9531db462d54a5a93e30f4a5285471945529e37b8726a94b31dc64f85ff15ea1f445c180b906ea425aa51c14d06a605caa1dc36d287552869f780e4a93f297c57a8c3d18ee06cc64d949d8a3a316ca1b93d8a93703140724c3d987a2bd2a4cc51f292f1d842a24c3d94be30f462d848f193e06cc3b6932b286e506a61eca5f0366326c62d876f187a098c5c18bf906d2516261ecc9b18b64f746518c3d286f0da45c153dd86da519261eca5f19361dbc0d993d90a26325437a943718d611d461e47d18fa2099c9ee52f98a764be2a43c76329294f7652f93dd290d525696b8717291f231c40d53dd98b606e43e893dd091e120c63b8c83018e523c3978763194603943cd88532927119420c841b192a524637a9438a91f0d3462d87d10906320ca46c0c7291706e4a2b548794be521c64d548984320cc2a43c34d0376316c9ec876f0fa24f74a438c770a36328ca098c6b08fe30f2a43cc5b0ede06ec1a687d108f230f664180c728ad1f469ee87d1038630f4a03c775268530f664f8c5b0eda30f452f940718ee4f743e881c3069a328c2ff94870c7a22f445f88171046506c1cd81890606020c9b18c8d27ff125c2428c6b27fe320aa43cc9f187a297ca42c61f28e709845fc4c3da80e31dc64f93dd069a25fc4bd948506f6316c6248b830eda06e4301941b28e6515c41088191036207c5fc80bf031e030c06080c70f42202c3ef88b9190603a412182450c7a18ec3188069042e223c39a825f0f860cbc0fa877f04ee30f2a42d40718ee4f743e881c30a6e327c1a68ca30ebe17fc62d81b928362074410881b103e219c3d088c7117218f431d87370e6a187430f87170e26320c5fc85150ce2036c1cb8c9502b606c409281310992323423e80e9095231ac1fd84d6a80f1f4464f834d0922316c52f876d0372501aa2ec1b918b5501ea0d932b903e22e441088170f4211dca2e932a8fa3327c9ee834d19361daca03837b18b62e0c0de941b27b2207c45c87d118ee180c287863d192a185c30e861f0dea056c2858c8317f24e6c06d825f28ff081410181448fa34f743e880af28fd1f4664f8c9b27ba316c0de834d283620843d0898112fa297c134839728fe02c40ba80ab02ee039405f80c7190614f43e854838dea52060ad942ea8ff4f744c0897d285605540ab938d00fa) (q (ReplayFast.packedGroup 6 0xdc1d195af03a6106422285e32b5256b465287bf0f9a078aad7d55f072a0e5c2ca85970402015c6df55a98e9a0e4c3ab8395072e56a42b385f30402007411655ad888a00dcaaf81e70f9620bc1dc83f32b5708146df4ca587260e541398271194956a61c98397047208bc1028db4ab3338e41028dae9c73557cacc8f031cde3cc401b84012b4e3c7422283b910621f3444782a51c71569e20080372abe562476395a58472568621281e2ab33566473595a11d09568e01883fb00921114acf55a180620fec024959d2b3f564c1dc559d889239eaacdc03107f620bc1dd559180625642accc3fb009200bcaca9337111e0a947195597805e165c1fd8049072e20c44148799114201bc2df80df0c6a09a2acac02f07f601241d288e92b2720c43cc8070ab230fecac7c049266d563644782a51ca9562e024879100e156261c983972b0f17c40518234ab0b00bc153888e9e83165c1d28f40aacb386cab28397072a157410080572ac13d0641987c1119a179c2f2845d08763d02ac1d4b10b7d56062f287c0aaff081c70d557d8bce108aabdc56708754f1e08082a92ac64f1c86655638af60aa4ab1557987ae154c259557790c620e2a59c57f2966223aabac02f111d55ce2c49571854e0792ab2ce1b2aca0f2420881ad033e080c0a35337a66e01c2ab7d33703c555b62bd86bf25e955ae29a80cd032d55a61168ebaaacf08bc75d530982020a94984556580765582ab1c6512aa155860d6819f0281557e1ca83972abb16b40318200aab7159c00e82009cbf16140f3933125f5386e72f8e1aaab3007405a555781ee09a2aaac7cd03c9554e23486149d63165c1e84eab80b20faa749c0930bce109a72fce931cbe00cc75582952706397c01995531cbe161475855539cbe3aac14a81e4aaa31afc33c4ea586c22e4a749c10302023a94749954f87260e54aa6c1130cde0a4aaa5c4132a9300ec1e45547872e191413455458fd62302aa1c393072e54ea75bc66505193aae72f8eb71d263aac1528e1a9d5754bc1078eaaaa830ffc1dd553f806e548644787cb105e0ff41dd4eab9d56386ca908033261154f65728ae306aa2bdaa9dc099045954e620185c4aa6f16e40e45309823e4c24447553587f6165c02483d6aa6700cca925531a6120792a97c1ad033e050aa96c3f30b2e4e52a95c03729e554a62d083eaaa4f196c08384b29d6f0e4c1ca828d0516199407f8e1b1d6e0af401985892a4b4e0c0f255238cf222cc3e4552187260e5407f810105163a4aa8fc321028554761c686e9112d546ea8d8c4d06aa310aa8dc35b06ce3322a8cc35502521a8c136830505ce23743fb8818aa2f1db4a455515806e1e2c1da5513837a06ec53b54b78cda52daa88c6e90e2d543e01981deaa1b164497f550b8d061a4484f5509838e541e09893430e7e1392a5cc0cd29714f5e09881408e234f5c388550580e24cdc0f247d5836204343ea550382ca1c0428455018ee21a2436e54ff8ef24f42a7ed415074153ee0a694f98dd20cbaa7bc7610a221512a7ac1bb09310ba6351812905d12276406889ca9e7162c1dd4d9d8c3a18f20a4cd9d02922f8aa78c69f05d136760a48d9d0c1235caa77d4ef24f61b0c96354ef8d7e1b2c93e54eda9da2f842898ad4a9db144428f8acc82231b9c9f1410d822204340d854eb8c0617fc5f64b518a3614742878b50a9d305641bb8178a9cf0e4c0ac81b0a9cb05641a454e382b610bc28554e1837e4d140a054df83ea097aa26c129289953761a894db84325122a6cc33129ae4b5aa08c1bd04320d44377815328220cc4a6bc80d1035323664683b8a9ab4da4127498186f62602a69c1bd28211f7610c835104861f743f09367103e093c39792d6a9a305649d44a69860a29a2a67d44b02ca2fe41a4537f8dde4dfa948c89725214d660d987a10f6e4d62a4cc1b328c25262132c76b037609923d2c7a501c9530e01c80b2a97f12dc271549da93a057c14554af808e07caa4ec183293a0a32a56c5ef046552ae0db9498a9531b9c38b549fa93e2d542908d74a93f147c28d8b3ca93b19b4284549382660be2479c0c527e223caa42c857111551ce1369348a8bb04ec272545782621392615c0c7018a30aa9f2c4c109954f8e3b093e4a7af4f8c2a2537f84324dfc9eb8330a68b068c096812b2856513c9a2544d8d460b9aa25c431286f058c285542f828a01f496e8142895718743cd87a110a622f4255541d8ebe06cca35541380ce039aa01d3ef01cd4ffea258172a7af20343f2539d8c025072651c131267d327e23384650b2e52bc2134c9b896e4c3264ac151065d32362e08c83914220a263bc36914bd31ae2d483ea98b71bd4a174c498f6605ca61ec12f02852fe6118822d0be251325c1d4a108c92bd643a888694bf4b5c4bfc1730fa31edc4104499818e0392212d4750775099630e80c726d9072621281c90936326c1328c5b037a1262334c6690d6d12663e88b83084a072424d8c9b092631dc52f8af509320dac6518351189205649cf82170ee61dbc2438c8317f21884066824f0fd225fc9eb4499884a072424c8c6b092631dc24d8c9b27b2504ca5f4a5f8a3a0da49ec41c9884a327c52f84850922320c63b861d18b61db40e48c3d10a622d4a0141c9884a03dc64f8c5b0eda297c2428c830c3a124463b81c90fa22e0c301863d117e) (ReplayFast.packedGroup 6 0x553c1c983951b923764081866502420a4c0b38dce9c0f19c4aa784ca9b4f015c01b80df056207943e587971cc6381c1088da69bdb36ec01b954f01ee37f46ee8ded1c3637bc7084e6f8a6612ca70dc2bd1c3537be1c983950cca0b1c1464dbb9b6a3c3c6f78e331b76551a70dc1e502064e0a6ddc0df04d6386c019805703ca1f2c3cb8e6301e236ea731c04700d5386e14a82bd2b5538360b380b29c0355544654df98bfe4db26f3c6450bbd36fe02380709b6b36d401b8dbf2a41373e00c802301ee02d26dfd54f07260e5414a8db7851a19942654db584d636d414a95ab057a38ca6dacdb5111e00cc7194db58f961eb4aa78f0b1c6600cc11ac103023d015e70d8e6f1b9e15fc6db802f00ae08d4ad68295111e1f2c4178ef71d863b1a11ac0571b6a39bc6e7857f1c3655a414a8e632acd015e6da805708b237ac02b845308b239bc6db802f1b9e110470d8393072a0e5caa795ad052a223c3e193031b7e0a4c011801f0402159c11a4dbf9cde36dc0178dcf1c3656b414a888f0f864c0caa7805708a611642208393072a0e5c2b4856d0402007411ac2351c1a37f46fc8e011bce178c0498dbe9b6f3afc70d80571b6e11647654dbf89ee109a6dbce1b1b6e56b414a8e6f1b9e223c3e5882f0afe015c220955f1b7e56a26dbcdb51b6e386a798c1e11dbf4cc43074df387f656c26dac0571b6a116470d955f1dbe37ca795c51925f53b7e70d82051b4e3b7c7378ebf1b9e15fc0f187c511421f2c3cb859707f601242df863500de037c1cb82689e3b4cdc0f14edf9e3a386c76f8e6f1bce08e47064f1d9e6236d2781c06f274616fa6eac6cb0b8136d675f8e1b1b6a3754ad48ec79b9e386caaf8f031cde15fc1fd958f03c537566da8ebf1cde373c2bf81e31cde373c2bf80570882386caaf87cb105e36fe79d83b89b6b386c1028ebf1d86386c76f8e6f1b9e15fc02b84412abe36fc1dc8ec71b6a08e46ea4ec790621f3470d8edf1d7e39bc6e7857f2abe565c76382392b193b0e70d8edf1cde3b0c11c8f149d9708146d34ebf9c360814737802f006e015c6dd84591b4d373e70d82052afe3d64737957f1c36373c11c8eca9b9f55fc6e78f2b1e3a3c3c77b88310f9a3afc7374f1d9e3a3cc622c80569e5739bcabf85851eb13b2e76f8eca9def39bc017805708823bda78ed57f1c0d3bde78e83b89d7f00bc0f14e6f9bc63afc73780571dee3caa737cde31cde015c795c4591cd53c8e2cb85be9cdf55fc73f857d00ae110470d955f040a36fc1dc88291142080c7378e670d9654b278ed57f1c36557c20083f51e553c6615982bd1c55397e3848e5e9dfb0794a3a83b880af386c10380569def00dc0188dae9de3040c1c983952a9e0a4c3328f4c9ddf20cc774c827077536fe1f984011b7d3b7e1c98395072e3b66117955b0459015eab280571da33b442bf857d1cd53b46787858b1cfd015eab280571c353afe1028e1a9ceb040408f4e398d8207226e2c0332a0917e62b6869680af38e402b82952b5a37142fc8e7f054e3b7a2fcc2952b5a557c7318e6f1d0a399432885f89cc70a54ad682a70566080c7684dc59cd60a9c76a40579c72557c02b8f031e1e39ac2cb82051b760fec01781e50f8a22842e086c104063ba2652d4b10b79015e71c955f00ae19447778e631cde3cc465284012b4e561478e87cb088a20bc46c4ca5aabe3cc46528ebf1b8a1794ac48ec69cc73bbc7318e85006e56546ea82091de2079436087c5114254b2731ceef0ca23bf42fcc2051b5e165c0e983a32b4639d4ac48e630bca566c3dd40579c72015c73f8f59006e07943e5882f1ea20ef202bc3a32abe015c7378ed91e62073401b954f1e46193c0f287c30f961f2441788b311d20ef433d95af0bf21f0202bc3f32ad2015c7428e79806e3bda02bd54f07e6165c1d18393072a0e5c77e8e790c9e015c10085670ad20a4c01182351c2a398c01a81d10bca4e9c1dd405787e60e8c1c98395072e010400e801f00ae0a4c6d7856d11d208d44138e6303a23d0277ec03707e63bde21281e49c73557c1c983951c723bf4acc9567052a55a477b801f00ae0a4c3328f191e6a376474480312b22079277bd567052a55a4aaf95a51e0639ac77b8e3303c200cc3e58797040a36ecad8c04900e156961c98395072e08042b4829301fe0a54ad293b51c29569601b8425111d55a6aaf8ed51db2399401b95b1111d559eaaf8393072e5694ad595ad1cca3b8c01b95690ace56c40f182392acd56c6ac88db7840a36daab4c03707260e541cb8201003a015c6db959103c608e4ab455ad87260e541cb828d051615a400f8200ab570e4c1ca8f191d6e3b52ad2c393072a3b6475b8f349def0e4c1ca8f191cd63c5476a823d0cca0a341648ef6ab33557cacc8f0307f656a2accd55f1e770fcc20095aa9dfb0e4c1ca8f0f1cfe3d7c7ac8edf006e19941468293052a0b2407f8e4f1dfa08f49c181e69c7338e47878eef9cfe3d641028dcf2abe3cac1fa80372b323cec22288d910621f3410181e505323bbaaccd5891d9608e4aaf8f2b07ea00dc0f187cb105e23647a8c4491ea138e671c95992b4a56a61028dbaab4b56941028dd4ab4b3294ad28dc5840a3712ad2d589006e557c1028dbf1b6a0fccad24ebf806e0e8cad781d307261efc3e6888f03c60a6411c95a927363afc1048db4994b)))) (q (q (ReplayFast.packedGroup 6 0x35c79c4ee184a60802766c4f71bdd3a0e45085ba9ca714e429e94b09c1720cc42e84b30962154c20d83d093df01442cd83d4809b01343bf40099ca600247898f5513de3d2c7058f3f09ee3d7422285e3006a040c1de882710624c0c42e87af084e37bc08d811f01263b840b3816d052a3b3417e8efe93df3d747058f3f00123c4c222853b0a720ec49b88ee11ca600d40808e8307791d2e02c9374801300247a595211ec63d747058f3f13de1d2c3a185370ea214e436c8f550e4213dc3848d9909d636521e7c5e3088e13dc20f40099eba54847b185810756382c79f85e3074e27bc0d7853b034214e49b88ee11ca6074c328810105523d540a0844711e2541446188c91e5e4c0c3e087ad079e002408f55058a7614f4a8247878f0e20b2638cc7315d2144c638552193de06bc29d81a10a7a130c7a5814109a23cbca82c059080e0f9aa6ac4112a9152d62b684c09d0720c43d7811f054a3a0a705c5390a7a382ca58c45526d5525629c853d291f028c2f8843ea8ef19941485431803a02ca9c1c4671f331cbc2a24dd386660e0208cd53102311e2e29d85391e750bf6199837e850b00dc3c541fd85fa0bfc14281fd0ae9363606694b493df06bc0d089ef02852aae349872093df27bc7cc84411ba618d47ae8f551c16116422a8f131e7e160c2f18aab077a209c418882b26061ebc456860b0a22147c213800f0236394a555c0371d0527be7cc93830a6e14ec5558f5d0a7236144f784411eaa382c22c84551e263cfc27b8f4b26e23b846c68e53006a04046f183bc9b1b14f429b853b1afe031c29c8d8506061d2c3a181b30a3203946c6879f0e4e207c1a683991a19502e279886b10514e0e7cc84931ba53e669c18f98a74f033431094d4a70703dc7054f99a62a14f429b8089093d374e29b853d1ba63e642515315835e06840a04f999ba606bc29b81a10a7a127404281409ebf1db430e81b91e9b3d441d04eaf8ed64f549f9863e913b1bbc44e94729ba711047ae8e0b01ee116478985830a7a14dc25283ef0112080c6e98e831d5e00bc46c804726de3d327acc76d07353d46a05881e9e9b14dc29e807100d60fbc7a3c0df09493d06a4787149e770ec49b84f35857a07926fbcdf701ae379278cc05907cd3c563ba93d094bf14840d9875f06da51dc52f4f0f8e0205941a44f0b8ec61b9ca4a4ef78bc623be2c188ee9de7018ca184ef18eee1b82371c7730dc53b8e18b82fe9dbb320c2df4ed587fa15f46ea4ed18af65542765c05103e13b26406832e9d8f3b1c15382a91f013b1e7c282bd1f313b0e2d083e89d7f15b41194ebb86664e6a432c85d0f4d1fbe43287ee9d1312cc00683d69d0b1bd42824e7f8afe078a73dc6750bfe16ea21ec5f10879399ea5881e284ff399c13f4e6b8b32011c0f84e698b2e0fec02483d49cab1664a574e3385d60a3a710c55f0aba11a41f4801d087537ae0178f729bbb4fac9934dc98282084c0a14da78ede15123a2c58b006e07920cfc7451b4e162c01b819f1b9237ac6ee8e1582020a94a924dc98e8a369c0cf95431cd6372472a82a51dc537262c580371b924c9c41887cd1c2a388411c8e1a9c2b0a947348eba9b93372471982a51c2939ae2c5803703ca1f2c3d6882f264e372408f81011d763b8c734c2391c2938ce11c84491d91369e3a2819f1daa38cc01982a50202369ca924e678fda1f0a732d43b0f1b1e3440c4e63836a297a717c0f7017137be0838dee9c37162c01b81e29c2b162c01b8edd08921e2e3c593269bdf196c25a4db7888a178c3094daf86aa2dd246ac82311a91d160cf8e651cd636dc73387451c2a39a415081011cd6083c1068ed11cfe37bc6d748af916622ba3f8c27f0fe21efa703c769074137661b68b9e8e8b067c7328e6b1b6e399c70a8745006a04041c9837f1bb2059c6f1c8310f5e046a6ecce7b1d0a36ee22483bc8e8b0e4c14a82cb1c2a3a2408080350ca236ec46487ad0242059c3a283849b7739ec4788e848e8b1d343a287209b6f36ec6db4dcf89ee12d26dbce151cca040401a829b023e1eac41693272b3a3a126dac6930709067e1c98395033e37647358de31b6e0a547038e890cca0b2470a82931b9e00640118e151cd236d422093349b6b00d499388310f5e36d26dbd54f07260e546db4e118812177a6fed2e703e137be20093b49bb3067c7358dbb8b063a126dac12102da39ea0cfc19f0b16369e2c28f14833f553c6da8dbb006e369c0cf8dfd1bba040c7038dd91c21067eaa7819f1c5e3d1c6f780371c3537beaa78f47020600dc7af8dd99bde3764a924e4f8032008c05b4e498bca183a717c037041e38bc15e81e50f961eb441793151c56059c0914e43803a02da717c0371b9e37640f287cb0f5a20bc090932702ce38ae22080b89bdb006401180b49bb30e4c1ca829505620a343328ef291df4c9c990860e833f393c0cf820f1c55067eaa78e43006e376471782ab03ca1f24459819f1cb6193c4778e54833f38bc1558393072a19941498023003200dc0f28ded033e110405a419f833e069c0be4ded8f9620bc9934dd987260e546ec866505920a326ecc303006e396c78c81e50f9620bc9938dc99caa11247244da79b4e03dc6ee4da79bda36ec6da8da71c0e015c01b80df056207943e587971cc620bc3d68dc9264d373e07f8ef09b931104158803701e2) (q (ReplayFast.packedGroup 6 0x3c860da943a82ff070c0bf4f07838e4d8a46bc1d111ad22ee0e688ba9dff00dc1dc4eed9dda3bfc4d2835312613bfe1aa836d12413bb64ca89b906c2248a76dc1d903ae3ae61c0838902b20d2a75ac57d1e7d08862f282209d53161caa04ea78d6a5172751c59d0b3e1d6274fc58f2a953a762c792fe9d331a7c1734e978a8a52142334e95896e3a3e0ad85089ce70ac415a8fa89cc301841f34e5d8346066c0bd4e598b4a0fa2729c05d0361118e06384629c9b0e649b488de9c8f16640f84e3d9c7a0a9c15291329c7b43fc15e923e9c4f389c92682bd2201389e15382a52289388eab7806a9c3f52dc1484e199c321124222928c9c334a0c2239280858309b41604e0d8c3a031c410881f0f42205c45c945b01cd37de314857498ef06dc3b78c7691db1dbc4764de58c021d7c31e4de1818e18742334dcf813208ca6e1c7410e921c826d9c7710db136b628793d49b4b1a3c36f4d458c3a3aba3c5c14f0f1523a60dd94f68f1706dc0b9474b836a528a3a1c1b5018e511ca51455587e64f322a8c555262909ce139806c8a73144c6b145378206373a22fc2c7051d10fe33184c0808301041029314835f040ca9941a98cca1a5a08cc0330231068615881e4808306bc0d0855100823a7422f8140808316c40d48ea90e9610fc1fb857d077620c43d788271066154402085370a7614e43a18d3f1a820f5c289800d02351d0e21f83f70afa14ec29c84d11d4e0ec49b88e9502021e2c9da45519bca14e42a8853b07624dc474a843f07ee1d0c74e857d0b621d2c1dd882d116606a4ab18eb90cc6130408083cb082e008c00c88310f5e03cc706811a8f170a94730475180460064059474b806e39822a8c7431d3a15f421f83f700823a9c268855110be218c41a882d07ae155e00083ba8aa33a9c3a18e9d0aae3a8c2a884451d69154621f874309a23a742be85571d460fdc02083b5104e20cc98183d70aa2002c21384f71d511d0e20893148aaf394c6f2445f88be3a8caa78de488bf10fc1fb8da51d52117c75c85571bc9117e1fb87430ea216c433886bf0db2117a2abd54f1d4614ec29c8ea90822130c75384d109ee34fa2aac1af034215061068142887f4c5421f8e188a7b560c0f2443f881610fa296c0331e6901062d885950b32165c0208db30e9606a42cc8597008236cc7138e9f0a5a0ac41048de0808316642cb80411c46389c2d8852d054a06a2020c067035e06840a38e270b2e166472380411c7a3bfa020ce471c4e199402082b70a5901062cc85971c8e37dc6d685990b2e1e2c70f8103005a389c14a85550aae165429d853d01ae4dd46e18e990082007c3c887990efe0a44418833311d23a3c2a080932a9e3512723c5b10351388e29d853d1c4538f615e852c9c6f1a241c44e279c6e389c71e852c8f531e4c3d44e3d8b32165c6d984030a9216c401781e50f961eb43cb8071001a391a713ce270b2e166471e4e4783523906019811e9c7b54141048e9e9c6f15042a4953f0a5938c604481469c4f06bc0d081429c473b6c06b8e949c3f14ec29e8ea701ae3c9a70cc2051d3d370e29d853d07ca4dd41f7804100e136ce29d853d1b86035c6d94df784063a7a6f0c53b0a7a3bb406b8e969b5b14ec29e8df69b474b9c3c84ccf808e170439581f08a5b14ec29e8e728a570264118443f8a7614f478c42738f3220f20d4ce591bc2551c00482731c32073429581a91cba54b40048f210afe0e9c3dd882f112622846f080f7087e38dc01b8445077110fe0048e190afe3c846f085370a7a116425186bf0c6a16ea0d4ce191bc2002413981a90d2a10fc71b803d2a9e3934720844708b2130c72384f71c7910fe139857f0a7214f401b8f2f0f9620bc1dc8441088a4dac72041a98a56002470c857f039a3c846f081a90abe164471b83a3006e10fc72084450772209c41892e70f821f342968e231cfe08f471888591c3e079404c82330462091c1998e2704e207ba296c57f263510fe29c853d013610fa295c5e30bca3904a4a8e2284e736b47838e368353002470c8de10a7614e4a988e4707624dc433184c30982389c71b8019004603dc2bf8e4d08920ed441381cd1e420e8c3e088310f9a196432a8829114220b443f80371b4614ec0d081a90a5a02cc0b3817d2aa207942df939504e60a6431b86390c021ae444b852b0d2e2064275837b2696333aaa8c57f2a2954c66f095311c6e00f4726954f1c82111c27b84591c7b14ec29c83c91ac613442028e3caa9f14e429e845726d5551e7298e40aa87026499a553189520ecc263552d8a7614e432786511c8e3cec713537983764de2a92c1d10af25602a90c28f069552c607b92f09ec7041c32d87f08beb17d42dd4f5d87fa3232641cc83077119e632786789b5b36b41f98e3c9eab09a4101825e9e97320c1dd4e839d0620a279fc40111b13ce615981c8915722ac2df4f2f852a223a739c5990b2e398406b8e72895b1dfc25687c09b5b14ec29e83ef08020f9c02c8dac9e4314ec29e85990b2e387c06b8e3c9e272cf42898d749e0f100c1fb8dad2a0a38f2744cb2f0a26354a6a2c53b0a7a16642cb8ea301ae3c822a8c5590aa23a222a0c53b0a7a16642cb8e9d01ae3c1a230c4fb09f24dca22fc5370a7614b429c853d1a76354c6a68d4508c2117c2a1854109f613e426a84d326e53bfe29d853d1d72) (ReplayFast.packedGroup 6 0x86440887e71b1958e61a98369172d58de1ae8cca8177006c01280baac6b08646c656338b7218faaf6c14d2bd958c6496851313ed58be3b683a0aa2b162ca8a562d86d20e629f9d3f30c752e661fa90a696172e645858351159d56ae34586daa9671664a59544da7f6506a5ccc36906a62e620fec3132b5607f25a4c76d0c792c06580944d169158aeb15835506da2c2ab15cce506a62d5a673c6e7029e146427f47558e9205743aa834a961b339c1aa836d1619339e5ae835319cd584e3a79612ac53208c1ce55a589725692b13c51b0a893b260d181ab014a4b7240acec91d3120061c6869f060e09b44608801102a589674c818d831a0cbab11c15b285550160dd9404ac43148454d54058a3a5012b0fc05103e53b2676487f8ac3b0d641ad8b20ac371ebc45447578ed21d5a614c0c7018a30a23fec7e70ff9571e01c80b4ab1b571c6825445ab1a51149e055db98ba0c1c656496592ca576ab0cc51116314f7e8839223054a45d29edc08926992ffe3b793da97df4f7c2a24a6986160c245f74a63860a2ffa525ca4b14c62a02525ca6906160c245254a6994d20722ab1c0512ac5585e3b08e96ac2b0f8c032561388de515ab08d0ab098d583e00d80250169556600a9558a88b1d243a09444aacf0fcc79147578eba34723aac7570eaa042cab35245a27a46c41529244ac1b4c54410560b963633441b08d1cac13144c67e56078cca0a3ab02c7670ed2346268ac5131a2937162c28dc4969b14742878b4cac0731b4633851118c95806b0083fd08063f92b00d28507fe3fbaaffc3731a4557f62d283e4abf72c842898d16abf30d3c1b28367161d32de1858cb6abef1da43b68d56982b13bc2758c14abeb13a45a455f389de57c62758cecabdf13a468855ed90160caaaf5c5210a3235b23e8c1b506ca0e743e8816eabd30d941b38b5cabcf06d41b2897f07392d6e1b2836716b5579604b80950361578e01e80b2866b043c19a828aabc317ac11855df84da5132aeec0a10361576e96e934c9b1f576c6c784e91aad576e27784eb1a85576604495c0abaf06fc18e93b102fa01f403b815502ae00a4aeac1d90599574e1d883ab0989574600b8230a71f4e3c34b55cf83ae07644d891ab1329573600e83e8ab97049418055c98bd608baae3c51919f95716300860318f124fe152924a850f0ddc14393f6927b24fc49e8574ab8700841f455c1863a0512982c083025e0c5c98255bf838e1d049a1439d836a0d941ce55bd818a2da22b4c5690ada18caaddd5bb157a0d4c5b955bb86ca0d3c56055b98d2e4b3aadbd51d103156bead78300ab6b068c97e4f6383a63d8aad9c3bf099956be0d1834aab5b05641bb8281068d56ae0ea81d905f537de3168df6ab532b441b68beaab4b56942ba55a786e62b0a25ec4bd1d1d568e19195a2ab4b0ec41d684deab471d043a785dd0dc125464a789510ae9252e4a4894b0ae95676ace8be509d22f5aacec4ef09da2f4aacdd19f07ea466225cc4b92721566606e81b0ab2f06dc50653db837a0d949ed5283a506215642a928cab2b040c08c558f86da2b3aac6c6911b855626199822e913b14c444e54858046007c06e50cb82760c0244ec38f1139389e71390cb2b0a46e2139c04904e654d2763cec72909561615482bd22dd502628e9408ab03068c18047838f261e0aa04c1b706ba50229edc51d27b555fe3b793daa197389c8684e3d9c7a432aab7c40107f6464aab5c037264d01be024806f1e4555a634a8592aacf043c0d85565a10e41ec222907e8e171c3c3859278aac7166c1ec555f888a0ef2235c45508d5556e09d82feaaab3ffc7658fb09bfb37f43e1521ba442485c1f9921aaaa342e485183f32151553e80392ab07ea4aca765c59b1d95552e40b8466a8df043ca375547836a0db446e487590ea206aa54cf93054a3f3a9ffc14f27fe52a213fc65104fd3eb61528fac9d8f3b1c7ca82a51fa1468e8d18f90aa7f0ccc16855318066078aa96c4b72a05468e1528fcca0eb0a9c83a516986660e12531ca63060e293a865d1a321960aa48b45467812e519aa82c6011a0953ee30086031a61359e6bc84eb1acd46ae0b2834a9d873b0c8d5919b088646caa67d36f00e952ee9e880b8a947166473594958e5616faa42cec71f5151be19a8290a88f12dc2625431802a50c25c8d44717220c145d7546782ea02caa2ec09702ea02eaa2dc02d1f3d516647891b0a88f0c1c1858b86a8772e142ff8b78a5470fec20092a280df4e8c03751a783ea0bfa8cac1f51dc53b0e7619197088e4652761c4450892469a206c40d00b23b0a9fbc159068d2e7e9fb8367069e2e7a9fbcb9306b62ec2847d08f088a422a9ecd033088a40da9dac099016d4e565e58b9706aa2e8a9bac2ed02160a3a235c46b26b54dc602c83e89dbb3b741dc4e23805e388a7b1c3a91ec53d762be8f5c9e63161479843af8bd20eba726c1b91c993bde2228ef682231444088530980664c226e2c2b11b894dae38094cea68b066c9a2536386be4fda9a5c1b928b11f3e15487ce8f17144c3c5531b81e2530a0d0c033034115562be85548dc70e4c3714ed58b323b526dbc5831b6d4c561c8956aa51b0334a5d528382a651ba940c1b9293543fe1ba94669e7f06ec9ec4eff8b163bfa79ac36928413cbe0178e7e9dc704bc7714deb806e37aa793c36129f5))) (q (ReplayFast.packedGroup 6 0x23743cd87fb05ca3a642cc8191024a064c09388010c6e589453f8d1904ce039453e4a7f838e4d0c0a0877b00ce020c0738a7eac4b147c277811b2c3616fa0c2c30704da06123fbc7f710165892346c15b038605f2340c68d0d0215d2b72c3970c5e1d62b6bc6632721058e0b196d6ad8300e4b6056e382624d32b70c8e50e255b7e37c85750866142ab6ec1650e020d1a472c8e510464b5ab6dc6a9267d5b6646a86ccadaf057c01456d586420512b69c77106421b72217c42f0a0914360b2850c8df31be437e8574ada312dc6b656c38a6a14c4b614525908a21fc29256cf8f9a21c26afc4b71abd179e29a85310126179c2144d858a6a14c4299852f1b0a0f6c6c056cd84ce02e243dc3771e1d148eb5d887b0a451de63bc9694ad97026c9915317a62e10a2b64c09b016d5b1e0b380b8ad8b0af4aba56c3906e20cc42188270842000c1dc45238a6214bc29156c1813600a2291c7090a455afe299852f09e65ae442e8868ad7b21b441c56bb8a6a14c42f1841e9d6314d42998eb0a7d721b427943b7806a0edc9f596b98a6214cc08184b090f74c0c43d56b7906654d2b5ac04907a5023e3eb808f044605443bf427d8cb609f2a9cc6cb2a71109e2f18426aaff1de49d95545819a5512343c1bd2afd19fe33f86871bed5ace1ca86ab0eb110f6051843cad63018cb5856af86fa1ca22e3c5cf0b8e15d2acdc01b004a02da966d2cd0401484e909921507f63ee2ab7d6af2ade566ab58c5ad07d15abe7d28f9f07e63e82b56ce2707ee38f2b55c6b109c952b619d94acad5352dc1465139a27e44b422191388cd719ac333875889cf1ab43ac866b09cd5a9e330865f0eb15a960d9837502e55a8e37b834aad4306e4b4fc36b25ad5a760d9936cad3706e41a892d6a7db03349f646a58d4e1a942ba53538eda20949aa9352ad331cd438954fd837253f2b4bc31b28815a5635486d88baf175c77854fda9fa039ab49c6ab2329174613782e68b9317242e856918e8e290a2e8c5d117855a3e3b88720ad1b4034154902cad17136c03083ea80eb1aa4272407380ea0004039568986ee5392b43c3e52bfa5a162d48758ad073a8c2ef5677aa3659dab40d38d02f559fe3778aa0acfb075412f567ba736097a557c203155d0eb61d681c32cf510fe266843f098d4b5618b92d4acf705ec72e8541271959e60dc92d6acef33dc1a78cdeac6706e43b69632aceb06e4b19ce0d25ad1f8e30f82510fc6574e3b29632ab870864a2855458c4252e49d38250a9b314d41c886212a8a0942a1ed4fd01c913160dc943d01c10eb605580b1091e070c9a18f150e7a1de423b848908b21154a1c84c5075a3b6c96e854129b13b6e2b595c2898b1d0405780ab0162131418e814303560ec496e81d703aa097c13444c58e7e515c76d84c48ae3158c5bb8ba106ce2efa2b1c563189a0dac636456386c60dc467b44c58ac615c42b280270ae6130434b84c48ae302ac05892dd0281158e2b185710d2e574a76dc73d015602c42a081a302fa3b6c96e83b18762131ab39c61d2cb959b6a1e80e8acab187409154d9a7ae39840a04daf8cca0a4a5b9c23b231920565b98daf170910de0d9837527fd061e2f68436830b061c0c28814831b207440c87fb1016063417352098d121ca2020c6f5008229ea558d31921564c32557c205027d010637a8041146129be349872894871a246d9474b8b9e171c5e140418dea290c02086f50dca1bdc5378aa1155e19143a54aa186a208643b6861f1542093c0c4818f29b12a863f29367101a2064198818528351d2e38e86f50dee29bc1a882190dca482454c8ab115423634a2887e90fca4d9c3db87df101a2064b2a874b065a0cc450b818506fa0e6411f829914b15956223824295631bd43a3847f09062a2c55684ef1b662ac2a28cd8d29724e9e40b87e880831bcc37b822f0dea290c53783510432483c13492090082482a904c48f08f22ab455093a729a5010654c844724124d4482f400980820022091c76d28a20e6a08ec123000a0472b15c3ad2cd9582eb15960aac0b2c6c68e85191a2555060169540aab7162cb2a47578ece1d5aa71c7652c0951b6310946c9d5300c475444bd8df212f2143c6fb050d12e635684b8a9a31ad4aad446b8bd211aa3f8c6fd29c512b61bd94d088c314c423043a9875212b23eac3ad0fa9074e0e987f0ace31a4c16a4e5988de3962b37cd511a96144c596566d8b4a15d2789cf131add59aeb329096a0c3418411c9032accb599cb3256698bd210dab1ccba32c722b1ab33c23b047a40aab32d0310472417ab31c0591cb118ce2ce8632acc30f6c753565f834614229fad3270a4621f643e882a9dfb162c01b8efc8c7b1dac9fa863cacb35964b175641974223b45dc4b0b96165902b2ed6592835596e7ba83f31ef559669fd8b48aafb024cabe44258b1600dc21256578afe4b1ab2ac5830afa46dab29c57f0b0a162c95556518c9e19eab27c83f084558ee1a9963a9ed73dac11c8f68a42f466c90b8237250d533e46c8031299d4136024804720994796024804723c959360198f8aac9716140f25641ac822c6ab24cfb504723e6ab23d1fb047245dab22d63d16222e841ae8cc89ea31db47a89420ac874d9c6c6564199a20d745d5563f9aae0c2465a563dac7a0da41a98b94ac7b2b141a88b06ac77053473147e7a9ba) (q (ReplayFast.packedGroup 6 0x51cc4ab90cb12c613a44ae83bf087d5ec6499895b015e23fc4b787632d4220843d097b112d253d44b097b388f209a2bd8d7af2f4e24cc4ad848f08ee25ac4b086012ce55ebe4ad81bd036a25a41d6891ca7ff25bc4b3893327fe18044b5896712b65e9c24789690a2251f29ffc95b0ec65e9c9ff891d015e3c2c28889692f5b123c13457a9af4e24cc4ad81d72cd65eb4bd48268af5b5e9c0eb893301ee59aabd5c0f701655ea647f959b091e25a4a6988210f4253d423c8960af4f24cc4ad835106d60d8c4ac896f2f2a2552bd2c48b12b95e8e4ad81d506160c14bd0c96d2d2e255abcfc5190e295e7628e947caf371d7c3008712af33076487d82a721895e5e13687338e660b9aa88c75f2a215dc60b29770af2b07640eb837927855e4ea3e8968af2318ac12f578f8ed253f2bc6c1c302f51c6e0ac838103011c6638d872d0e3120460a986ef0662090c3f088108b930eac34487470b9236cabc5c34706865e262f7852aaf0f355459585191a915e167799711ae225102bc1c37b02f95e062cc857f0b81378e01a8de2aeff1d3c3a086d8aefb1a9c2d7577b806a040c6f1cde307755de663388ed18993d063b18f4107355dde1b38b3eaeeb0eac37d86ff0b8d5dce0db81b5036629f2bb8c1d903ae1c041a5576f896e5beabb6c1b50366241a5f7c1b70a3a2fbabb5c1ab02853d363b68f4caed35da47f283fb25095da61fa83f31fdd3836706962ea94f0deca53576787f64972bb2cfd707e63f7abb1c3f5080249a2b24d6491fc15a6630f969916915d861088da4ab571dc4ad5575f9ed63df2412c82528e2237a402c8050f8948662009218aebb1ddc1344e658716053c73247258dee0de4392575b8d560bfa3dec0c50f7a5a92acfc0312b3d01b6024806caeb3053c28b975786d2398a3c1c78300e15d563d08824aea72174a93532b86f61dcca5343b186ee4caa1d5c3ab07615d462ec8214ae9f0db4b73574d837e05e4ba5c1a302855d261918a7eae8f1d8ca7e5745879a51b2ba1c76d0c7d5d063d9881b29a54cee20d933a8e2b1b9c3b187149bbb00dc2c584431bba3b3217dc6ab05f502360ac8342809b0234026573f8026212421442858b160a12989d3130a095cf601785851dbe078ab9dc5e3088a183ab9cc7a125015ba614082fb05f21d1cb744dfd8d5637f2b9bc0df04d15cd63a3873d0db9587e2cd961ea507143c941573383760392a30c1bb246751842a250fda1fa48cab98c1bb0c795cbe3da878aaa231804a88572da36a0a949244f998ef64f42427c84b109e214c4458f9908c95cae06387a101c95ca609884e0ae4f1e840715725a9ea51c46c647d981b61f62b91c26304615c860aa817cae3f0c6c61e571d8bfe18f2a9fd53f05a95c6e0df94e6a7b34f6481f551f8262547ab8cd121231e0af494f5717ae2e0ae49195717ae2e435415190c2ae2f0a8415d9172ae2b120c9b8571385fe5c462d486b51d554f8e28f81b727c55c3e2d486a91d5538862298e20ae1b189cb315599abca5662ad0c58b2b415c2e3b886e08bf3157c2fc570982264c32b83c2b11cf1594e3a787410dc1556eb29955b233615e48cc55a1806e5682b82d0d1054245bab81ccff09d633eab80c57d0b323b72b7fc58307695bf68be86bf230139e62c58e78adf704c435484e295eb053c57a56f9836e144c2a253eb8c06147431e5383818e4e0a865c6b5219537562cc8dd49cf716b41019319040139862348e60893f127c133849c8beb11a4b5845f1814617c411844b3a7d620e204fc09f08da10e2008c4d10b2e0e9435f864f0966004400683d7107220cc41a88b3113e224c2fa86749c43388423483c9002a005cabd83e88967193c2cb858109a21afc259885f10ba22844618e7aadef11a41f456f58f5a0472b79c45d1cd143f615382b9057a43f2919d6f3054a0adc91956f3a2460a7c88256f1836a5bc4b174e31838e04bc18b8e30ad2f1aacb4b56f190421e840dc8498acdb06e41b4966caddf505407156ed86a650820b9c14d06c205ca9ffc51927fd2bd60db851326ee2bd427f5387a70e1a5ab0ec6890e4157e631a96ed0c1954f6a9e95f92c3a2c12b76c703070152f613692228a7714eca5e56eb8a364f8a6fcd4b7052512fe3af8df882bf057c25f8506838313741f641898c062d22074c1c102f9038e071818901d15ba60d18346adcf1d8c0a785191cc55b4e0639516a807031ca018de0a7e71f7c3f247338e660cba1add3f327a905461ad8150ad334d7494655dd845a0274aee567d8d161b7a4d5c9ab135200a2b12c20529a109f6083827caa6b15fc0f045d38b96174c2ba4ce3a07e08dc8344b9799c62f2c1aa8b9699c70dac1a88ce2a147162c2bf92649e4f53ac5f486091b413a7e2ae83ea9c03075cb3e4dfd8bb21ddc18c86e085070a0c17c4b8ba74205e253fc0890289237683090a2919f11a4206480197162e8c1848bc88fef16642df47f38d165b4a309c5e50c250cb62298e9e85cb1344a9a42c188b2543215fc5891c025942091c7630c025a6409141938c9e12d20c6c457007a02d20c2cdfd03c50546183826d0d3e1ba43ae86730fee1fcc46788db05820afc36687130af206144078f27065e0cb40a882390066078c3e587ad0235061633986e90eba09b418387f711b61c4c38a869f119e1b342bc87f305820afc019818d030a) (ReplayFast.packedGroup 6 0x1d0c4cf89b306a2252243ec21304c221f24bac13100e925ae34486de92b71dac30e906492b3434c14d917092af134c4874955877e116a43ec9f7037a0e2c4aa876b042623fc2468263094a0fbc251802503ae006c4ab890d11fa18744ac890506a251f4a69965d1032207c30085fd1172246431f895b122221f405996652bb20dfa43ec44103ae059ca48845508a64184294887d0769256e2d8852f0dde225c34c86bb1486245a4acc21303b23daa4abc21311fe07644ac894312ae51f44ad860113d225acbb884ad13c6144c493496b842623fc4a1860113d2255ca69881f11722064405881d0ff61daca4580bf031e064470086170e821d246e1863f0e4e16c4044821311fe26640ea821506060b2c4ba837f25aa5e5c4c6495b842625644ad895791fe0d343a1895692b325ac30e80c7037a1dac10996d301ca0d343cf87a10e86207c45e893927a618fc4ac834f06061b2c2d88953126a253ca6395aa92d7084cb69834d06a20dac1b1896b0e8626944b893738d265aba4fbc955042623fc2468263094612944fb8906a15f4efc4c449f78426022447f89ad0c3a1dac0ea89f7042a16c4832c63f117a1e84a7a49f78426022447f89ad041e0efc20b83cb13cf37844c5c85b0f4653d24aac21304c6245410989e704c612340ec89b512aa5dc43a189f7069a51f44c58511095a280a4aac9b50ede031c4aa948a9ed75dc43a18911069a51f4289851111f612b448c4f0b86260be24f3c8ff04c6279a776c32905be0b849b94e0dad460dfa62dc7632d412e0e06394fc969326d43b78a03134224b428f963a931758c44fe493d86aa24e2246c48d092224f24b7c96f125a280cb7389f692df1db44b7893113f6053c731496f8c02246cb738946927b12341d6893c92db06e43b68e0c92d70d343a189691276248c1ae899492d325a448d8353127125a61a883691241259e0eb975e92c306e4b17493d891a084c244848f1279257e3a48726927b006c01280b311fe15cc0ec85650ade07542b581d72766151c3ad873d0e82097c0d2834b070a3bb4b3588fd1286253449d96751279257649d89b906be26524abc94306a226624aac94d136a0d444d0474383b2075c1a18345034a1d24700448d842612341318742917f06e4b39474384c215bc47f80250876566c45f874312aa3c544ae895f12ae246a4afc8ff0366255c4a189470c3a031c20d8b8292bb23f44abc60311fe075c8579069207e08dc4ab841b121a26b44adc1b912be545a4abd03f03ae41a411b88ff13c62444b6989b092ab1dd437a909d0a0a130c39047438eea15bc012843b03b2075c48a89e727a2501c496819928025a8c4da89f71342145c3a148bf91fe255c47f81d712aa22fc4ae90af20d240fc11b895b13d25b4c4dc495b91fe25844d6861d018e256ca0e892292c353140dc895f817e597430b8e0092b7106cb69895b136125764868907123218741b5945326fa23ec488895ba8721cf49d948bf92aa23fc47e894312a6031c3af8d9d117a22fc40b88232866106c4a39771127224ec4acc3552cf1255e48a89e7136a253450180c72989255630185ff12a5123610982610426123413188ff094112364858213091a583c4aa89570eda26a24abc925042623fc4eb861d018e075c4a0969d2cce545c4d4448d91fe12344aac49513b923fe06d86311c01123647f8955091a38024aac1d903aa06ac18089338e7e4eca47fc9d70c3a14d40e1890b03b207540eb898b091a097c0d293431e2a53fc3ad873d13c2277c4d4834b0d3e06e418483a12b6e265a246c74127a1084e109848d2aad084e109848d04d223fc4b4895f0ade1594012801b090a125c21d891d8792427247fc95b0426257cbd497a703b20754bce94d3123a2074a3e87fb0a36143c4b7896706fa12b496d895512b2258cbd184eb2bbe5e82246c21312be5e9c4ad848d11fe25a4a3e851d0a1e2474b11896691ff24cc109895f091a1594012856f03ae006c24a8645090625741e48edb087623749ec9551088a08e4832448d84265e9c4ad959b093625a4a3e82130176566c24d896912be00942b7851b0a1e25bc4b3848708765242109c2132f4e256c249848f08f223fc4b489610ede5232109c48d12ba084c48e8c5b1266256c0eb896b0eda3cd440f88b92e6e255c47f89610c3a2d2431f840301f63daa4abd73708f623fa246d7a712b6122c4b5848d08ea5ec447f42139e165ebcbd497a712b60df44aa97a30732206440583ad12d2084cbd281d9095a2564bd4837d12aa5e9c0ea84ef09d225b44b1969725b6255ca39896684270eb44b48f0b27fe257427484ef12c625b4b7187710d125a5435482132a015d0630e8b48a7ff12341344f0b9e16259c9ff815b18b650aa785d3ff12de316c49985650ad63c2c2888969091e53fc244896b12da25742ef86010b7242e2785c96f12b65e9cbd789331e1618044b5848f2f254ffe48e896f2f520e14bb8896712b65e9cb734c5baf5e5ea462d974127fe5dc41c257418036009462d80b32f4e256c24889692e82006c0128c5b016612444b4891d2f525e9c0ec878b12ce5dc41bf8693063a0b4262dd7a712b602bc47f8c5b12d2123c4b584772f635b4c4b04c5b92b602bc47f97a72f5e5ea4bd8837d12aa5e8c1cc8819101620843d081d9095a25640ba802703aa53d44b08c5b12ce))))) (q (q (q (ReplayFast.packedGroup 6 0x92c297839105c507ae05d8949123606dc0ec81d7011a4f0c49c814d011e0b3c0f5891b1276084ca69881926ce4fb44a1979d08f625020f5c0df0a5e07640eb808d278624e4109839104960924170893703d624ec3b794d31dda20840cb82dd2446020c1078fc5245e15fc71142e1842609240ec81d50a5e084c1c8893b29a620840cb8125062e0be2167c0bb1292246c0db81d903ae02349e18939029a023c012801b01660b3c8378213049623f4062852f07220ca4170893705c73bb43b7893a85c314bc109839103b20754865894512761dbca6989e31032259c4a742cf8036009405981d5209102ee04780bb004a006cbd5832e817707640eb808d2786084c10c892106d22652047c08f129202ec04781d903ae02349e18213059e099c49d891b129a25a4b76979d103225049b38d8d08f6250a167c1d903ae02349e182131276246c47e8969029a0314a699417103109de109814b848e09a205dc08f03b2075c04693c31271023e0ec81d7011a4f0c10980bb1242267c4ca8969011e534c40c93671b1a2664bce847b132d02ee0a580bb01ee075c1ae966a829702ec495814b06a2248a0a5c2cf03ae084c0a5892d03aa470430f88f7041a248c7db94d31542011c40c86ed0dd609dc9b380c9049d0b3e0eb915b03b247c404691f90532247c34982ce84ef075c8ad81d923e207548e081cb041e08349068fb70b3215fc01787bb11261e249768277295d052e0ec81d7011a4f0c109892312d2534c40c93671b1a0b8205dc025003602cc047892303ae0d7482f408f8036009405981d903ae02349e189692cd5023604780bb003600941a280b3011a084c0eb814b0432417a0a5c08d0176052c1718213132a24143c6c763269502ee05d8491068a1e340a582e3011e084c43e821904ce1ef243ec9210a3e267a05dc345011a023c0eb80bb2cd51ef61a2814b011a0b8c04781d7241e18045a489fc868b0d140eb808d0426023c3de82190f1a0b8c123966b241e02bc3838269091611e432284591db64834902920707e6269c9a58908868b084c04787bd043202340eb966b241e0d14acd47bd811a023c0eb887d011e084c0a5899505c61d8c04681d72cd602bc9a589048f1b052c04682e3011e1e344ca87bd0c0218244d08997091e51f44cf487dacd603dcacd47bd811a4a623c6c08d011e084c0eb821924151c5e08082a502310d160eb808f05c61824b328601015e099c4ee42e1890e249a0a5c87d03b2075c1a181592ee20b8c3c680bb029612443de851f0e2d052e0ec81d7068605643c680bb10fa0b84171876302960d143729771011a398c46d826712dd236ea4381bd092224aa43ec08f03b2075c1a18159011a009400d80b32cd51ef6494851112551c5e28c89f485c307640eb83430296056447f9771011a0b8c0478213072200940ea801b1362262449185310a320b8448380b32eda1ef482482df20dd0b860ec81d70686056449182e32ee226c428c853111fe26241a286e5011a023c0ea887d011a0b8c04781d705c2483c300826713690b86109808d05c6023c1c881d90496099c4da875f0c021c5c91882e111b51e36046808f065f075cb35408d85c6023c0ec81d706d60dd44ae808d12450b8e04781d903ae26e4171835106d22694046893085c70b8c18e808f042615cc0ec856503ae261419789a5043247c48ad826d054e264c90889e30d2d0cbe17183031372084c0ec81d70686056449881b507322064bb889fb0a6223fc4c983450dca0cbc48c8391064628143b4869f112e187c1338a0285c7023c10989b903b2075c3c68219134a5dc41a188ff02b227ec0a58993126214c40da95d5130a0c14171882107311e360ec81d503ae47048f891f905b24efc4c9432f83b21e344c9832f06260b32197c213011e075c4dc832f134a0d4410c878d1326278c8ad81d923e215cc2b28697130a0a9c908478d8426023c0eb89b9065e26941a8821903b247c40ea91c105b209b48fc831d13090cbe4dc81b90426031406f808f0722076401281d503ae006cbb8834311fe05644fd814b132602cc498853106d2412483782d905be1e341cc42fb8dca1b9c37495ce85c7084c1c881d903aa075c182922323a647e416f8249032d087e40c936710420e4406281b911be0b8c0cb408f83b224ec4a9893d043e246c04782fb059a24d217dc93b12a624f410f891b011e3c8440d88c703b207549678e010ce20becbcf8937128e4194bb88938811f3c8440d88c71032202c2b981d90aca15bc2b581d7041a083c18e8935011e24e4bb88345128e1d1c372873d0a325e7c9cc86710db2254210fc953127a24ec3b18f6b12724b54181820d041e0e6c40c880b011e0c7449a408f8dd223e4830821303b2072c0ea81d704da47c48b391c7245e0cbc7e2821f03d63cbc017808f0f854b567b5893912a624f449d81d903aa575449a8e0120ca0bec49b5065860a52f2830c317126d3dae0ec81d7011924f649d81d903ae24f41b6834302b2246a170c2e1112d38062b981d90aca0a54adc49f7863a0b324f1c1d903aa0c6417d493d927a24ea4c6c6992b95259e34e889691ff07640ea81d7068a0d0c3a3958090fb47048a6823923bd1d0eacd8966891b205ca364213891a21f44d9821304c6084c130848d10fa27f410988ff13ca1d0cb6989128e8721f42468213069a) (ReplayFast.packedGroup 6 0x2156a3e890685c70b8c3f3821f011a0d3410988fb121a244c47e81b7029a0864a288d8d08321fa43f28817262a2034a3694890dca1bbc48884d50a0a12dc48742e38fce087c10982e313ca2524495821903663634a38949a85c7084c062808d069a0b8c39989ac85c702341a6821310aa0b8c49d485584260864b9247e7843e02341a682130fce243448989070a6a18843b794d328fa208440c8817297251b420c885512321444488815b2ee2141c48284b712ae547242ac08d04260deca48890511fa504448847e7811a084c3f3885511ee28044f2837b133e252410c94511b1a10643f29491101a53744fa48f7842602341a682e290ab02341a68213135a26e41bd899512760864a288d8d08321f94a48880d29b626c23f3c8f712821f9c42a8988928302341a68941042523de046834d042623dc4a0c78d136523de109808d069a1d849a581bb135a23dc4ca9771136253dc48ec88b0f3e53d247bc91d11ee26da48ec2130c420bec3b0852f07221a7c46087eb2c6a24ea47bc3250e0602340ec8381063e23da42ac1d903aa432c4f189af09d626da3f3c7610f6b02341a6934b04251cce3b7948a843f09dc2a387e7043e02341c29771091e215210fc7e7128202341a683852ee2087c3da8943091e251c399891c928f084c06294c513d11ed610980c5124626e44d881b3029e146407287b52d49250e10980c5011a0d344fd89378ec6522a10fc08d070a5dc410980c5072215942b789471236254c4a1893b0a621b9c0a781b31e4218843b18e651032049444b8699043e07f449b499787e2429a4a0c38901192156109890b11f6243448c89110f7b21543de47e78426091cbd6959b0ade009421d89412b3615bc012843b0426091c2b2801b04d21f9c24a83c9213a2476046834d0426009c0108025003626ac485878d13c11f9e2b780250876023410980270042006c1bd9491123a26ac4eb89970fce276248ec01b0aca24724a0c565003625344a0891d892a2472764d363120939ee4b181409ca7018472944378a3210da731c76b2845388e3448771092538864da817a9c330564bc14733818e06e4a45841b01ca1cbca60879a8b4f063c0c8873282f306fc9c281788b471874301965c801307a42d385a3001138068f89167047248c26fbd1910552459a63bc3a91dd130f606c802897870c5461e4b8b86fa25f25a4c36928f92a8605380ad12c5280e25b95b5297d21d60a793e910ea551a356c1bb27c1137e26f8ea70d5a0a3a08fc001001a047a4fbc065005127ce0db93ea93db0aac0f049dd8a365c722e2d3f12ba5170e2e285490b85273e01680708b4b1694b42483b90763b2a2e9c20704bd0eae1d585d28d030eac34049c787565b024dfc3ab2dbd1be61d586f882c70eac0b149bd87562e2a4dac3ab27411d2e1d5874a8d4b0eac352467f875619fa2e3c3ab0b8d26a61d58ec883fb0eac0fe499d875651124ccc3ab2bad264e1d58df6931b0eaca854985875653824b8c3ab213d25be1d5934492d30eaca17496787564f022d5c3ab0b5525961d58bc2826f0eac09b496387564b724aec3ab25bd00a61d580288aeb0eac2ba4733903a20643fd880b0e652546b469040927b0eac98085ef0d0124d60ec81d5215d249e23c8940924324844e789c709d626fa490c92109de13a44f9492193fe13b44f6491f8472410a47fc51318ed074e080865103a523e63548ef091ef1a3c16848df83720e8246dc36d2f3d21f61af95108f7b145499d46ed8c3e5d0a2e8c34d2e2d126e0318e7a89271bd43904127824e17420e0c5a90381121e2bf81a0831b026c0c6428382660a0a197c09929590c062028e2081a70eac123821301a50b864b1896484e70fec13942cf9372146c4d4408f8b06182a046c1d704260b3c046821905c21ef4322920d2cd603dcacd848f091611e422c8edb240a481c1f98909138e5c944de408d8f7a023c180808d090e0cba046c08d011e15bc1808025087652443de82cf042625044a189472506252424d832fab360602180c7bd059e0b840468213072207640ea86ed065e531c2988153092623f406281bb10fa250c31094f50f4a1e6c092936710160c0446f934905be24da43ec4790f79124e24987bd84ee023c07b8180868b054c9bf42cf8426091c1678269011a0b3c0eb81d9278624e4170966b2b36123c4cf890504262654171c76f26950b3e04782e3015e0b840ec81d7011a4f0c16742e3842607640eb808d27860b8c4d08995132e0b840478565004a15bc00d8345133e121424b843b13320f24a488e192d3226721a2c21303b2075c04693c305c626844ca861f132e0b840de965d0c0624e2171c1d903ae02349e1899705c2023c012856f0936121c4cf843b132a52444ce850f28f90b86171834506a20d3c17089348ddb02343b99357128d0d16171893b06ae0b844b9432f891e2522171c1d903ae02349e1899505c20b8a194c60326d90b8e4b8836312710b860ec89f6859f59ac49c408f811e151c046424b8eea4d5a124c29f21b107aea69936904a102ee4ca814d1245023e05d808f03b2075c04693c312d224ea047c0bb1292246c0db81d903ae02349e18939029a023c0f581d903ae02349e1893922ce0ca410981d5229a092412582cf126e24ec2978213072207640ea876f29a6208440c8197131a225a167c2130492)) (q (ReplayFast.packedGroup 6 0x15449a347598aa21d620d8c5510361250635286dc9277154472983e8927315442f5893c8adf2d442b749358be25092498c57d077500461fb86bf0af613440088d68925f319c2758c62925b166c3e049298f8a2284791492789d60722491c02f29e64dbc490c02f1b7d24660118232922b0fdc4874913880239e2488c1e90429184e11c8612921f134448295772a4d23ee2c582b111f5243620180710f52046a485ce891a99241e023890c8b9b17342ba490589a24ce2481cb7d16fe14445c24193884e003c0c9490189de13ac6a348fd8f9a386a47dd56b28ea1d1247ad6f50f9523ae50e8a170a222862449c57d006a4c9a42ac7450b1651d4ab5484b808e273a3eec0c70c3a51aa0f5c62103d51ed6b048b128f0f2a7c2888a988e67098c56d456f8ad62cfc2888b368ad7144c28f8d7089bf03dc727444b8f2e273a010c02119390e1e00a8e42832f01240cb42fb9832146c60f42df8d124eda16ec14f0836112c425885310e6119439a8500843f146c476421d8a361a1a0e5c17725e1065e268810309e621a4419885d2af104162c384490e121e1c1de40cb85260a3c1628f0e8193137c09a84e081771afc1fe83b5105a20a445988a125e500960b287011e1e0d1c2f881830a19008657885191921006e10e808d069a084c01080bb12322404bca837d120e241447d88fd036a053400d881310424ff4a44401b8426041406480cb01760874480808d004224641be88fb2f2a24140a688fd0432241c0da8025003602cc47a834d03b2072c0eb87b72056416c0b7803302021dfc83487c32c95041610e80bb12020c7405d821d12020234010891906fa23ecbca8905029a23f417d82130432241c0da839103b207540eb81051206087c8de8ebd23de0b740cb421f84260e440ea81d7043e065c16f82db237d087e0ea81d71d1a0b64760410581760874480808d004224641be88fb2f2a24140a688fd05f6241c0da8213072207640ea90cb05f2243c0928533032d02ee10e821f017625cc3da876d0ede25e424189768177084c062808d069a009400d83872f2a0df405980bb020a522c046837d0eda1da4496892f063e1764b3e4565843203143f488210e65041604683872f2a0df4012801b016602ec082979512720534109821f048e09a4046834d0ae615942b7856b0906252c3b79405124d041604683872f2a0df4012801b016602ec42a821f020a224c3ee8820912702341a694d32836267c24189a08fbb5ce41094105843a02341c3979506fa009400d80b30176215410980c5069a0e440ec81d7043205343ee902b20b637a417d85850f6e065c0b781052a6502ee42a8213018a0e440ec81d503ae24ec05d899504320bec6f4905b2086065c16f81251e16262242ac1b90366248a1c3c021070e06e44dc43878042087c1098247011a0e1c4d2977106ee09a44fd89311372084c062808d069a21544758067112620843db878b140224263bd93b2912702341a681d52cf20e643b483032ea2281242ac9fb126202341a6879d0f661e2c2418a00870f00844a98213018a08644dc83870f361e7c9b3881f0e67093c397969a870f526c10942fb84260864046834d0fd2204c13bc24f0e6a5222013c31f1b49008610f802108fe09da010c21f004e0084012801b12520e1c13b84830c8a0bec4d589bb13b6250c27789de85f702341a68733127626cc17d878d8c1206ecb754733811a0d343c68212870f02341a6821312160e1c48a861f26fa2444bb88732870f242c10f808d069a120c489851b10a90b3ea158386843b09dc16781d903aa08741818909112624d418593bf1321224e16b83071125242618187438bb21b7a13ac51b28f90876046834d0426087447e893b018a06e4a2a8398843b09dc10f82cf0aca075c00d89292b362424106820f0e8611fc1e4955b11ba0e8c01889210426076410d821d128209d411c907484eb07640e581d5205240b481e80470b3209d24a0d041047242f2484c2cf12124222494c27708f2087a490c1d903ae416c83582a720552426484902e922f0af487d489393220c144db47898d521b7213ac2751caa09bc138937a84eb1f4c976878904ea224a486cf2f005e4cda484c2bd2f310b3e13b821f059e120c4868913122e13bc23f8908921b023410f829504ee0b3c241834d042603144a081bb128e51f4a6988210f42039c033808d08f211fc4908131269a0dfc1929771121a24a42878924928f087c4db847f09de269a4a0c4831366084c062808d069a120c4ff876929150b3e13b821f011a0d3410989e30bb2120c23c847f12820b3c4d9898f03720c141cc941529350b3e10981bb1286526c3cf868911160b3ca4b89b8928706ec10980c5011a0d340ea94d310421e840738067064608524a0d59b003615941e4808d069a075c48388fd1212244c485947d11ba11241fe90b891ef06fcba5942a90eb17fcb2c47e78a3221d20b9c1b30a4205ca171c4b709c1087e10982e3043d1cce76488fc85c718d40a5421f842623dc06282e30fce087c046834d128224343998922921b06ec046834d04262434a4d879f1116207ca5594d31372265437b95ce9283084c062808d069a267c4d9948b0eb61d8c3b48a0113fe1bdcb0e492b8f665a92486c1bb011a0d34109972f293523de17187e7043e23ec48989052ee22444289808d069a) (q (ReplayFast.packedGroup 6 0x4d609a9488a7431ac49d0558189d634aa44ac6a5112955e61c981b0a92b1a24b474b7396e608f45b98239241948067e08fa69f773eec8aa51c18b32525472a5149a29208e411e91c09e0715fc7814fc1a4023f028fcd1f922ea08e492c5577870a0e24140834a88af115c9ad556b806e5c02aabc23920cd01be2bf806e9f2f555c7cb823b1f39555e11c823d1f6d2dce5b9916080df00bc0375551859206a2671cce32cd5553e0ae8384aa830a541bf5201846e3fc22cfd61f099e0b5c2cf5149a29208ec8a651c5a40208dc92c4fbba38a08dc8ef4fa19f4208e47dd553d961e59aaa93c963028554462f7822e961f54445878b0506be2c82a91c23d20f154762c883c8a0bb421c817823920b951c6117822d0abe51c2a5ec56d0ac252f2a8bcd2b28fa33a2665d5112a79167e2cf86b6961f0d441b58b0e972f2e5c665835f1a0954461b4837506ba3352a85c22f045a159cae654fba9f633dc1af8cc88e471dcc39154fb86d60d4466f54f79e461cacb0f54f386c60dbc1b88b20a9cf0a241c054e189b2131aa60c333051a15b46e754bdaba20f22a5bc023045952be2f98574a8ab0e24a2a8384a91b02841195489897613829bfc58d0e3a264237dc34b0df64dfaa3ac09b08e52ff61848bfc899726242655471802e0f22a35c28107091b763a787410db91bfe37d86ff07554c66b849318a7c30e4c3ac934792864f823f7c7ef2a4d4b7e3a39346934f4b7c4d35455858a0d2aa29c51f2c31508e2f79422a68f17cc9a354518216254a8d5c7012355301e2748c06a88b05d44c789b9285f005405b45518aa20fb2a11c33b045d505e62b86731a35501667b8c4d0ce633d29ffc55107d54ff637a818721394fc69a38758a7d346048b282a921892e669f4965b08022e62068c247042605d405680d0a45345fc9149112a7d70c54a2f53e9a13642841fd8f728193060c06442dd8a2e0b729f3c31d1d194f8637d85748a7714ec3588574a783147c5745043a086346a8cfca67061229f24cbc99721360fdc850499787fa265a8c9d19f23260fdc8cc519f87fa0fc48cf53a187be16ba6d1cda300e1132e33584caa7331104251537f8dfe15d29bed08720fe111c841537b8d7e42129b7d019204a111480e4339867205d41c2536d8b4a0fa29abd35722563e441fa9130a6af4d5c20083f31f194d5e7c583fb22494d1e35986af0ae94d161238213072e089c19c896303613efe8038fbf04723e9299dc1630a154cde11993018ada0a4a315c247042618bc31592f38d025dfa2f6c5ed0eb148a61529228a5db15b435b52e58da21b543ac4f7588060fdc7ba52df867206c2653cca7060e33d2754d0951d52422a068c39712c60342635c06118d54b7604e80dca5ab4b5436586c3253949fe96e928507ee49fa96ec3f107fa4a2a951d54f25463fe41f98ffea43300c42be806ea427484c96e92191f754b761f983f51f7d46febb491bf24fd4b5692d86bf24ad4b3e35f8ff2a59b16bc4b25231812e02ca911c2af039104de0f48057036204dc4bb520f834a06740be50afa41642bc588520b86d60da45984de3aa82378c418800d0f32273a903cb2d06d233ca8f8c2b12a6547be01e91d988b24ed28e9c59923b146fe94584011fcd46f60df92f8a2d3496c15e91069d5310047b84ea39d521afc7518828a2b700e4a6189ad92c626b287ec4730945432e4e790d2a15f0dd467b4edd8afa3b7284fc45925fd41d615e90989e07011c2cc8f02a0df0ad48c85069931e02da832c5d90eee4e4c6fe80090401418e4da81b081d703d407581b0a0c3418481f8579207941862bf85852171417e4b287209c6f1a3c71b493992721a0282dc963264929965328a91061229ca821c30719552dc65c88b7116ea0c240e44a23944e288c1848a36a0570e248b482d09ed7058c28446f98df21412296c5890a59003e981885d084e003c2584f0b99e20c246594eed8c9e548a774d6bd09e13b6e49781c892831a044a0495392a60a3a764d035215208e48314c898e1e18425eccbd9177e13a45f3489587265dd43ac455ba156509479d41938b02178c1d384f70c9e22542ad884310c6064a497c92f09de13b4644443182c610c405240ed81da06c25dad59d177a2ed42758bb89d83147c2888b2882bb05840ae80289d7b13a46294ea39142170a635c4dd18d53a360ce93e69ccb0e5409781b0819f035406784a49cb30e5c09881bf25f204fc03e89b481a3071406881b09bef43f46fb90c69ca71a3c16a442f896e10ba721c3332155387ea5f873f268537e63ac85511cb137a60e38d718262050a631c58b2ad52d46069825e966f094c2f84a0580be016c0d84a01822619bc71949ff809227ee1fd89ce93d315ec97249e58b0e4f324f1c0a10361278634785d9063e1b7a4efc9df17762ecc2ff8bbe93bf53ec69686091ab1276e1918144887710ec21c85ed0a11276635486e093af16140f045518aa2394a2d2c5510b4924f62a8893c93771544b5449b98aa256624d6c5512e35269e2a895dc934b15446fc49a18aa25b92273c55109cd26562a88e1e93231544b41498f8aa25792335c5510cd526262a896a692f31544b4349778aa24b324b9c5512d65255e2a88ea28dc7154437149538aa252da3eac5510fa9252e2a894e6821b154408640558aa20152473c55111cd251e2a893009287) (ReplayFast.packedGroup 6 0x258c0324ca792c64eb24ebcca713ad278e04e89e293af275c0e453319d1a097a61bc3051a05275e61b830918991846308933113ad5d9605880ab12c53dcebb28f7b07fa3dcabb2c3ff080642821aad4fb17422e541aa8bbeaaf742bcabd5763aece5d8cbb256e1818a50eab5ec693266558563b4934aab7b4a8c90982392add332e66588148db70b7c36d51d38b2e474a386c2630be11c2e385927d0e1a49daa3ac7632dc1480698f95bd01cd3e5e7cb9200827311542f4935081b304e406c41e78bca079a4f7c09528e9023e04783bc81b30364b0a483b907627bab2dd6bd2cb55e1e2f8845aaecf4994bb38fd4af071794477564791be5056a0a9280a7c341ec9cad0870892420a990cba516c64a345d44187a9ca3c3c0c352d1a5a2422a938c5af27c149b6b9994f52b792e5e5cb93949dbf49c476f844924d949c69339277088649c2047d321011d47e628c8d92a38b591c9335159a38a45648fc577f8c8a08529d2d3a50b7d5dde34186910ae93b7e931844724bd2c364c780b483cf161476f81e693ef3f8c15e8f86900b02944d489f686c32c341b04311862220140f254bb8ef6099ca5d56d7acfa0a3ab15c6091021139e098853b09ce1d3cb6b962a9feb100c7fa4c6b98d611cabbac295071124f60eb893caee315741e4576da42608e4951567b8c621f6406d967aa85f18c4a17427b820209ea1f2c3eb003a0f92bb5c267286202e423c83e8a85f036c12f43e584ce0f941f58479285d5da622a80b6aea3553426456b384525acaba1c7590b4a1ada8acc23b047a4562b9fc0f723dd5cde2be858324f55cbe22c80f7094d5c762f585ef128d47168e2917e8cfb19f48435505aa0a3402b8dd67d0525548e11c90ec8cfb548c81746778cfa153433b47a98f5204729aecd9d26ba378221bc6010ebe10da9bdd37b21115c5e1b1948aa943031ca50571581325c2e12b95e0ae13207c45c96e6adeb146455656ed8c8a3bc2b75c36b28f95b961b896e51bc95b9e300863aadcb1cd4bcd5169a2d245d2b6fd67d05215b76a8181832db95a86b1783a119a7538c6cd4361ad42334c1b08d22ad7b5af467b837316215b062758ba6a9671e04a5956bd86ce0d94598567799ee33c42888ceeaa37546cb3b8c6c8a7b15fc2cc853cad67034cbc852cd9b864b32b32c589258d338eb328ce2ad5f0cec1c056a9ad52313c574836d18f1535ea6b94488fcf2bc46488c570fce3272b55c87309f937deb3e85aa8ba317446fb56a9ad5234141b98b12ad530d94bbb56a7a45e4632b50cb0d163d13f60a784fcad3b1a3c266569b82ee05d40d852df8e9e4b7a9e4c55d279159f6085967caaf34e844b2536f8c4a16ba74ac7471d2949a69ec82b126dd2dee2768b7aa44f44448be82a5244d42aea1290aa8bdb581c332810f021655e414645e98bd217b2733d7810afe399a320c37506d23172273c64109cd497692e926507e249a292ec3f707fa497280cc03720315a6628e8b30ad2b1cd4a43557baba22e829f8c4692af64dc21cac39527e151ae16a946b05a1406601990188d171a2c39446d98e8e1cf436c5619893a11ccac3c43d2dba561aaddcd7d1a060db459e522fa45e0adc14f9100a45f48bc152911e9d0715f47415571a352490415291369d073a0c1dd4de387fe378a90cc3f324313a8e1fe8ea2a8a300bcab8543b86d2522a571c19d2ed501361d2804c94871254b8a49bd811a26f237ed5c52875174e2e995ba8c2753cc521406f87f601ba2e9c36315c506b60d6945081a3029c068456b8b0a184a22fc51d0ad510be31885d2868319b4b0c41c18dfa10ba043c66508bd0206336834080c301840e0407b810201ec043801b005100260f48008ad1b0e9cb9f412386d6048a9c1c1bb27055a060df9680ad0b0adc15c9114a39357945d750dfa1be0a948e4566b84ce006cb355283ae06340a18ac315288145b6941968506ce0db457842a385720a8c8b656879a0a147c5895683ad0633a2affd5ff163d5a1662b837316354a0e5ab8d1d06ca327265bcbf11882315462b928318a1329e6538305196d5a0e2778d02a4db1114936567d821e06c2a90c56f0d0d058601181612a4159d63ae86730d9959ce348896692bb2574271566b92ce52bab33c4c7021a10fab2dcae7189a0db4636563b8a36147459047118ec21c42aebcba1177a0c2c5bb4b89977a2e841848b8881f31aa4b8540ed81f203b229dc53b0eb1573e5c295d716e920565cf8814ab4f0de4391c6f70e45290eae795a717611a963528a42ac631dcc393558fab1e2eaab0ed56f26ae0adc8df5619866e0a32056c0a7015a00a2b07cbb10a362e8ab04c337058a2652391c6930e455796569836d17d937661a98dd8abbb1a2452187470e45575e1b68abc9ca70c84729558fab1e2f9aaeac7690ec62fb2ae8cbbf06da2b12ae7c36706ca2b52ae6c7690735553e7f783f71fcd3836706838880af26d4aa7400980ae0022493cb7f124e2dea7a0c6e71e81572e0ba80eaab7316949ff4ec1af0e3b0459885131a9d058e0b18506ab6f53cc572836b15ed53661ae8ae496130d441b48b0886830d04087829295c70d441b48ae299070334a6c45bb8afa320c2dd4ca5994a223aadac28f1d7156ae1c4838527d70a049f5559b8a2e144c69555819a4e560469744e789ce5aac2ba5599806a4032a44c6b10b5d)))) (q (q (ReplayFast.packedGroup 6 0x214a2181c5271a0504944894f059602341b08e7b0136424a4cdc945014e0efc191853f08be02140e293d7060619c44cd8d031ade35f4add8f40933714fc22f8b4704ce14fc22f899b1a3e36841b69520933706dc1d9826726ee221c4268f2708a1253e0e28e650256021c0e485cf8c260e242e74945814e0214a2181c5271a39940a0812b010e04b4261868925fa2514256942b015a084c4db89f9134650444a740d18a7e03424a2c0a70d261a240e48085271a130c97e81c502824f5c1e183bf06060ecc13389451336347c6bc8d9717d22d643b797589337266c6818b3d06ca1a1a4cdc8ed0a7e2c5c5d78b191cc5251629f8f1313562ffcbe84539815a15cc170c3230d2d0346be98f12814f0c7406883bf0a7e02149c686b90b221a5c9a781c5078615cc73d80a709d61d9c9eb830307660b8435c938d0d2e4d3c4f840d18ece1ae429f8085288607149c68e65028204ac04393d707860efc18184c307661a4c97e89f109d60344170c539124e56dc6438c532eb22bb2068c08501d212b4a1580d1014e2a8417089af13d62514a08899a8a7313ac29c84eb0ece1ae45d38e6316862244b148cfa974f14fc5a3c8ed162d2d0e5ff8e63174e2c664438603234914e64d88539166926c628e850f168526ae096812b0f6a50ac0538aa11356143c4d847b58a7e1ed428e8b1893e31d9c35c853f038a4e349eb82671ace13ac68789f11b0e39ec0538b472eb22f52053c0a7285530f661e8ab4abf71ca41bf86f70e4141ae11c906aab6f5f3c0e45453a8a657ea902c239240944d622484452269257601184bb12b9032675380c88c831904adb548786d6521a4a9d7c112a52c5e58f8b1b09d62c5ab96c0c5019a28b24d0c09501b91ace35989a0a45b48b40e4569f9d8e389c71e956d2e59527e3e68e7e9aff14bc29985351afd4a26a4f92891af92a5e54d84eb152d582628f851d153d574650c8a110a362872ad2c00904015146be68af0a5bb04540cc81428ab7156c26352938d963d725a5c73f2f5115be689851519fd117e22f856f16722d5c28a8b4a8f0f1e1c556929315351e1e96e8786a527145455b5289a93e2d7428e8d9ea45b296c2758a56a3b7146c2908af0922b48b49499289252e24548ed52dd8a36143c559425d84ba4b725a6cb4d16a52c6658d850f1631173e88e918b054a48b2154c5cf05514ff622093fc8327111c0c947dd8ebe1f726f6c7532b493656aac8dec88bf117c6ca41878c2a061a9f8c40b27e14dfe39e95d0a3f31624a284b9fa3f22e7a316c62d2f49456e3b1969e885f036c21749fd8036099c4fe49f18036099c4f849cb8036099c4e5494d8036099c4a648958036456a154c7771129075638f937e826f075409b41d38552074aae8c7492c11482e90595d0afcb2f9c5ed8519159d3666b858918969f36645aa8b5d0a222d3abf1d07902da4052582c36f0ba60d5c58257e1a34e06aca6f57df83ea2d42beecb85157a147c5bf57db840650bc13457d9ae161d628fcc36306ae0dc466a4d99a3f2147c2898d98af3f5e7c1b7836517555e7e5678363163558e6ab0855096132c24b1c56858a2e2b3a05dc57b0175137626e81b0a9b3393c05c89810525246648c8758a73f09a4101979e8aa34e3420b93d70aa1043e147828d021e4e7a969c1f504d145a62e98c4129b22dd2891c25b04d141be18b92d2857707d4a6842af8576448c157906f218d0abe15782ad21a90aee8b4968523020aec86257d780f200a23a9c73f0ea55f565aa85171b25565e0dd9596afa71474be8c50f169d448e15882ab0566448abe3c18309915f1620b847d07d957aeb3e828a9b2b57ac6ca55e9abd20722ac6d58d16252c86be397c516415f36be68c70af9f31cc2758c6eaf9b143c28e8aeeaf973da47b382bd1efd5cb6b969140a1fb43f425357c9838e59f2be3c5170a42345abe2c515163143f620290fcaf870bbc19b8758af830e4c14546698b5219a2bdfd12b054a48dabdec0c52f1d37b600d8ded138d3f261f98fc89b2b35dc28b8d948cdb0a2c336834880bb017406e4d7389d6322a6b3cd671ae5019603280288f531ea403857bb956a5eec52d51f9a3f2367abddcab714ce05445385579aaf214eabdccc6d18be14845734fa98d7e3ea2bdbc031006a3e02b43c2952a3532de65b8c4eac7758ecb434b298a1e147459455ff99e635641b68b2cabd357a4aff57b5a31a1afc8c857b18306131abd7c61f113530f628f8ab881ab035461e57ad8f2e2482bd5d0312b42422abd4c7410b5d5e9e4d48140af4b0f84a4441858b320612bd1c66d29c955e63a49578a33b4674b1757a182b6141abcfd42f09454fee1ee84a2a36b0a3c0958140a34b213422844bf8c3a12fa8ced3fb0c7545ae86882bb2371453e8a7916b2352467448a91a485470a8c8da829f24911d4e3a3874f0ea614ea48cc5ef067e24644d2579b86fa4ec2785cf0b1aa5576eaed8d22af332d8ca368ba4ac6f5e646334b09961258dc58957999aa60c2c67853a5808e16649d2558f848e528a65eccbd2b1d5e5e57d8309165d5e56aec8388997b32f468e8375163532f61b5836916ad30de61b8cbc9987330c0e48c57061230eabc9cd7509da3592bb3ca7d06162ad2821c47112752e3e5d58be506122e3a65fccbf060a3442661d043060a0c2c6614caf995e33a41848d2e80cb) (q (ReplayFast.packedGroup 6 0x4bc095938d27ae0c0c133806d2f4e0d0c2b083ef092e338c49397ab2f3e2e742e996c08ac3398467185612c3a5914bd5467b863a07140a0812f271a510cab093d700220e241bf84c70dee060c70682610be2142cb334431863a00440e2803f271a0504095812f0cf6023473d84310146116a218ce7b028204b4095944327ae10c421f467b899a021c22d8e0d04c217c233acb0522d1051e72e8146802303ec008466d9e324dc435893908ba31b2c97a45cf84e65d7c1fd8ec8802300440a245a38b460c14b0245a3998a2bfc28c8cc08ae757941b5836916b9020e19993012b11004604180f72d0200421f3c57b07cd15a629c91b70b0246e229cc57f0af615e48dd450995ee147464e450797b65a145e2449daf9a14e463841d79d7a3132054c6130c821582042c8ed19ed004607b801080db19b48da401180da02340e280fb28864e3473293d7010a037c18e89db041e02a41f783bf0786101424b8e7b002215a449340118a0e060c0eb801106c60dbc58b4011ae3242548489099002242320ebd2c90392127428481d72079142635f91632179141e2e88507039245a424e40a9838a03ec0a08261041e276c18e944300da4e3473293d7010a099c2b9850909221ca423d8edb0efa02a22b9c1c528864e34732830304ce15842b4d7c70ba115865c08abd16ee2dd45af81c90c3e16e40da8f4c8a13510c9c68e6519c651c428394bd2369141e2e893a90392190424ed0950d7e4262054c0a90ba101b618e806c84e740f4aab90b883af0e743e5879700e63dea054d1b50ad206b2036c0a907860fbc0e280fb028204ac9eb808501be5d24107826107120dfc3818325093a075c17e85f11cf60264964840500da09cc7bd80730f261f141ce91b9236e43448b785810f9d0e760f2964b2cc909ce26481c925925094260864904e63ea41ce80730af21e54459867b208109ce2bf888f0f961f243cb88b300e619ec7e893091f2901b69648ec71c4e38f4036956d04e61e643c984d10f8a141c8599425098219244a88597074a07340ee806f0f7e17dc9279309228d141e73f8950893b03eca2181c5271a399404297c71c190f9e35f8674873b1afc8dd40e9a0123e4415e8fa48153071407d8141025a510c9c68e6527ae55840428267015209841c4940701d215742b083eb2dae38342f8849d1b8611ca074c38906fe1bdc0e281410256510c9c68e6527ae02141e480170992060c706823117f252d2054c0fb13b607140a0812d024a510c9c68e6527ae0c0c042826709220f1c1c4837f041e098437b84c903060d2c0eb85f11cf6509405492c908f60f9c76d969f1c4e5ab4056966f073a242a036cec700da38f2057c38906fe1bdcb474085810a03ec0a24085810a02bc0744435a9da5f92074c32301d10b86aa7840307f24a2a074c31d01d202142618591038a099c0d486970bf24f242b986610972177c0419561271a141c28493ff040609841c48347045e332ca9e8915176a124417096a7086a100caa7443597662edc28a8bbe85c35ee45bd81c881d3021407480af81065a04057950c81d30b840e294070d061a4c34480850606099c074930501064f5c0a091b5024a083c13084351db60d845da92452f3e173c23d89450c06545c2dc8d74886b020c13081c5028204949eb82671db60d84bcf84350b9e11ec4a485b90b4525266a495810a2e2caa2e7c39d1a36364c5aa8c311b063d640a785ce873b538c2dc8d49165630646788d37029e0e742e7c1b52c19141e0e2950d007a02a473d44358a0e173c2768d1b16aa10d461845cf9656306421a8cf08a0f34345a28c2f086b187c7a843619aa2362c2768d9a85c3021426185910dea4bf4282938d08a65522074c1c5280e1a2404280e8815b02b417040e981060c0c07481c527ae23b4af995ef19e903a60e293d701d20b861708e890a2657d2170cd4d09d236220a4cd15163d03a60e293d7015b13ac2778b270a2634fa053d3d7176902162c881c5010a4e340a0812b025a0d8405380e928560b2c05685732e921a5a053c49706c2029c0e28085271a0f0c1df83030986099c2e7934f2a06141c17082cb011a582c73d809b014610d4a9e8149179a2eacb2a8be285c3164417045cf892e0d8405383bf04ce117c2e782cb029232f494c45cf86c20efc053849708be0214a2181c5271a39940a0812b010e0c0c13397490b9e266c6394361814e0214a2181c5271a39940a0812b010e04b41e183bf09861a2434992fd280e0d84256942b015a084c4cf89b313ea27f4b3f894886c30214a2181c5271a39940a0812b010e0c0c1338361133631cc67f8d75167235b43b4894e9337266c0e48af11922315c4d18b7e933726ac4cd89449357366c68c8be31b222d4c4d1d4e32eb1266e3018be517562f6c56794e3129f053caf34945a36644fc152924686c3099c1b094e30b475f546ba4361838a02140a0812528864e3473293d706c231cc67f8cbb167235946b681b5073a053c40e88210ff6577c67093a92d464d142408c23262a35821b0c2670a725e7c1b08d1917c62d34bac8d9086c30d8458d8acf0c0659542408b4086c312041b04539a8a2145c64843618a2e344c6c08bdb036a168a053c1c5010a0504096812b271a16444a280a701d250ac1658538814f25140538085271a0f0c1df84c31336540c28383230a7e) (ReplayFast.packedGroup 6 0x2b0c03a8011140e175c10e85b126a62aecb498abf060a2af410895c0843b175c2338ad1043a2b0c3b68011140e06e403a8da50dbe2af434483050c822afcb3c969310421e842ce45d78022281c03a8ac308ce2b442e3c1b905475bbcb17421d854600445038ac30372119c56883032c5e2084446876d00ea087456784eb09de2e0c5658ac5159204c423a83db05c62b1c6d68acc843b4ecc18182a30e7e00445038ac30372119c568962f103e22e42e38acf0a8e2b5410e8ac50b7225b431d8ac90bfe277210ec73f0b8e087456745c79586119c568876d0022281c03a84eb09de2e0c5658ac519462b22233c011140e2b0c0dc8909159e1dbc23385c70f3e207c9e992d7069a175c569830b15823a2455e45d78bb257722e3c0751b39119e5618909159e1dbc0088a07037201d456a84672cf209d44108ac70f424c7c23c8ac888cf0d3432095d91ca62b142778ad280eb01d4565806708ce2b3c0a283030b8e2b4c276821d1589171e03389da88cf019c0a28075159613ac151421d8912125410e8ac685470c8c569421d95a2151c56a8011140e2b0c23e81b90c462b22064c5db082d01d64b98ac5043a515c3a3813105c62b34b94807515a212545678067028a0c0c5618467157a032424585db158e105c28784c305461a1a233cac3060623b4b5e94ec843b019c0a2821d063a2af210ec13100ce0504ab0814500ea2b444b98ac509160c0c09893ab12362b1c10e8ad5080a1334bbb94e111cd01d603a8ad312e62b1403384670d6a2afc9eb81310022281c0e38ac3159e0c24476896110421e842e38ac907b60b8c23a8acd0a1e2b1a2e3c01129ea281a233c973158a04c40338011140e4cfca2b8ac90796378442d8823028a0c0c4b08ac280eb25cc56281310022281c03a84670d525b6c1e58ad5297e2b2456685d715a23784429888511d2171a2ebc973158a1aa419185d692e704c40338011140e570455e897315a60c8c3548f072a0252fc5678ac30c2653b479f497392e62b444848ac092e716e44b98ac189de2b3a4b9c76500ce570455e8011140e151c7838ad506060c5c3398abf15861a7cb6c89608fe7106ca0645d3840e5dfa233d6fb0d52119c48d87710b921fcc4b98759157a060c55f839315862b042e9837f04da3b4a744d5d9158936761338a0704c616724eec477158d21d63af85ff1b39188e30e88748b3b4b6455d44678b3a2b4c2338ac509de56fc567459d8b3a171eabf8ace8b3b119c562891b0b3a2b44311862509d24bcc56584b90b8d16763a783232a023a2430b8011140e06ec56a89dd158e53b42338ac51236594c36e859d0d0213a40e08aca9d13004450386171d122b4475785b10646594a744ce890ede2b0a744c011140e189c56480c70376119c56286170e9e13a474b8acb0796515a233c74108ce4ecc56744679d3e3a245648011140e031c0dd846701c93a2622e8e891d3f568c5694e8995921d3c74f8e89159d3a7e23e9613158a13b45654e8989de2b1465184eb1595119e06386170e9e1e6c4298467079613aca2b8aca843b1c0c0e38613158608745674e6385160a340118ebe9cc352b4bec42238bca088a71ed011204a08e48064e39a0325662376d44d0dd9124e349849292bf1d044af4db382f600f426344098b421024b7b4d9b889221526cbc75905de26ea6c5c02f1e3936269a2825e80a7014c06e4d8787c213926c1c3ff1b051ea601687a896432c84ac64d8387e23ff20b8c1b302e13386a82860919c122be3848677115e4bea6c0c3c3007d35e695583ff200d35ce10b8ce29adf21742584d67846208b42f793f69ac317bc1184d3fa02e41d48184d1f852a215268ace9f079115ce2b98d2306ea2c7a687cb2f19ea3534ba78d5a93f327e49614ce18c063482660d3b71b65324613984032ebd31c60c08640985f35846c68c22926b24d48d54bff9e4e35f43008d78974f0fe49594b5dab522eb25accd831b1a30c25a6c0d12fa92d1e28e850686b3174c33a835922d12d167528bb096871c849db92cc968316640f9466789b216a433386b6963304ac0a14b058b4a0faa57fc3ff07fa3e92550cd5b19ee0c2465c49fda3fa45ec11c927693f346c411c921e93eb212421149f18e5219024f5c2c90df50cf61848ba481430284b3e833d266d26de050833d1d7e5b7a008c0fb01ee00424d9d2ab247244b4984919a80235a0400846418c2619024d7c9ab158a0d945d049ab86c60dbc58845099356476c28449ab98f24f0463949a388920a124cfcd730391266e11c8fb892a3319c6268c6516ee23fc573401181ee0042320c6412b9d253e76483f111b92526a358388802303ec0084915856a38e2008c01102891efe16f95008cf748bcb8296a6802303ec0084561aa2e2c8cacd8d2886b32e4c1ac8ac28aa33e7c2019198892f100c90a443198ae2dfc1b48af086873bcc12f942f2bf9071684790968153481c5dd4025a14242e422490b480230c7433d81c5028204bc095956127ae0044130820f068602a424085510ace08bc012843e81530d0c0e28141041e080c13083230cf610c4097812b271a510cab093d7060600441338497280e02a4b0089df231e4a1c7f8892323bd125e24b843f0efa0094af595112b92158224bc5f1092d1586adc9618892f5004b334343838a050410782610646004401f867b011a))) (q (ReplayFast.packedGroup 6 0x834102911521d61664620929292733a248a2893910293a2686a8e890a0e44bc10882071f2a248c8754e898a0e44bc1ff83fd1d11396e283912f006e435264ac0f70e15141e28392eb204d26fe2838e9d204d269e9a789be8a0f141c72d9145134e3e548138c9501e6116425384a1161a44cc1fb89a71f2a409c64a84590a0e03cc253909f0abe451c01d9145228255fc74f8d2d150a34bc67486cb0b8d2c36079801b08b200ec02c8d1508e204c40e392f9136a2c3264ac9a7192a3e526dfd49f1091269e813914521aa00f428380f70e1647bc89d90f9228e08e479787c30fae052c46b49398406269a40ac0670289141e8138dbf0a0e174c8a28f9521aa24e41019115225e10041319147102a43e42f8953b2276111477e82af05320ccc20448159b7e141c7ca90d5225e451c31a85e504722054b9e4dbfa04e36fc87c826723dd36fe81390d504ce00f4385913b228e17942838f950c6a08e4b9e84472281141e813850700b244cc6df826708b20e1a283cc950a0e44cc6df803b04ce190c32390271b93116405b80b913de4f4424f450784ce409c01c8c950a0e3724106912f08b23454757c0b91d4b06fc6b84dc9842245141fe90d50422451431a956b1b91141e7528507225d3a9681384412a92157c8a3803b04ce450474fc4410036396c223913b0136063422b935108da258cb4d897c8a0f141c8a04dbfa1aa44bc10891450afe18d41f98dbf2acd3a267ca82112289372610290ea992b3254208912e9b7f229c417952a992b451c07d83ef21aa08448a290270072310477f88291142083410291151daa43aa620c445204e1c2c89d4b9f80725b224d3d0d5127343ac49c895d8806241a49cd027127243ac8a380f7005e011c11c90f923de44bc20095931d6924e681380f7228e08e487c91ef225e205622491408a0f11248a344cb8996148428d8b2a89975a646aa40bd80ea141c5a380bc833f067c265470b81365da237fc51f2de91bee4ae87470e9e17cc3a946eb87fe160cacf46dda5be517a2e5c70b24b6495438492588727151c5a942a98dd609e464a422b839230fc1848c5c824300d40909381264d06b60df8011003601fc03c8e2083572e7c0d581ac812f06fc008801b02fa06049c6809702aa00e4beb41ad98ba2e141a88c4a83571c0c40a835f06d6310209ec1bf1b7e37244ed85cb1b7e06ac1c981bf2e3e0564008813d04165cd436e822b0696097cbae81ac845701f41c9813d2e6a1bec36e8dbf035606fc008801b12c64d1411582a904d11bee09e801100365d344d394e48b970e4c1bb832105a90e4e6df81bf0022006c36b8143028a0e4ca7480392eca4ed437f9688872736fc0df86d702865c7c0d585ed1b7e0564008801b0b9616341c989390df536fe191814500fa06fc19181432e3e1b7c9c981ab0c6636fc77886a70022006c4b1822b0d0136fe191814500fa06fc1918143028a5c7c36f9393035618cc6ce974d00224d141344d9d8022006c4d3c0392eca4ed2319c1592d1218ca49ec253042918ce2f6834a88df019c07141a78c8a5c7449e846f04ae18ca0d1c1a3034e269a26ec4dd0eb131ae82b823d2091310e16a8b4d855e072256ad4532c092b4e44c822705021d3c3a495ae95a31cfc1778952959b06ac834803928852a262a38bb493f72a4454484eb151922660118017044e2d42382c49b1de51a860b6811c881345cc56887cb105e1a8491d8ad3081203dc83b4409a0ee45cc350923b006e493c56887cb105e1c1400a80391fa21024aaf9242881345cc350923b006e493c2c28ad10f9620bc1dd840107ea4934204923e8e0b1a8491d9173249e161456887c7115a1f2c41787c326064ed48fb82392d92490c222973b1dfe55f431a83ef08ba1282350d173249e161456887c7115a2b34350923f0602490c2f188990c6a1c1430748998d4248fc180924315a21f0c83b80f708b200f49da91f7249e101498184a108ba55f4382c44724911a86882947f23a22b44028907725d649343e587970d4227ec7e846a1a8fe474456887c325ce587c1d2907725d649342cc845901ee2b348b9924f0b0a1f1c4569303039a3b9c772841124922b5492185e3088e4bec99487c10e0a1d7c31a86370d422264250865d08ba0f3a56ac4592d952b4e2208c6295a341dc568924d22e64bac91d858b220a0684107922a95a32b44566923b07fa2b547e88ad3249211249274ad5841a45cc915848722092b4e8b980370afe0ee4418879928fe36fc8e84acda0ee45cc07b91ef15992b468b9857f2a624412494c57f125254c2567c6cb03912b368fb8239249d2b2e1028144959305dc821969a958f1154aa9453b8a762c12562c45501712b0e234841695832594a574abf8ed21b3255ec0471b151c8600d8019003e393c71046f39c9e0a421a1c3430fb107e60fc825e8db744e489a9129088e449a0fbc1f704d10eae39086db0de61bc41d54abb92e209a2503c351188527760d58c6a92e75bf436586c32371246e1b2836300e923a65a68f128c4706ec96c45d9acf609a22e9c20f0ba5175e0c195032939119e9a1877b09410a8e3369728843b4bfcaa4968080eb0874569846715a22b0c03a8011140e0a8c55e85c706122afcaec8bc3158a071c56042a3843a2b4c561846715a20044503807503720c2c151459d8422051210ec46715a2) (q (ReplayFast.packedGroup 6 0x409e7a0967ca02f3d04b4d45e99e8217a2808cf412ccd03b67a080eca0133d04adc50059e82572a0eacf4103a940067a093fe9ffb3d049b64fd19e824b927dccf4123793ea67a09064940b3d045024df99e8237e2075cf4101d524ee7a0893a8b4b3d042d249bb9e8226ea4dccf41137126967a089a4932b3d044ca49919e8226424c7cf41131d19ae7a0866a93133d044c449799e8225e24bbcf4112ed255e7a08956821b3d0408640559e820152473cf4111cd251e7a089468eb33d043ac41b19e8206c247fc14f11fd3e5621587d89f1352fc25b965e84033d04133801b2666239cbbb40f59e8208044bb80f5286139fe1848afa9bb354ecbc34b7b83922dec5bb46ab8566141a087c10f27850c6eb4b831b0d56082c0a246abad2e0c6c35580111de24b4a5a2c13d07012c3e5878b4482ff3c3c125817f168b01d46ec8b449bab1d1c9a341858afe06126bec1b3036a29d60088a74995b4f4425149eb9e8206fc8314969838e25a24ded63b19fd0486080829b024123360e38142901306fc4de47fdaaba4c3406b445793d60e12187c0b5222e0c3c88f92eb202d0c3e80b911d218e0c3c7c4802f2242161405a911708b21ff473f87c30f8e202441988ad25fe54342af85070e124bec88d830108ae5bcc88c47fda18e02d488b80110ffa4482404c7cb0f2e431c1878f89005e02d488b84051be644623fec23923de43ba325c03d0e150c3e18780b5222e116480b430f8b6202d488b841129aa157c2c88507061e44641fb86bf0a0e02d488b801122424474384864b088e405c88d818d12fa4d42187ccad016a445ca6a85910a0e1afc2d88e892242447439487091af902d61878f89040a43741878f89002244848638f95016a44647d4911f202e00e40948441276a43bc11c95a08253166c0288037039e160c1d18eff2ad63234a8a8efd104e17dc11c883325ce1f0446683d71d96587c6c6830704e204a43fe8e98816b0c3c7c48809061e3e242058f95218e00dc86e91210b06004480b8039041a441c6ea83b90882111405a911a9bab44842c18829114237527d4c30f04223e227cac30f1f120ff4404c211223d0c3e86380312242160c7ca911f08023ea411c90ef1f723ad4418882910121e644508df322320c3c49090dc861f4484129955d04060b5c88386cb2a720c3c03880730c72030ca454fb9a2423ea411c90ef1f2a447c2008583088a180c88d8b370be2563c86e4fa99f2a447c2008f2f2a2a564465691189f2b0ffc103892321b93e4611c8e48995b448465691170602446c223911c995b4484224911c867f0cfca884c3fa02e40c41589078986b26bc5bb8c4d06d22b9a23dc47b2f652c0e82090bd047a426214bc2ab052e0ab48614af980ee04fa570cae115f230d41b68c3e95f30dcc1b28cac95c32be4570836716053d8e1c897ae9eb33d04be44f519ac246da7a5c4870f9222cc15886c10e1219da7a0d52f041a558221cc40308713c7603b807d005132362be8c8c9dab3b541fe8f4a8dc3255c3704f1384be50bcb314ee79dce08f411b90f69dcf434c11d90c090cb219490b4ee589460efc252416d82da4092486c02d121910e60238ed30d7e10e2769c403139d10e69d189e8816b026c23480b5093e1a3421c4ebf88d24d6a0b6d09702da42da75ed0b502da4252457c581115d3a7e0da8e0699834eec03a492d874a24b2478c5e3226d22ee11e90d090cb219411e920490cb457411d91828d7b147403a464d9b1a4fcc1214565ae721592325cd31198234ba2fdc59707ee17022acc9650e4d0f56175808683a740f481180331ac20c04853858503a617ec85d82bd11761f0c3e487c7106622cc45690b50e1223c433b85590aa6193432586c30d7a18348428301214e381470493070c3a0f541068f7a87ab01241fc83d48bf711042c884c3216a42c4a6a810309a23dec0cb850f0a3a12c4432811a83a70e942c28d610bf608f41399095273617c4192833304a641cc82a82a50b36074c7b190bb098642c2705c2c928ed35866b08447227a42d422292a708823a7c96285912a1a130ca6a83ef080a4afc8028e0b25613a7e6b08447227a35842238e9f216a11042c282bd01ee00cc0f287cb0f5a5b1c08e4e9f9ac2111c8d84e0b805a040c2688e0b2b1535868568d61254a112495b4e2b8c86129a6b0d137235211046b092b702ce00f40198e9f1d7a4af42c8950d0986535420292b520024abc0818e2a9d7b0af447a88ba9d3f08e4aa1921c9c57065c268811b0a1e21942584d6181ee38aa0d1c1a503450d0e06d8342832f0fe40cb4bf99ac22fe2568c74f15a1174e10885d293bb1d3c4ee4d878d62361a71cc3b31c71097602d825c8e9b1d349bf4df7837a0044acb4397872e37da74ed3d32d411f560ad89cb290210ac3a4874d2f42057c06a8473037e272ca2787d5015605ea06ac19d289e0352469d02f2a2a41ea3d8c35728911cee1c7875d0d3e1cea0b8c0c7029e106c0b887b110a621cc232873511a53a2619186de8bab4e8c4e745cd8baa1732271d7e32105138627184e10b520fa2710c1bf1c41224e22188929cb7396c3b3876919e1396e6a9876f19e902ce01580b3259135ee72d876d0ec635ea72dcd010ebe3412620d3932ca617ca0a3c1bf028d24e6168953f2a99141e8138e5b228e141c8978e89228a24e47ca80f10072) (ReplayFast.packedGroup 6 0x14bc083885f106a21ac6ed85551d360f642794555820e217c41a8523065a16449758459213e53541f7852689e3376c74d83d91d62155478843d987f20fdc6de820b1e21041e2ab85350a6214ccb5c8107096212bc00680ff0aa619241ec883d10721e3c43684f107ee148c71a92eb1ca113c6291832d0a6614bc2788e351c4a164497584591ca253543658dab1c5a021c1638e3305ae395470e45578a6a14c429983f10aae12c425780051261155e29a853310be218c41a882d07a20f4c2a48556928308147564931801a153477783d291030044252487180222ab2369c5910d9f55240a245df8c8a0cb42c683ef0bbe1b5c36986cf0bd2250232dd6bf1e4915566ed8ed71d36082c6de45279d623b5c6e845238a46377a083c65b020e39ba291ce0f0aaa37c401a8523088214cc29783bd105a21b427983fd0a4e3822291c5551be2065439885231bf6380c440882710ba5ae46ff8e0f10e211243878e131aba121423e846918ea37d4a4583f1150922062aa8df1006a380c6dd8e0e8a4f15546f8803507fe0fc46d485271be921861fe89308a4715546f880350a45155619685350986380c6ff96b910c2210c2aa8dfb079e383a2aac32d0b22114c18094d50aa921c6298852f006a160c22493f48aab36a469a8df48a4f233c6fd8523907e383a1dbc3f311021552196c5271c1e13341db8e030a4637ec1808df51abe34d4704832d1b51149e2668ee9076e357c29388711c96395c71d8523060238fa438c3b71d1621c43e6886926061334b628d93060239dc7438ecf1cf9364e1db8e8b10e21f34b628d5f1ce1149e1db8ee91abe1afc6c985271c75364e26684c9076e0c046c98dcd1b8e148c6eb4d93899a101484f855d25d614c4297932d1d563a2458684b71b25149e2668459076e14c42978dc11e523ccc07987090a4639c478f82bd1b2a19dc0b3852711913ba6266845925d60edc7ad8f530a463cf41808f2d1a6a5b2c6e84e8b8a6614bc7454ed78a6a14ccb5a4ecf888e5aea291c4470a45364604d80991b2126fe01880351b5520fe4df883f2abd3a2e35f840309e139a67218ed69c2714c4299852f2da235926edc5350a66558a6afc5330a5e0fdc6ed4d358a6a14cc29783f9009212cc1e94481896e34d2194c5330a5e3574240847f08fa0ca425b8d649abb14d429885331abe357220ac3ef1d6236fc7a484151b9535fe25b8d7e9bb71afc7748eb09b233b142f3c5e71e1122069978eb08a4f22042934d6d87e63ac21dbc3b71ec923f6380943886531ce4298818b032a1cc42978d6d17b62ab41948d908a4b11549f843b7876e3a2a212c58307750ede2928f1b11fa0ffc2928f1b084a0eda6dfc5350a6601241fa83d2937f1114b5d43b7876e3d842c285070342083c77a43b78a4a3c6c47e84012aea3cbc14a8239047a3b3c7808f570a0e112415283b70812390c7a7452591fa00bc2c28e13007a26fc3e181e301ee14924dfd2eb1ec214d441993031cd23cdc1808f452d76111c7ab48fd9bb6384c01c80f30a4a23f478d845925d610447b089bf006636247a28f57088e36fcb5d4e1f80721c2a47ec8fd1e8a362601c80f30e1523f601c80f30a4a14d429885e3088a107c47e88488a4b14d4298852f04721c2c7678f45276a4bc42f1844102ce3d5c292841e85e30bdc178977e98eb14c467e853319f614bc67f8809838e04c470f46fd8dfa2e0463a8609194118ce365905c82734d442b3935125da04e203fc1b9287901e60df8011269a01e403f9065101108763199001043a125478a81bf00224f4488b84cd012e1d041068203078609a41c094431b1118ce800821d1e2a06fc008974927924d0c04b91170e7e1cf4044847d0702080c77194432d02083c31991ef2c714006aec821c9b6708f411b921a936744941fb912a8e43004400d807d00ee27aa10ec21d041a445a1d6c011003611c402c89ea843b0eb40df89b30e425b8c9c6821d0aba4002390c011075a06fc9a1873d08ce26cc23494392dc61c8421f49b3875a06fc008846726861d0439e957f1f323c54a848145269a4e34a219681025e04ac9d784730e1600ac01e84cd1b6640443318087059610cc34b93cf2b6a15dc6c1852b13be091c4d983bb104e20c410192e70f3255547fad1e500e1360e7fa83fd1b053fd67fa83f907ee3fda7facff52541445e1d68011003606fc9e88d7111ee1cf43a08145028600e4096812b2a4e271ca1c843f0822119c68a89eea22b5c2462d467f8cfe1d62882c671276d43e657184728c7b180431e4c6b98d640a287bc3331b2d16be2c2942d03c51566a6385af0ab143be00d826912e23d52875c25904d1437600495a50aea25c42f944e38cfa138c03a439d911e0e7248bd3e9122e141c86ac2a50811245e153891698c3161486a462f94a2313463496d318c107e631781f8a1ab16048c050c7840a3b8a189c26906265f82860c075036a06cc51350b5a1a200d48cc4f418d6e1d62370cf410dc142ce7a0971a834f3d040d34b0d9e822c3226ecf4109b92b267a08ac893c73d044f14acd9e822b32847cf41288914ee7a0853a9cc33d047304d979e82365a582cf41160902867a080a0936f3d044db50779e8257aa83acf412f8536667a08d9892333d0448c50699e8255e209ccf41027141967a0906889cf3d0427350639e825d0a821cf412dbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2400f8645051a1044a6a854708f213847fe8bb520ba09cc76483f713ad0a3610a82632b49002614684810cca027c14483330b2207f438f871d03b21a2400c80090a8e114c4aa8ee50df60d0c23d4009803253541e48405081e04d435b8009042a510c7aa428d8cca16440ec8aba813f164433281d9051a2aec146866505920a3c199859128de1c7c38e81d909020e5426182f325be4bf4229809f2f2209a2146c66505920a3c19985910e3e07644b3848120ea4b7c22994d5028907f60fe8665059203743a8828f04b20ccc134871f0e3a1acc0ec9777131a2b142f9425983fa1c7c0ec82590902250c312977684b303740fe875103b21994164828f01720ccc22a854c83fb199416480dd0ea20a4206ec66503fa0df41bd829101ba152422a8e4e81bb07f4332837d06f60a44146801f00461c7c38e80dd05de365c730825905fe1a4487742ff8cca0764b39425984b60c4c89140dd8cca07f41be837b051a0a44099801f0046152472790170aaa120417f8259224611e406e455583fa0dec332837d0522008c14681330a92405c2a581d90a9b1a4496f454b84aa08b22a4c1fd0cca0df41bd82910032007c0ec8e2083fb1a440fe43138c4e0372149c721275907f61498773294e07f45378eb683fb0a4c3b994a7241e4ebc33294c711ce07f40df9042852706041498459052609a422a831304a6257c33281d90a9208a42ba8f150cca1a4c2a584a50fb20f842ad454b83b217349d0855a8a9329bcb08431384d2257c33281d9241e07e45604293a98e3c5433281d905262604a5393b5003209a49d78253045215d4537828f234e083c5a593fb094d0a4ea638665275e0c4c04c93b5045a0064129829328ee0b1c17f431392be531c33286f30cca0c4ca6c4535802209a2299c96704d114c6123821312e114be12b95c88a4f4ec49d78525a41e1c82079c0f31ec5148e079873a89eb03cc94844f381e64c1a278c0f30f4912ce07988c0895f03cc44d448581e6225a240c71f0e3a1d62221d5f319e1108622c84a687571dc41d5441f9cba06fc0a0817b034a1c8220ac0472b250f6609789ea87a707043a9432daee62d2467b8a7329565264443818f1891082eabd82670996082c6aa8a8d19e234ac3b1948b018e11e469b420b899655ec133820b0a3e2a4c67b8d310ede522c06384791a79082e6fb84cb166201d45888b2322b620843d08267141e53d423c8b24834f35545468b2b19e22ee43b1943b031e5d5a0cac26701320e1c9918ee12efd041e0ba8ac881e703cc0ca8035034e0ffc299852f09e621b441683bb0b06041c74341a7820e069c6d8410787a6069c083819501e60cb4299852f0b16082c6e883d91b72191419486b903425b3c27a43d987b2082e07983ff04150f661e981a7041e37420d3c1a704223a041e9c19501e600d4299852f07fa502c43041a7820e148c0d3809b0a49069e108819501e600d410583fd1e7a20fc7ad4107820e069c1e98dc101e60ff41088f2c834f041c0d380f287a7041c07983ff034f082c73840f3832a041c291832d01e63c142c8909f07de130c32d40f387a6148c0d38dbd01e6006c01c8195041a08447368eeb1e22121c3e193031b22155482d95c6834f0f4c0ca8523065a00b41ec8f110b4239b420f86d71dd60ac407b81a700363c5c762964b0f86105498185df0bcd107e196864506510f661e98e6d07a6065420196bf1e1a10541ec8f16882b14cc29787cb10de13ca1ecc3d92aea3b1414a82b7054a39a477c43d984723cba1e9c52307a60cb20cac1070a460cb40ca8e351c760f4e2c883b7880a427a0cac3b707a6395c23e8489032a392c2248d5c87a70edc72b81071c7636140ca8d7f020e38ec299852f08d211d41ed8e3f088a35921dbc3b71b560ffc1ec85310a6614bc6a083d31a910f661db8dab07fe041c71d85350a661054699846908ee38fc1ec8d26882b0edc6d583ff032a14d42988481076e36ac1ff81071c7614c423484771c7e0f4c69483d98886392a1e9c4b703290ede1db82111ca10ede1fe820b1c2d065629885330a5e39141db83d31ca20ff40ca84f3000a35bc43443d3820e38ec4678e171c7e00dc41f8e56876f39144df8dab07fe0652194c58d0b423842105c5330a5e502ca9541958a6614bc27985310a6621a4436885d105a12bc2a683ba83170a5473c4107832a062c4df810707b20f2c6c185271066209c1dd857d1a6a37420cac107032a39440c583f11ada20cc41381952a56385a0cac18b020e0edc740818b076e0fc4083952b104e20cc6ed894083170f640c583d9020e3c441fb8eb10a4620dc4218d910aaa4c8a083c3d9020e06542aa8841106a13c20cac523020e1154220819507e220cc413820b106e210c29a85312d86152c20f420badfe3d0a0cac523020e115422085350a6214cc6df8ddb07e20f4c1e8800b000215241dc8827260610846e3820b1d41041e08383d91e2e0fc4299852f1a6a375c1058eb30966376a083c2110b620f64083818b9a6a36f2083c557020e160c0ca844903160ed44138833065210520cac557137e0eec41388331b7e37320c5c7390a6a062c0ca87310a5e34ac6928483090a34b454294690c7d155e1ec83f107f236f22aac5230882115478b96bb1e110f661ec832d0b22427c29143d988220cb408384c31a6a372a083c5570a66) (ReplayFast.packedGroup 6 0x2c8c7188afd05d2151caec8b3f15d25aa43399675024e16dc161847d0de50b0e023890d05865b946c5446796260c0c07c830906162bf4574846716721aac59185dd1676119c4848b388bbb119c59c8011142204bc07c85dd15b624cc8d345dd8b7206e406287e30dda07a41a696e91611119e0f58b3509d603e20f5c0f903d62c8c32d8b1308ce03e637d8b3d06362c4c36b867f002214fc2538afd0e622cf433f8b3b01f22c8c2ee896b0c9119fe33f8b3316261a9437f80f98dae2cf427480f916691a9633f8b330c4e2c4c36b8b3d060611fc59184e90d4a2cd237fc47f164519fe5898b3d0dfe19fc6fe8afd0e6357641828ae88cff1b5c59184e90cfe2cd237fc26714221b5c589876f1706019c59e8dfd15fa2c4c36b93d3103a1fec32287770df6276459a891105d11bee1918b3c8de7284459d876d17062cca36bcb3d2afe2ce234cc69906d61ace39a965c8d570c247188afc8d331804a43467f860607ac59180f9167a119c32dc4ef167103e635496ed01f107ae0448b1303d62cf432d80f883d72c4c0088a110262119c59c867f06060c241858afd15d2534435a91a72cc24fac0f48adb16662c2406281ea8cff1da435c8011142206e41d08821102e1a641e583db0cfe2ccc6f08b3a8d331da40088a1103720e84410888d103a23442338b3902625ca4a2b82e30cb62cec9ea845f0d3216c420b84c3276d1a6634c91050d99196e24a8b39028a4e341818b1311da2c4c1818495278a04c449294a508be196c344867f2e52130c064467f967a1da40088a1103720e84410881707960f6c599946d0e65196e3b984cd0782417a233c011038e196c241849508cd196e6f48b3b0ed20044508830312c2207440f88d11172196c23e8b232ba616e439b86cd0a8e2cfc339831d15d1196e0088a110606071c0988b330cb6019c0a040f9967655fc1918b390d5622444118011142225d41e580f916662494354876d2cf22c2435987710dee19fc3c446b383722cfc8ad80748d5700445088b390d524f54a3d950108bd03e60dc876d018e18746f0935d26c23a5c42d85b110462584b3c83030e1e03e459f46a58d522494241877716721d64476947b08be1d2cb48465b8372031c5c1931f2f1e1cbc3cd8b3d10a6532c4ba4649967e00445088961103e22e432485b12dce01d2324c0111422258440d88c7167e3a24338812300e9172634485c92d1d18966b98d8c8bcf031c03f43df83325d2a104c4812d5e3f420fdcc6512a2053c573419596ee31b43008c6880bf3584803405384c61914029826706460e1c7d4821500a6099c32283231bfa3bc435381950dbe006c5cf81fa80a70c8c2f380530412017a029c20d08b20f7c23c864503fe190c029977d08aa099c00d81fa80a7099c04c826300a622546ec45e780be5dfa0ffc459099907ee620868080b7016c4d0405f8c8a190c323845504ce098c36f8fa90d1e006c00e801f00be07ec02d81ff2862254c34090171ace31022e9c76900fd1036133848b01721034202864308160f7c2e9855d0b524d3418e93af099a177e24093868ba7099c245838708fe102c2f3440d881605121efc64507be177c1ef86451de61aa41018ef087bf0f7c2e9847f0816103413383870bcf5b8c1f643df8ba61ddc32184050c8a1034133801b0aba159c353888307be1a9434780971c9e0e049a0843e8ba75b34206c48b08f25ac4191977f081a174a2efc3230ba5176e32187588ba73bc4b87977e8b9b115475f45a18b420ffc1fe90068b434aac2018ff88aa32bfc2a845759eea429c1fc8f7a8ab741ec2abc3fd210915567be8f69047a3dc22a6cc192c8e2a322a4d5812f2613a42778d688a6733fc65d83091ae914be22488ee89c30b14721447b805e593221dc2d106ee26921cac26700360e046ea8eb8857f00cc15f42f79dc6288a17ac8eb0dfe2acc2898ab6857f14b43e587ad0f86217415e82bf2616146498842f3aba25824b108ab685df11e4029428d85621aaa100c449221d07f617b81b083ab14bc4ca80230a96409a085c67d22b203f604c94c281db072457884eb15d902f68a48fba8013004405e82c90d221c7c33281d900125ec4b08810b20e902f607682c901fa5ec4b088333002202f4240874f05e65dfc1348e8d29bd03b6044871d292a0b2407697b101fb004400440ed8d2202f424082f305ea0bbc33282c928de03f4076800881fb02f433282c909020bcc17a82ef28de03f4076c26703aa03b410a40fd817a1204164961106660dec38f871d05e60bd417780fd03fa0a3410a80672e2608044a78a8884032a2482e82730d96151c5488b2f19ea396cb3640bd8d22004433281d9017903f616486650e3e1c7475385a50d6a12040ec946f0d2226341008993127603f41344313a85e11ea17fc74f0c8643aca20428d8ba62642085c98d0a6502f64b88532813f3434af98d1080130b2400480dd06fd00262c881fd0cca0b24a37871f0e3a0374199809f0032007c085811305124bf400486350d120a342a380bd0792083c23c84e11ffa08349648bb504e65d7c76485cf05fd02f60ec86350226007c01183ef077e11fc2ed8405082210ec96490dd017a09ccbaf8ec905ff37cc3c88799106622a41728f230afe40e205ec0bd20c240ec8298abd1ef10a3616481fd013e0a2400485910226042c199871f0e3a)) (q (ReplayFast.packedGroup 6 0x13dc2138849108a21043c7886311423b3429b84b1205a154c3298657099e13440ec903501f6081432480591e322c1481484770eb6001c2de82f52e4e03ca209c0012019008610892c880034b241088001033e00cc0c58e39029a4b24002800300561ae49c986df204636942c884c30afe0f2480f86890882408422990250a0a407427b8427108a210443188a1096237bc25a85fb099e404c2a9901b03b21704b878f190c92431c27484770b460082000c19f006638e40a692c900021ae41f784070826406c36f90230b2e15fc2e0889f10660f5c26884c3203d11b6afd838888d719041c481ae833f0834964414da03240ca09cd3671016053207bc13901ee1154253821d158904e604d82670c96217c22a8647158a52ec22a849f08da05dc0ba805308d65b8c7328139098e067c2818f4090bf006ca618039041a416a077cfe1047a59247e9885f01ee47bc077485f852a04cc7e182a5031503be07788551fa903be7ea8fdd08923f8202ac01d002a03bc078946700a9210e5d68267144d20fe74a947a906f1d8c4728714835f08340d78211007610441e48591105906be22c81ae906b1484849482d85aa4b5436f8b4c90533bb429641af84224254818857f1052130c1878c3f035e4242414d09520f21b2c84c86df1e7219c416a47fd8ae655ec2778cbc8fef0c3c9ef82b10536459a3fad0950fdf42e43f1c23d20791f0618788bb22851e9625284a7085a11ca3c8cd5b1aa62cbc87f8d568f1335c45da477182be4c4a3a5c6df2445011601b8dba8087010c02284f08e7718ec9aa80e28523008c44c82908e7337dcbb98b1a8e67103420b473188a60ed237fc58524cd1bee2528f95094d1bcea83840b27ad1bb66b091428daf00dcbdb46cf806a00cca2d46c5838e4f5a355c5670abe379a352c131294919fe3b487631b41196e00884a6876b083c207858f0d9d0a3e15e828d076906362828e8f03190a2e14597a3051d1966802817720c90ae615b82b90a0d079e11c81e68c9300ec02c8e208b67255c2d284168ae715cc8e4459f8a1a13649a0458d81ae13643fe456ba1e6433c11c913e879f1d449788b50873b0cdc1c2427d8fde09f2167c0c501ce4fbca5c42bf923e415a007c00f205e003c108841100761164a86917f22f61b7c4b98c4301f64c8ca2e870b017202547dc9179043a111c2a4400f88220e7400784592a1a1322007c39d031600cc2088211210e41848419081057e0ed42c894d50882114c83f800f0f8654c40f2867d20ba0a54152906d00121994199946f059d003e27b800e873b062c01980fb040a084426183b50b120af41e7839d0f9222cc2b590830e124dec33b456b842203ec10284c30066162415e83cf073a116436f856a873b0af4019839c8ad70af42c480fb042200ec3e388ad0b1a49d48428709276a47fc2b5870b1ac116363e288a10f9222cc35f8ed10cee154c381870921064ed42de94eb13fa2f221e7c4110986421c93d91d508b2427c2cc888f0f8a2284a7785fb0b7a49ac31a932d161a129a007d303001e0f3c26784d108ba3c6483e43b5902a3f8c01d818b230203ec2c6908923b20ed22c6d279007603ec2c692730e1642222c6d27d18c2460420880fb2a621f1c456844721124ca422c80b90c6a0874253444baa661f2c006844a876b480c11c927c85e30bc4ad2420187e65c020c5d01503164444887858d2212444c22490c5050a08f4883820104223e1a0c5d10f0b1a4424889844907fa13342cf86b90d8a1aec0c585b3076a545486243b5a22618dc31a85f7218a16348849113221e11242c183b501ee209c97383a31c52073411e82391cf21f0488390ed052a04cc87d865904e212cc3f5864921b62d040f7804b049d062e224858307fa0ed441588ad01ee196c88685e30c161c0c8628f912ad643b486d8859031617e232dc455173e0512324c25304d1167e88990c50b1a442488784490b060ff41da882911425e0456590da8b1b443c975803d08b24444212910d0ada543486285072226111c36f86bf01ee4ed4a918bc88adb10440a2442581360ca622c8207807a4cd2100c207221200c4194820122250ca61ff9108840344242128831202a1f34100856c840f191410390ed2212444c11c8648840f163488991090b1600c410390db07fe10944138831202a20cc97387cd01320cbc0f2970b052a251c19485df2216197c2cf93388adb43148848e1b1dfa08e42b690ec8c9343144d1910e8adb0abc48b829502670ccc6e78099298215b42a5829128de410c00c813301d6072a2eecb45071116de1c4957b017242542db820d040a41e482490310d965e042bf88a90f9a068418745b781720e24abd8f71212a18d42ee908d0b2e16dc32d85be8b6f012445387970b6d177605c83892af63dc431a82630bba192432dc579212d192632482d7238241241018ef320f2326c3658d0e8c93557482487f7114e5eb481845dd9ee218d435c8dfd0b86557445390490f2e011c2dbc9cf061d119e01880371ed10eae1d5828d13ed0eae7cd8e731f010ba63b797168587099c00d86850d2a259a13bc01b075505360a6821904ed07ae9b48c5a81f303e40f58b35058613ac59c42c381f207ac59a82c3092a13b459142c388ce2c4c07c8769002228440dc83a1103e22e440d88c7103a23443fd87f503d62cd434e8b3b09da) (q (ReplayFast.packedGroup 6 0x3610892c7040a47b42cc91bb09ea141c019820d24fa53bc36f82b1090e47c40e483110f861f2c3e2800d05aa4b9c3d688a11c8e0d3408e941f0b7913d62c2965683a7074c85c43d38ce21b0c3a5435fa7925f121a2c011146a0d7c2a38beb07a62fa43ae821d16ba2eb4b3c882100ea0d145ea8409178e12242768bba881314849ac43d3aafe0d7e5f1834517aa0d7c275832317d10d7e5f1835f175a534c41087a1002228d41b3c46f02890d7e5d6836706be2e021b3c91b069e0d9c0df8b9b1c322faa1afc34d17c60d145ea8e5309d62fa21a2c35f175a01d41a2854717c60f4c0088a3503661dbc4768303028a019c97143d38812253428e8513178e2f741e283d328f50d16204834517c637a4362831d08d510260088a3508122f8c10e80750366151c4048beb17ba14645d68b5d106e19c42664409899a10241a286890d262fa45c08bad061623b2204c345129a0d7c03a851d0a262f1c5ee947b0382511c358977686bf04c40df85412dc50d165f583450a3e144403a883f17b90d161a28bad16ba51f21a2cea5060623b45d643438a2a1c5214ec91708120acc14e42459e4e218208bc1170f0507e601e85a324620d2a0cec0991cc105461a58db51c1903de1068d7081430284106821d0142022467880f71a3606fc6b884ed1a19028610e8bab083e07e410b821d01ee346c0df906f19561a7c0a8819d18ae330c0a2820f014212b4668939b2a7609b41ab949104c6344c68c94e30f62204444e880f0c6e234488095850d99028605094c102f9067618e979a82a307e410b821d037e41bc65580f71a36107c008801b1a3a06746688dcf273605441af85ef18ae0c749d693852eca142c67f962b1a25067610e81bf033a0ec462b419d843a03dc68d801100360a544c2819c83f3510cae0821d01ee346c0ce821d037e41bc655841f0022006c05580b12eca2eac4d68293202e22ec6688c5706ae09b4700419d833a33fa07bc0f703630c8c29340f7ae92107c02980f7025b04f40088277070103de008821d14fa34641a6813d19a204b468986ef071a107c0df951f06fa34345d5831b1a3a18041a28cab0ebe204460586a3042e13d430e8d0701b60d0c0fc80f6825b087409e8cd1071a107c00881bf0036056c0968c572a3e2e2c6868d1d0dd25d245d5831b19561a8c0298d190c021d7c27a93630c3a302c68380db03625d94253412d92fa0c8c14a813d083e06fc008801b02860514095812d138e52441c0419d8d7208745d5801114fa315c0df84410ade0d341228d1d06f6173466886031a321dcc20f8175033a3ee47328d0d198632ac27695df19e21ffc3fc87a1101a038ca3980671a260514a4886f5041e11fc32585b32c7117362b7841f06f633441a681bf002229f462b8175033a3ee47328d0d198632acaef87ff0ff21e843ef80e30486019c10b8219028a302c131939e8adf4ebc90784bd8e424d32122c8350c121104381838902ce08740df941718ae12f438c88e311c21e8442887e101c61144122806703ba41bc6f194430a0e17b44a244bd8e060e2410e838102b206fc2b7817b097a20fca128011173e192c10e8d0d09da133467885f9279e173420b483588821c0c0088bab043a01d405c8389106923ae290954706da25fa472c4a3094a116420b47818b321e046464427888e109a467d61b0239032620680c8918302fc0c7930f04bd22ee4a59076913746fcab782ab2ec508ae11595db060a0c2c66348978be242b21f2c40d07c92256206976a8fc71f8c84a4293863a0a4a447c5851f211b860968af88d4f1a9c3704883839e24b20cec0110339141600b8504829b38e40a6454b813a152a437c0092aa111ee01b847a834706640d140a1834a0282435c1a510d521b60bb908e815f38dc057451788822d1a056c53f015905c628b8170833b067456643619b1e0d82050c199014121ae0cc89b685f30a0417c429d853a0ad486144098a0e102414d89168f231e445484869ab06121a2ddd1830b764632430cbff1791210685c81d300492006b4a965c8fcf5264a55818f1256221a3c7c98b28191d6e3b09626836f0dd40db851f0c0218f439a93e28c670da4121448d87ee1232203d4ef047a25ca02cc05904ce101c01e86430c8e29fc6e44407921215b42038a7f037e35c42a4440794fe03e448482630ada101c2f8890900b2190c87c849e880f191413384070eb618cc139475b976613bc5e246d384e60fdc7644533842a019c98f405995960162203ca9d1a0635d45e48c250ede5b8202cc64504ce1b4c10a856d00ce00ec02c84071a2a35c4a6881bf01f2003c657853310025a0c277876f2cda2a72369d77f0076101cbb88a428adb15b41da86d30dbd19fe54b8a9c8c932b4475c45a38132578a282c02301322d42281c0c52502522c25ac79b0e5e50a213bc689064609da169c69306fa0b4a05ac2b1055602d2233c0ab20b5104e2be8ed4860f0c1c5348a6303910c1e5fd8bf1060e30320ecd2d7283619fa0cfd2d72836334a07dc1b50372282a079c9a7087d00ae3f3854511da221462a8c5d15ca21cc673402188ce37ac8194007841a5d82002c2110dbd000e0c58033205d000671c814d25921044000819f1c7205349648067000a000c01586b900424e4c36f903d0b22130c34483c920721104209903b20c240fc2298505206e) (ReplayFast.packedGroup 6 0x50c2357c403274918fe2c8886e84a7094c76c432d80222a3c6a881bb065a31a431f8b2d027a09dc0df8cdb2d0e3564a3e85112e3e352c65a976f2a32350a31fcd5102ce0d94a3e851f2cde388c6ac432d800a5a7215dc2bb1aa20cb4bce42bb85760cb61b48344857757dc0088a8f2696306c29f89cb0576005c14842bbabee06d4196818f05750cb6008807f151d0aee47585471ab109860088a8e8427004453941f58022005c38a8268802f084c10882130d56072c181801703ea04bc8ca93e705f21d3c11994de802f072c0fa83030426098415d82470e2a007456980172a520cb2109c1cb03ea0c0c10a82470426256400bc3030396084c226829103ea0a0c0979195038e1d3c31f801713c65f7a31fd1950e9e07d409782f905063c744af93308523072c0fa8303232a4efc3a786af052225a4b1b444d84261c540e583030a7e18fc15d844d12c62444af9830b125d258e0e58303025e4c92226c1cb03ea0c0c29f812f232a0be43a78959266211344afc2330d560852226c1cb232a1d3c181853f12b24f9c38a82610576007422687a492b30c0c0e581f505061c548ca874f04c20aec03e97851e3a034c3d2463f8a7e396c38a81cb0606306c6008c1d00220c2c51e8bf312b259e440f89630d9622e49868ea50c7e12a425b8ad915ea305a4acc34d1332300456c836916c91c5638a895912be098c4b1cc151839257e4ac890904c630624acc9591212396c38a8303018a257c4b181b9287625cc03392d90f3e207c96b834d0a4e259a4b9c9591212396c4af80c506061c540e5812f12c650ec9d68967965e2c9c2758b2a92c7110c67a495f92121c545da495992121c5413389fa8e3311e467447158e2a4b2c0e54715860658940e544c5a9a204ec0df8aae889b3bcc1f585a92881072e26281cb13ae11349b99796889b072c0088a6506061c54062871904c658fc2268b888e2b072c0088a650e2a396ca1d8b888e2b151c262c01114ca072c0dc89d715421c5426297971e4220843d08719018a504cae0471997fa3072262c959043a3c2c0e580110036275c2628719052513160df81cb0ec60044532801b060602fc04a8e8d1e3a019cb90834d09891c561818715264a1c540e58011043a3c2c4ac801b0e335d946578b8906d609d238ac1cb04c658fc0088a650e323c2c4af8715165e297c65796d308ee34ea4afc95f03951c660e593dd1cfe1c54a328b2e8397258c6008719002229940e58aa112ce255c588897319e22e2430087dd19d611dc65780b912ff148485b4973836e2e824b3c1cb12c6300467a801100360c0c05081bf12ce1b8405f8e592be5072e4b18c0104c600440e58547094d1c661318cf28397275cae082110022258c600826313ae1c6467584771e1633d418195f30d861b2c34995c11ae229bc85d807d040a072c189471999e633d40088a650e32151c678497181861e0a4b3caa1060625c24b1c96712c633cc0088a65018a275c58889730ee625fc72d8f0b28c2144c2498cee930333aca50928c92ff151c4b9c96319e625cc4848cf092e72c44550801114ca1ec45c449678022299406283030142259c550897191ee0c0c0088a650376006c3968caf0162119a4b3d37313ad258e12386350a69257e184895f17120d344eb836913322bea4afc769002229940dc89d725ae20843d080e300ce57024acc30311ed255e0d981b91621254606280c71825253e14194e7292525362bf8ca49297341cb218c0a8937126c06b47f794c2296c2888a58852f1fdc14b818b056e0a848b24829880653f2002c3232e9255fc00884a708b2051447b80050d121a3c23545898b1220a2002c00502890a3e147818a89eb162427a43c5878a37b24a3cd6b2802358a218c91b0861251622d905d128a54b49cd494588b6523c82e4943839202bc9044941844e398249dd44d0c7524cea128d1292630d44a6b492d8882561c0e2408385a254fca5b8082876b0ed49f042bf857e40a2495c67d0d961fd23bec6470ef909164ef85b9048924961fb9034923f0e0c665927e922f25648bf491385620a64881491180222cbc5488cf51aae11345de490d82021e0a271c18109c523be37a944a816f00f405b4661841e16721a3c69f11a9045634b8ccb0cc20d1a032d38d0022006c03289630229235655f88d51c0d23860dc81bd146523467cf823d1ff122ee773830e913b18749af94328d9f1b3c86448619f160a947e34851988e13ac6224837a98e239a077cf9b01de3dba37fc58b0dfd20d628e94608e5b1d8428d92328c7f1cb439a863e902b011c0c24811a84a50e41bf480f8b32323238dc38903861c6a36ccb0b2c8a13bc5ce44a586b21bdc320432dacf61292051c6890c8a1b64999409d813a028c23941a7aaf6082c0d39641065a23b4588471b8e3605ea401c12b02291fe69d7934c81e303c407e43f587ea3f247e643f587ea100491e41f385360b640f988030619112e2c2844b2c951f9e10e80b88fc3115423947b18a3e1f9a3a5c1b50a26369a226c76d102a59b20c4cf35103e22e440d87df104221443d083692da61db430197590312522c9fc80e30c76186406089132aea4c5c22647198d96256a38accf506da2cba19ecb8d067a2f3a366d02b05a91a8e0e48b7f09de2dda2f7c00d0b9b41ac820454189de57d2188c5990b2e479a13ec2d904f9)))) (q (q (ReplayFast.packedGroup 6 0x1e7c429881f27a65e6204dc47926e216a478c96b10c8a156c00080811212099c0338715218201d419e82f7171e031c07384ef0f3e51ec5d78bdf11161d2a041c2052e21020603b8267003601f44da80891212020c23c808104c623d2041c081011223e4000890904ce3abc5da408180ee099c00d807d1c4101460df87888007122c000c09b00020204322827301061ddc0288235013a000c81182b1040a0a2a028c6450102020c2ad8001214e08148a9859b00a209cc3bb86b90136000c86881f320e6027c36f4083824219140408001013609cc131942300061c5448480a509de330c11a81d5010502963228081000240f400080810c8a000c11a902305620722000c0a50292000404d800304c604840418647013a0a7456740a58292000c32282050102054436087150af6000431a82bf0da616644b985bd1152229418087cd11661b042bd826700362b8c1ef8e3d014a245415a852d0cf23c7416881132071054600080810bdd05260008742813f0b2404e40018c8a000404d8da504ce38dc13b8b448003026c1318001034617c410b8121069a000c484826700ce1c540a88cc314960c1c0dd80c50c461e6c3cf93671116207c12794d30e5e1514365809f029250041c440018102081415f8645000618d436582930e2a170c2ad889f11523b2441987cd120a02040018e3d0002121c10084c320710a4e04086450da625cc2c884c32a9211e4336420181020814322834b0ab6110410041518136098ca118151046b0a4c11a8121010238f41318082846b048404082050c8a000c11a9055057e0a4c14a905912721b042c49050846b19140409061000606843e288a10c6a08d42cc86cb0b7908d6322808120c2000c0d087cb0f5a00cc0908295013609cc11a8e7520e508d614a82c9127208d4858429381360b2414a8081040a1914001828b0c6a418480790132046166416c86cb061a16f440388a4851700cc31a90612a66040482290730b321b2c4a641d58c8a020481e81518586000c32280270e2a191c3ac8695010201dc4928ffd160a136423c84690d4e55249ec4121813608140979441277e1cfc3a3815105f20b24090854b05262aac4a44121840a4efc04d815105925c4416b80810c8a18d413982bf1d92048429c94f682a30814a20873f277e04bcbad809b0006027438a81218c8a0814b8880810da50276199931d0666075204dc081040a1914001809d025e5d6cb8887150136265a04ec0030136027438a808119c6098c2f886470c86191448489971256048466181c909d20a5c9348cbf03061a0423c82a282430b3448c94e10cd10276040974d029a1914aad87f5040a000c31a86b90696156c2208997013a55ec3458c34813b0c3c8e988690b75026e04086470c8606bc10286451212099c00d809b08f2060404e8591098619b42ac846b1b4a1ff204ec2d50865026e0d780810c8a000caa4859116060b541e9408184ce00e404086430c8e116484f8dc91d5e15741f24081813a00e410286451212099c00d8081025e51049df87470e164b7c2c9809b00aa519c00482632aee253c47a872101aa196204dc081013a08143228003025e5d6c38a9711232636cc93f4081813a099c01c8645000624240338081298602e4918809b0882014c38a812110ca0ff43e08b7311f646da090c4cd02a2014c13380b908820e14a128389099a0b2414a801b2ad2115c2ca828b02422b542b591970db627e2090d55b123e46648d890d122de0bd45a786c92cda048248fc6cb169e15ac8cb86db806a4a4a145c855131608e48f990f126124852040c9090102015401c826728ce098c47a834d0006019c029828b052a1b6a47ac1bf04ce006c24f976513711b6e13380390e16059c322955b0006242423c8eaf0a923b0c36d88f503410a2e13380530e2a330c52580e30f3e207ca69809f89d23a9404f4081837e0274001890901020a2c14b80530e2a330c3abc4ef03910a2eb90828a810306fc04e82cd05aa1994040874729ca42cc0d2817c81030b5416681bf0586191c3ac808102f9027601c826725e2026404e400384ce000c484875711f22e7c757800f1dbe15223abc0030072099c085946700361d5c23380fd08b213340a8c0090e3a05423abc0030072099c08589090036019c23394c301fa0e14131847900a6247c38081a70eae27f248fc05304ce512c4fe8ec10eaf0bd456a8b4f09de1d5c61494fc8217099c293810a8007417413180030be2247a2add70f1de1000e47c80030c8a003c2ad409d84ce006c82d40038006027248fc00f08b5000eb86905d0c8a062c31a9085040a5c44823867d000640bc984853d20da0a5432383331375027682e809d1212003c13185f12aca116c2a4409da0ba2424133801b026a515c78e874f013a003c4a2849e8403080413948f98c8a0d2a353c059098d1a064958c370cf910ceafd846a86970d2ca6a85910dbd0d2e778970f1212099c3bb8e2b093e2b8c23983df00a623dc9c986a70dbe006c13185f1098e0d2c219868086973bc4b87939311f2099c79d834b13c225ac48f85b6840318d446e8ec904020afa4c5d2ab24724c24896408381060b524b9c8dd07fa09ca4b3c8dd04e6104c15f495f80fa071ca9349598a8e0e22488c10123e1210e4218bb101c606ec970949691d72eac5198b83179921be00d933b2872) (q (ReplayFast.packedGroup 6 0x28c38a82672d7a069a052c0a30e2a099c09f81a704c6028c06f8e5b0e2a099c2a680df0ee6028c38a88ed0c861b8c3ac963d0dea2ca4056856128ae0c74ae08479014904fe9b981258146037c38a8645177e356c6aa93d3063a06fc40e80010f0a04fc3fd8215197204940f494f081bf037c0a98b1104ce064c6748cf70a422e8405c8609216d064e06f815301461c540c3c267091e069a0a9c0df04ce29cc0b18cf7030e33c40a9826318020314396871882a7099c06f8a7319d6031c0c38cf1014633d467b875d02a659dca304153830e127c5d08153032633241bb826326d5064e1338a7319d6031c0c38cf12e6633ac3cd93672c6a098c600418781be099c539816302a633dc241848f04c633ac4a88ce918022e8430480e513021e6c6779367030e1934b1a821710f633220c3c34d29f6061c47e41638376255c10e8cf082a724240a980a301be099c53982631802031467b8cf504ce29cc678875d09d633b4a30952d2ced054e06f8cf704ce29cca8d815319e23324374826318022e843c68ce908f22e8410c8cf104ce29ccb928cea82a7037c67b8cc90dd2546c051940519ea1d74241826319d630045d096350fca123c4638ce90c121c4a08dca851452182454940df9742151c0518cf119ea57cc05182631802099c5398cf11cb6037c674847919d612e431a89cb133a099c539877329ea5c943cd82170432214c66494b90dee1b8c20c940f0d6259aa06fc0c519ea5184af9851d0a1e2c4441f8cee81470c8c3a186450d121a3c0518267091e53fc2db40a38c8a028c1a589da8147191436f81530146191423c805301be099c34785711bfa046ca3e88f702c5046e5468d3718ce32cc0dc83050235058e322896b0415054e0518cf100a6054c58881632c4659da0b1c26714e633dc06f80c50ec251820a9c26714e633dc3d88ba0823718841cc8e4d104207a43d0853281d724d41bf40df84c603ac1338263147a30040dc8b6518b60dac41087a101be304413a84991832120c60940df8c6a098c6008b6506d6037c2478c1881bf51f4054826301be305c28880eb8146307a06fc0a904c6037c7118c1e81bf02a41338263147a014c3d8962315b102a60088a8f19e6037c6a8811b01d609dc5dd826912c64f4c41088190f42202ca7a8d3901b618c405480dd19b502a60548d4b06a21bbc0a983312692085c13594df05a632d4a398c6881bb12b41bd80dd0e51046e06f8d510152352c6ac851119e65bac5dd40eb81be3544679876f0152352c596966f029e5d5c1a240df81be03ac69640df89222a3cabf821d165a33ccafb84771a72031ca1d83448153037c69680a901d755fc10e80eb19e5037e054826108ee34e406380df0236356467995ff126d046e2a380a881bf0874054ccf301be0d344be80a881bf09846a880df0236058c6ac8193165a5e74696842b1d0a12dc196836083274b6c13b836082c7046c1308d5103761dbc96b8821111a52ac13a8b2d0faa34b208dcf4704c103ae15d8b2c813f198410a408da31e02340b19030811b046c0468591213e40c2046c0eb2312046c046919123161ca438489d3013e163c3989187032613dc2ca86f91a9d027e8c8918b0e1203ac08d87292312193c04997b507ce356c46286df114227a404f40eb898603ac818419788060514107809281d74bac0754163835e3e742018151a5d6024a08dd031081e10148c284590022462c04981af1f3a0c3c01681512322130c8c4810309a20b940cb883d10721ebc431811b0a2612c20a8c0930af206bc7ce830f005a17448ba918b007a19c435f870908724f1c264914d22ce044c33782eb14024ed40658295098219dc26796b7118503ae8c88093035e3e74187882d0872027e101914c813750945fc9511286d024e00890950126192c04d9257250a463404f8fef2c02248c10191dc813f004484a8e1f01270c3c0499285035e116494d8fef271a46340178011007a4ed45b9928f252e25ecaac809f253a0af472f409fa52e024c942803d08b24a6c6b0928f011a164426183b7252a058cb94928b09ee13446b140938126463494d809f008a366c94b4093861e4a5c906929b1ac24a3c77d8035077a209c4159303115a55f474984fb09f22dcc3eb80930b06178c77b8db70446235c30e8707019a4bbc27988bd116a205c9b3880b28da0944a7c86551105026e04d929b01d64a142249296813703ac942809b061d03ae0758303105a164484f909481d74a6c0d78fef080a4a2c02483ef061e37148c6409b91f64632022c2950fc64634187867b05620af44359257253a1994022937501d5011615892570406477415e929d052a47bc94292970892011441392e710ba05441238ecb25162b1c947809b1fde011c0f881ed0aa60b5c29b818325290546b8a80992f1208c41348fd12c6217e20a4c58b1bc5027e94d801123de4a144d192968137083447d92568107019c4848081000219142ad809b0106099c13190c100ea027404f8bb3024313bc5e4409f84ce027c51b8baf16da1dbc0628bee813f147413387670a8a222c3cf80e3013d02765198b8f17562dacbde8be48137020c322855b07960004040890904ce019c23c809b01390296322855b07960004040890904ce019c04ed0c104ce098c04e88eb17561da45f2409d84ce02749008a37013f13bc514409d8f36) (ReplayFast.packedGroup 6 0x24c7ce857f0022049422084591fca3bfc41392e703aa0a5405a830f1fa60af41528ff31f8a052c08987511fd6059cbbd414b8cc2024c00883d52c0e3ebc16b8599029607ba0eacefd1f3904960088124831b0c3c7ce818d1fe21ae43308093002200cc0ea82031f2e3ebc8f785991fca58047ae86031d05075633080931fe215e47ce95310f8a228402986b9002217ec7f381d507de580484f842108b200f42c8877929fe556468a41d58cc2024c0c686b91f3a00cc73382031f5d06367ce8fd30cc23fb40c68ff0834f11247f64193848e14d2054c0a301510636049830f056200ccb2587c5114216147a58d9b1fe63f942c8909f081e10140498fe70d9617ea0c3c5cd217903f627589b0816f02dc07e8267024b15bc05c40b781fa099c05b80b9020f02040a240b7816e1c743b9864501fa099c05c820d1e2a049408381531b06028a083c6450e6616940ba8177093e37e4083846913b9054e10680c8824b098c07e826701724caca9d8f150406083405b82cb0e3a0964181864500a61c0c00d864b09861644a86818d133a1a0c1db966b07de11fca4485952a76099c1a68153024a072465b922d0ed2522c9a580c717e9054e33f928303720e6441087a125024ef407241258c8a18d4092815303ba076c0c38d61047216fc44f88a710661e5c0c989212b62470a0c9cfa11f5624147de41878c8a18d40c985bf113e229c41987971fea3ffc80189051f61054e322863502a6061c0c9c93f0dd9061e31a857f0b7e22a43e695311e5e3e4a0a9cd610af216fc44f88a9114620cc3e688ad2a62078c797860d1f1a3e3c20e92f6824b191431a8f51229e054c8af8579024a22acafc4153a34245548d7890f22e1049631a8607088e15ac7d19151005a1aba05bc6450ee603f4133801b1b8602e41018f1502ee049405b813f081a0f045a1413f931e4bfc24f84c90aba5a2c4f7412581fa099c322933301721bc478a8e4f0dea006c3b9859320be2d0c206849f0c5a4f9207ec48b0c8a014c23c82630882123c22c80fd2c625e2437b81252d6204fc0418214827f028c322820d027e21947cb840101262dcc3e091b7056e215209fc31d176a5804b718358824b098c32296312f121ca405180530e060494106813f2c3a56f416386a2824b58c413186452f12531c41b872901461c0c133801b024a08149b79776824b191431a889b2ade4a8cade861081fb07fc092845908aa028c3b9847904c61104381826704b21c744c480fd265602ac0bb8175045a054c09f8161841a02020a9c97900ba137209fc6450c6a55bc951813926ae56f4152861081fb1c7413382590c8a028c3b994311ffa1a44349837f01fa360a09cc3f5246e48d41fd8fc681fb099c00d820d263603f436e8160824b099c00d899c81c31c04ad640df825e02049d640a384c6028a052c1bf12de50ac4c2898f10bd028e0528f99014a0384051826701be27ec0df8131083e5b8c4c7901705de4c8a06fc0a504ce028c06f871501c20d340d388210f42049460e8c19182a11bcb71412584ce028c06f871501c20d34a0a81a6814b02940708125091e099c05180df0e2a0d340d38821111a191c1c4837f08da002449a8139177201d43a58bb68273099c06f80a30e2a03841a681a7104222340528125091e0dfc1c4864708da002449a84790271049605280e1069a028c06f871504ce0e241bf8773024a396c2a688ed08da002449a8b290ac1049606f838906fe1bdc13380a30e2a0d340d38821102e120c0928193152228f45078a85150e1da4bac94b91516106440841399cb615340c98a0f0e962a2a070c0a501be03842b88c3502a64cac1b18a0681c3028c38a86450c6a024c09f80e122b208341018f97061e02f401693a5023715fc2bc918e81c3099c05180df0e2a069c40d87df10324d9c09f8645012604e410b9789048608fc2bc80e1147a363454384792c62046a070c21704ce028c06f8715034e20649b388210f42191404986350372075406280e1030e09320ead7890146037c38a81d512a2120c23c8c19182223b4b1882fa83ab037c0518c1d0ed21c5403f41a7ab9a0e640dc8a90827f028c06f826714522ef4b0a8b648273029405180df0e2a04e4671813f20f2054e5bb8571034e30d209fc0a50272338c5bb80df027e054c2b881a7869e4cac5ca4153834e40c209fc0a5186a40c461a81a6827302942f88139186a04fc0a981a78c8a024c2bf8635041a080c7b89049030f00bc9d2413f814a30d4051871520f104e605280a30e2a04fca8896310ae241e42f88217014a15c409c81538c8a024c31a8152827f17c405280a30e2a191431a932b0ae2024c83c813f02a702349ec820d040600848c19701229904fe2b8821702731914049857f01be18d410682031ee241240178f030a06528a052c0a50e06028c06f871504ce04e45148bbd0372381c410831d027e482c0c3807508122eca09fc21d00a104e618e80010289029605180df0e2a099c052848304c604fc0a9848f024a064c5428a91150e28f45078769019a0da474f975910322a2c09c824b06f229b20c9c1b912a201fc07287690f3e2cbc40f962c824b28a40928bbc82a7029409f82630146037c133920b1526356cb0a8c1e827f098c24180a301be1c541338f151526356c092c9510ba502960528747027e04941be94c6827f))) (q (ReplayFast.packedGroup 6 0x19da087d38b021d042e2a58df7072a19ba083c3e910e2115ca6d8486808b128c02280b704d20d8c083932b08ae588c43882770772573440c880b29ba1922083c0450ee657ec08588710dea041a085c7732bf609a425183630526152c1cc868907721da4bac833110324d9c4108817016e1914131847907d2122c1e9834f1b1a51b410b83cb0da5041e393837f0012098c49a4045894608641b88045020e09a41c485dd0ec60e6c1dc881b0ce60d0a083c107008b042c10c804507720c8c2e540458216128c10c83710c6a19cc94f925b0c0a46440ed82392422083c101820d008a4784357803682171a2c33c810b028919e634584a304320dc413487630736206c463832304d219c410c86cf0526236c43883172dba19e236bc08d23051b3e0df817d02b20c5c33c468b8ce2128c10c8371020e09a41c487630736206c1a1c8c7068618b610684fa86870cc405283432c4621c2083c10707110c06345831b0c5a0c02324c26307d1026e2f8809a8c5b0c1413442539de655bc129976c88f742ac3b843e19272060a156c2632ab902d605a83e122f60ab48c543e1856e0ac492a40b5a252433c05a818a87bb41c481082a520750e560dc8292827f1b5c23d86ce81e70f843ec40a59c5e029406e8f1506be04fc29a820309be05d411a85cd2cf65cfc6e783dd07b6157c07940a5872a13341ca835f041e0e1c1068e2f02ee0b2c052820f06be08341ca8417027e14d47178177046a173406d83db15860cbca1c9010872b04fc29a82031c5e00f410395430a0a17343a0862c86bf38bc09f821d0cb504fe09f8053016e083c1068e2f1f320324051849f1b0611c480b84cd05964f24b4584c6827f190c7178177040e3e641af950d027d0d7e26f835f0e9a1d1cb9f8647016e080c107840d26de0c741e0839486bf5cfc3218647016e137c3ac831d0c91029637994ff06bd006e6b08ba7200d004600d8011014907e600881f881bb004406e409d80220272377c0110fed0f1600d83c48523006c14846e9802221ba36ec01b12bd1b6e00888e08d9300443c8405d80220172358c01b1e39172600d85c88d4f00443f34277802209da34bc01111c91a56008919e81f7004407d468b80225d9a340c0112731119e00d84668cff004442f467980225eea079c01b01e5168e00885a28cef00443d2466f80221ce2336c01129090f3e00883ce8cd3004437d42f580220bd232cc0111dc9016e008805a85ff004417f462f802218ba327c01121810f6600d83d88c9b006c653464b803625a2316c0111959035600d80d482bb006c0ae40b3802202ca311c01125a5183600895e28c0f00446e445fb802221b22f7c01113f514ee00d853a83ef00440fb45d9802217622e8c0111ea9173600897da8b7b004461e45bb802248b22dbc0112e5916d600d927085e7004417945a980221e1a2cdc01b1ed50976008825c8b1f004487e458b80361d4a2c4c01b20d115ee00887508ad7006cbb2456180365dda1c3c011070d156e0088a2289cf006c2734559802250c22a9c01b1009015e00d80568a9b006c73d454b80225dca29bc01b1369010600880408a67006c4d4452d8036264a288c0112a2513ee00d898489ef006c4b744dd80362592267c011149912e60088a608963004452744ad80222942253c01114ad128e0088a5a8053006c01444a1802228e2248c0111441121e0088a3288df0044513446b802228da22bc01114e111260088a24886700445354421802229b220ec0111411104e0088a1e881f004452443f5802228fa1f8c01114750fa60088a4487cf004455343df802228b21eac01115490f4e0088aa2877b004453b43b980222ad21bec01115250dee0088a8a86c30044543434f80222a321a5c01115290cc60088a9a865b004454e430d80222952183c01114b90c060088a6685f7004455442f9802228c217bc011142d0bbe0088a9085d7004452042e58022291a170c011145d0b4e0088a528587004450542bb80222ae215ac01114190a8e0088a1a8527004450c428b8022283a135c01114f109a60088a7c84cf004454042618022285212cc011142509460088a1c848b004425042358022128a111c011145508660088ab684170044541420180222a7a0ffc01114b107ce0088a7a83e3004454c401b8022006a0f6c641006d075616585f8834f0b1c0d4414ba452244c48b412593660fc41fe9130806b00d42094037806e3dc205cc0992e4500de09280110ff21d4422084591fca19840498f9d0afe00dc0d383b9104e4b9c05c829503aa0c3c05a82bd054a3f4c7f98fc50146052a0f0c6010151069e22c818d8cc2580205cc1e1034e07547f8818d0cc2024c00880b9094e3c5412289df068a07b47cb41a78cc207540c68093002218d405b81e1070e02a40d382e103da16542da8f9707d22fb45e4848317ca09d45d741e19f3a110422c88551fc9069e31a866103aa3fc40498f9d0afe02a40f68fb71f2e17940f08f310f8a22842de81a72a1a4b3a0d3c1a71fc907b633082e100223fc47ce91ef158e3f947f4844510a9075633080931f3a15fc00883ef03aa18d43238643016e122c23f840d1fce165c0f685bf11521f343a295351fca47bc7cb41ed9f3a07b47f982bd061d07b614a8ff11f3a06343308093131217e434b935b0b223fa47f28445006e3b720eac3ef0cc2) (q (ReplayFast.packedGroup 6 0x88484284030a6a028c23f83a52aca234c20b86430c8e19f42c694230eb10e9610a8221210a100c49e853501462cdc245937d00b1091602a82110441015600791770442428c02a9267074a497c83d818b076654c412387c3048a1f5c46b91fb04aa169c39043b3a146062ca988245010214d2122c7c7115a1f0c98180752636498c0458244875700241c443a5801e08846c4907a848b3cac213410d874a091202ad1772146499c83d91c5047a00e404c80f124a2062c0b3808102ee015429a802904aa04348139261244a0a94aca43a59212127a007c00f04433f847cd80ef08fa3f7c2c283b31faa11947da8f6f08b200f41d585912a3a062c1db84c307de54c47eb8fdb12521f0c1d2859709a218e43eb88332a4a0f5c99c83d10cae194c0058c8304410eae7ee83b31faa3dbc01e847d1fbe3f8c35f83ab192a22bc7ec447d87663f549758f6e88cb0ecc7ea84651ede1164aa1446587663f5401e8f6e87673f841d980ef1f363f544d18fdc886f04bc466438f880a42a216ec40304a73de47bb84471ef9075e31485f28327083c6c140eb81fe1e0a073c0eb0a8e039c67d838f1a06094c0c9849501d5064e075819303ae03e20c9c0e719f60e3c681819304a713b4674419382ce34145d18e2f19c20dd4bca909681cf039c075930d0952094c07c8a751012151c67e8b211a0a053c67388790f72064a0ebc53f0141039e075853f014203ac2a380eb101233f40eb8d01092a33a416e8c03090633e431080f91afa29d40628ca91a0a0e3c3738d030a461e7c42b80e707f251b20ebc1d70a8e03aa0ebc0f903ae0e3eabf80ea83af03ac681846519521a7c31a8d7b1a0a0b74601861f071e03ac37384f30a4616e43cf847d03ae33a216ec0eb14ea098c68082dd0eea341410e80f9101210dc67e447d94ea031c6be80e485bb0b7407c80eb04c6340453a847d19fa151c21b8d0488fb20240754465901233f221bc43717450b769e880ea84a7087407541d788fa33e20c9d6a5174503ae07582dd1a0503ae0c9826308ca0c5c12980892e0604c49a695d919fe1d9c0c98a750376075c2a289bd0f6a1dcc37a85d701d61c9a232c25301125c0c098934d01f233fc3b381930c8a0164bbf8417055a326c67e96f903af094c0c9847f19f229d448e8cfe8327094c0448193180633fc680876b14ea06ec16e928302625b8c07c823507b6075cb9487d905c61514254841919fa5aac44243b58ff20504b4042ddae92094e32d8a7505ba09dc6828cff04a603e43d88ba284a70b74674805304ee19140b08ba3027a0c8c0df831b02f20e042b682152a3e094a16ed68319fd075e67f89bd0f6a388c941813107b60b8a015c3b5097e31740eb8ae509fa315c16e851318aa23bc232802b08ba147c2e481c909623164337867312b64c6c2d8869685bb13f42328c5918ae1dac01582dd0961147e62b84b103ae2b940d9846518b200ac30e80c7189a19e462e851f2c2e35141fd86ac89fb18b425fc1d715ca12c42328c590056031c30e941d16e90ed625881d715ca06cc015846518b2313c1da8547097e31721dac1d715ca12c4627802b08ca31640638c570ed620d2015c02b08ca316413b81d72afe1922015cc5100560ed418185ff18a631340e484fd08ca316462685b909623c1c2c180670e7517fe0e484ed1899160e23b85ff189d0ed60158171860629fa015cc51076a119462c81c90eca075c572847d18ae13ac62983db02625ca417184a918aa144c015847502e10ed60e48c4d09fa0ed423b8c4e876b075c0e48c4d08ca31642dc83b50b0517fe2328c590bfe18b62a38c5c8b0711042328c5916ea38bc30190b8876b11041078e2f076913f62778c5683af08740eb44659212119462e84b118ae075c57287b116e911962a38c570cda3134316853f03ae2b94258848b08fe313c628851d05bb031ca30417187de12c46278ae50a3a06cc62a867708fe3144063841b02e20b74427844f0b064f2c27e887710e6215c44284650e5e5be233bcae518aa053c2588c4f0a3a31643459365069a48240e486770d5f531c651468b989e12c462c8c5518a21fcc42988b50d1621d462e468b8962315462c8c4f18a21fcc42988851b5a315c42d87a31e2a172c57244bf818e12fa0ebc1d7189a1a2c04b8089028306fc0a281410ad60292345c1d7189a06b60d6968083af315c1a183ef037e35c40eb4679989a19b63368c568cef13ac62946738ed612c406384ef189a0efc4aa8419113a16c404484168cdf059c62b84b116ea19bc87f8c5c8cdf0f2c62b84b113ce31441ed8c5309d6250a336c2770ead19265728c570962317487f8b748c5b1d9c3b081c904ee317221cd03d208240347b484392051181e39a8af48c0b1cdc7a645fb9102196c22987d887e704ac96e412987e604a22edc1f52bad020e04480828b9706cc24c45878b0e5942233c0b108cd169e6ce80f082c706e40b1400d801a402a015c10b005510ee21d82d484131b44104417f869a05fa28bc03d0c0d0e5616290f686e317ec717435f8a2e01d206ac1a501a90d0e1f7805d043a18b432d426d87de18c4440417b84da169a09cc6470bb50176322831d00ba02dc20f405d8ade06fc1c0815902f60c5c31a80a906be15ac80b898f02ce11e422c955b0c8e190c0b082630cda01744a993572ade1c5c09c40cf819e) (ReplayFast.packedGroup 6 0x110402f863500c602e4049808f0bc63cc401980b700920e141c482632efe156411c804d23ea0a041ce86472b4901361c285a30666215491b40498066191431a801b0882018c2f1808f1e6208e42c2891121ea168c42a912a8067006c220863500c6178c0478f310c8a017c05c80930b0a0e9c0e682f11c0a42141319023006606843e187cb0f8e1fb43d68797115a182c38180f520560e241c282c9064a41cc080827b05ae0b6416d9055040a55747bd90a70092013499e877f00d606cc04884f081eb1614322805f210a408c0d087cb0f5a023c0b3811c811f191431a801b0882017c0318585011e0ac407a932911621f3470d90230562006c3228459225503d631a86450036110402f8063011e0a6415882950172024c11c90f5204604cc880408f852a02e40499085011e08e48ff8133244d023e2f1858526525cf404788b08173178c2c2823d26525cf479888b10556023e3e68e1b0489018e02f801b0882191431a808f012602e411e806324de0aac308870f256d018e0318645011e024c02f80f50556421207ac70d0c8a023c04980b9047a006c22086351e6218442f2870f243d018e00d84550c8a023c04980b9047a161402f926f13da1f1c45680628173191495d86450036115485c408f8036191404792bb08a6191404792ab25761c3400d844108aa0bc4142408f803611043228635011e1c3405c845505e203d444788b10f9a386c85040f58e1a006c2208645050a4852047c58500be1914937808f047242b490e8263016e54ec19c852b064a0ccc89b85672ae249040d087c30fda09ec16b82d923d203d40bb8976811f006c2208645011e0a14952408f8036191422c90ac80bf006c02f8459011d02e6229801a811f006c2208645041a023c8568263036a17c4178408f80361104322820d1ef618d404790b90bc65cf413183490c860bc43fa8647072a41cc01790611c2a408a047c6452079017e10686350036122c054864500be35e2031c01b088218d4724860f1912178432280b9243d017e047806300361104142805f011e018c32290b52362006c22086450c6a14bcbc185e101724582047c0630c8a017caad80b702a608347d2808f020a0674868408f80c6017c0a98645041a3e9401882630036110431a809316e614ac2f091b10e1e023a082c29500620b2c16291b922de194408291b082a7018c00d84410c8a08f411c8093045a43d41318d1f02a508b6031801b0882347c02f8645047a024c031955b016e098c0a9820d1f7e06761c481671bc5054e02f832f0132018c05b801b0882191429595e1045a0ccc1b28e2710a9018e02f80b70c8a4aac8cc8063047a08e40499215041a098cb8a832f2a763fdc295912b064a0ccc91b810104fe4ab4165836480c719148cc955b00c622c43e695312255018e32292ab2ab6006c22086351c924ca490a870d2549017e00d845b04c617c400d844105e20dc200dc05f033a006c0a9806280bf0674031801b081a104402f419d833a006c106968086e3083413181b486cb3f442fc427fa3f20a9c13f41b58c8a18d485c8f7b207a5cf42f285e3112e419a0cec06308fe006c1818645092a06d41b8821706ca098c3f7810b01ce0e6441088190f424d9c0e9819d293653d46104365836a0d921b8c1b505e20d96111806308fe2f040638495178a006c18180e70ede01fa0dac6451081018e32280631c5e21040da41df80ea0d940ef42b3a41219020efc31d06461a8a0dac06304c618d4054801b0606191407380f912120c7419181b506d20d945bc41b581f2039c0da809307320dfc41087a10a92074c34384ef2a5a03420e9c3312502308a0cec3f51b1a0d2a04ac31d12b1018e02e801b8c6a006c0ef977f012a19140318d61033a17d4036419d812a191421281d280c718d400d80a903be5dfc322927b200e42e42d083f92a1a4bfc95992c70dbe53bc8db855d00c60facb588471055a0acc0e48e2f0276405c16a401b88fe077cbbf8095033a38bc00d96e301ad06760ce80950c8a074a0cec19d03be0322178c64504e5077e0408e2f012a19140e980811c5e067604a86450049025604a81210112028a090c90907de23e400081211789025602c977f012a098c073819d16ce077c11183ef03d2191431a96b117824a8cab795450c42178cb9e8824833b098c04a83ef2efe016432283b70ef6120cb5892a32ade56f411e8b9901260e1cbc4837105e206721dbc09507de077c24f43498fea508c13941df84c602540ef81e78c4e191402c863525465d8cab7813f26ae3a34158847303ce17c490941df8c8a02541f7977f00b20ab403185ad07d6131444a8f72812b025402c8645210a40f48508efd0562408a04ac0a300b20322036c4171b0602a200dce2f0102191431a806d0152006c2128d8280db1914717808107de38bc0b38417084a35847a892b324f6401c02486ed05621ea202fc645082e122c0528093084a025402f864509160294049841707de01b4b9f84250f261f1404a8f51076e358401782b7244208dc0ef409589160294717820702ae5cfc05b8645172e0d243a3873d0e92080c1e085b480db19141e8973f040e38bc26f8387016e029401e8157012a024c131831d037e0f64036978b03550f4632290a725d256c21dbc1d3084a1bb21d9d05d029a259a091c6bf02450e9610a8b37127a))))) (q (q (q (ReplayFast.packedGroup 6 0xa07ac0030806188403185b701a206e41319201059e20943cd879f03d24d9c40f977f1b1a0c0c10b93d32e8e237cbc78399069a03d424781051796575420d805302fe2f82082c27704962f2420d8bde81eb0d3406883ef03be04145f340d180c6098c0018ba516c611bc06880e7091e2eac0dd840301ea48020b9c46f028f06ec07a8403263d03d63cd885307ee51b2068c3ef00c6110424f864727a203445d883ef00c6110424f846f04c62d8c5d280031c5e193c03a84990f7a1e6c3ce8ba926ce214c3d993ed1b1a51b40b981e9042e0fec5c9977f02fe00dc380816528a903461f780630882127c237826316c62e9432280b71e2a193c24c879b10a651b41e5857480c711fc24180a300c603d40688bb1175609dc090c4ef175d034613180f50c8a120c23f80a300c603440008121192217c416e8002824302dc0298d1d09de348a07ac0630906098c07a812102ea051c6198b57018a05e40298d9f0ba60c0c18480df198905e607a86450906018c090814716ae2f9c0ba826318661594672815908fe000405186470006100c64885752dc61554a1181bf2011051e0ba812101ea120c131800304ee051c56f8b55018a1b2c2e9414788fe05840a34175824203d4031847f0906121c10c82930002051e05b805d028d048607a806308fe028c09084ef02a605d413b846b05460004b40417580c611fc25082bb0002276a0a9c0b700a60aea090c47f0146000c090800108061dbc0de80e30f3e207c96b83fd069a23442aa973f1f2d048623f80a3000604841a694d3026f20842019726824303d403a816100c611fc0518263000604145b780c502320476181814482331dbc4144105816e01740bc40ff860605e207ac0d100c6120c13181670a9603d43b7851d2f3a23b42a28b49069a246c1a9830311161e7c07f928116de59c45af40ff89421244ad3844881eb11e40b38e2f01a211fc05186450906098c00180f5090e00042018c910be2094a07ac47902ce38bc031847f01461914241826301ea32f45f38c33000203fa07ac4790c8a120c0b38e2f08fe028c131827701ea1da45f28c3100020da407fc503042e324207ac48302ce03d41a68b0b0e4610c207ac48308fe028c131800326962dac201966c81a3018c23c848304c6000c07380d101f203d408581d3178a0cc46118d770f3e0da413b881f269635d4363839881eb11e423f80a300c603d410080ff064613bc19640f588f2039c3b781bd01a203e4031847f0146098c00180f501fe09dc18183a109de20842019755184903fe068826308fe191423c80a301fe190cbbf805903ce3bcc15685ad0e0a1ad409c84dd0dc6164c58480092c0103d65e596e1184d0346131847f08f2028c07f805d01be5dfcaae81e680c711e406880e70ec6120c23f826301ea0164181805d021603e41d093dd00c503d606880ff08f21c0c23f80a30c8a03d406880ff08f2039c381847f01461914131977f03ce3bcc15686b501be56ac71780f906da3aa207fc47f014611e4106812081a311fc05184790c8a034407f820d02c2020c717899681ff0514068870308fe028c23c864501eb017418e8e2f0c820e2475440d188fe028c00180f501fe058408280ff01a203d424181190a361454b118bda8233058423f80a30006100c1fb8ffa81ff03fc06880f50e0611fc051800300ea0e24290811907ee429208cc46908fe028c001840304a60c7404140ff81a203d4381847f0146120c001863501fe01d4290909306da32f42018842820b11a416e40ff81ea060207ec05d275903d623f84790c8638bc84f820702c215744f796e307c9034623f80a30006100c304847f0002028c32285a10c1211fc00084791efa38bcb9f81411f2d02e62018fa681573f04052975e81231154a12408f89d609aa040c38906fe1bdc9998009011201ac9c696a280d71914026841700bf098ca11813905be098ca1196bd00bd018e41087a103a5017e2088263284604e40d18703009a122c23f8615042e12540858e2f069a0bf49648a7f25960c0c9db865f0986142cb9486b70b2a017c07c80e70732208444687a103a623b43a580d109d6251a02fc48b1c5e19148308263091638bc24a847f07de000c31a85bf11521f3402f849d03ca40ea02fc10b1c5e0f741af88e901fa011461480e50ba6252c3cd405b84ba28140fe95a4809b1014205847f04c6508c09c858d2efe0c8c18b8667098d012682282a5201d00ce6bb833103d630ba00dc38903d9000610680008007006c245801b08f218d4054800300be006c32280332efe5ac481e84592add00ce31a80a90006017c00d8645207a020c22c91928007191400190b90066012405b8389052a000c00d84410c8a116442a92aa809300cc05b805f0c8a000c93d806301260aac0249221046e2c3c19293890fae1f0ca8791428093017c322800324f6024c1558033016e006c2208641161e168c07882cd05024aacbbf82632aba4a8c77e403380be006c04080ab01621932001c06300be006c22086450c6a16142f180b90126023c79882390066000c0b38081015602c40ba81772efe098c502802901fe012405880ab10b2159c09b847900b5012608c90f48007006c220863500c6178c0478f3100be000c019801b088218d403185e3011e3cc411c864500be01248ff85a310aa4992024c6450036) (ReplayFast.packedGroup 6 0x5dfc0f4805f07ce4fb4207405f816e03fa02ec25104b2107405b86248083016c3b781bd0a7e018c13180030a8a0174035849f05e6017c2e480730d9613ac9e98821102e010412c80f904c251b4287813107960b8c17b404180b606f43b7854500ba01ac29f8063093e0bcc13186470a3a1d2c0f8804109260204b184073865a1474151406b80ba016c0de876f0a8a14fc24580a309de01ac05b80530b7a0a8a035c05b0916028c27780030806020c000805d037a1dbc2a2853f00c6098c32186470c8a5d7c2aa942301360d3409c82f529a60b7c40c82e5011e0f5202ec16100ba122c035405d80b606f429f8063093e01741a5875b035a02dc1f3405d8a7e018c24f83ef02c2016c0418263000618d402e84eb0b86229c3cb8073015602741cf80a129a502aeba482e4813b20649b38821102e14fc031849f07de18d4001805b09d6170c44f9303037a1dbc2a2838b01061884066946d29724fb46c684d509a611840f482170436109cbbf80ab1f4d017629f8063093e0fbc0b0805b037a1dbc2a2838b0106098c32186470006191431a80d10c42017441e88330f32227c03985c30d761b2c9e980ef10422064101881726ce1214a3694b91b1a1b9427c8f230832085ca1c85f30aee16a42c482fa80bb098c0b0853f00c6127c06883ef00b6000c04e805d0d964f4a068d6e305d5027629f8063093e0fbc0b0805b037a020c13180030c6a170c04e88a700ba1e5c1cf94d300e602860a9834d0aa902761fa82e50eb609dc207405f87ea147420e405d9042206440b936728da4ce49f6405b8c8a191c321808300b6122c051800100be098c04e83f1011e2214066848f04d2000c1fb946d0196216c10b87eb27da07a4bbf805d056a52ac64880b70415027602f808300b6122c00080a3091e098c32186470c8a031c04e8c0b0142023c085879b01c90276041805b091600040518263013a034456b87b1181e13bc13b8c0c81a303f40988c06813b017c02d848b0146051c001408fa6ce214c6c6946d042e0f2cade85170b9d017e041805b09160004051848f00c6341c02f8b1500d713dc07e405f877a1ec468584ef04ee342202dc6472766016c031805f1a1602dc20f808301ce018c02d83bd04c630140628d072e661e743d9849f00be342c58a851d2812518466687671a124824392808080bf018c131805b180a0ef406280e700be341c288872c80bf020c073860900c6016c7cc8b151c5e25fa02dc263013a016c4848c0a80b7098c04e83f1018e039c047879f11161e6c42980630a7e06ec396849f181e02dc02d938308c61064223838f2139016e322808304c60fc40dd80c70e5a303c05b906107de000c31a8f23113e229c97387971d9603442f8805b18d6415c827841b088a3024825949100bd016e05b82630106000c101805b0cfa48243658c0c80b7080c102826300c6191c0d194230272016c0cd93ad00d5034615f82052ebe27fc71e409d811e1e6c429936701ce020c0318621019a58d412793ed251a51b4a5c82170832242424f80d101120272068c06303d2242424f80e70c8a03440dd872d01ea02dc7178cd51a2e058410a80a51e1d03d61f780030106191431a90611e46229c41780f527b254ac46e40f580060fbc31a864520c2020c208975f25924e92068c93319a1023e13180030c8a18d404780d1018e172c07180f520c204140b883fb015212540508b1a82e3019c04180030c8a18d4a3680cb10b6085c3f58c911d924fb405493a5080a0082082c0a115ad032e31080cb28d903d604780a11c5d0346484826881974e9c127408f81ce018c29f849f29ea032c08581612e925b8c04782668197022404e88850eb6082c05b80cb0ece172413340cb8a8a147420f82b4813b098c1f880cd0c42020c321864726ce214cb1a824f27da4a34a5c8433042e07a40f984190a1a46acbbf866b02260c5c065408381a211bc31a8083015212545d581bb00c62e941318b630c420e4424580e7013a0414bbf831d062e0c8c5c38baf0d3e1d9c07a84af0dca49b43cd879f10a6222ca5c93210a8a1064b0788112c6104162378b63174a07a49f687e901eb1e8493640d18c6a020c054848b00c6098c07a817127a620843d0926d27a6208440b88ed08260f7c11180d10d7903d631a80830152125436d8063179a121c08280f52e562082082c635010602a424a826316d6121c0318bcd013a0c0cbbf81e927da1fa43d085cb00ea5d2406f8b8e81eb1b6c1d08e0707321d8c5f2834d24122f9a068d4b908324a3417c9491043e128204ec63501060224054408380c6098c00180d100ce08344848161040a020c0858075013a2e945b18173175502761f780f524021e6c3cf88531116207c790809d04ee25d45ec409d820a2f345b5809d2e8a53445e941058e9613bcace8bdf096e5ca207ac48709d20b844ba84ef08d5034603182630006034420983df01ea5dfc0f493ed091a1fa207ac0d1064611ac2778909090d034606880f5020a0c0c031826316d2031c19185d316d90416001810508060882082c10504c603d4068831b16c20c14b6a8b5e820b098c07a80030d962db207ac0d10372018c13180030b6e03d408292010f3e207c0ba83032efe07a4412872f25ae05e43658bce82f30d34031827700a62f44790974d00e905d6ba3978f17a209dc5e741058806)) (q (ReplayFast.packedGroup 6 0x14fc5988ec109965dbc698811d1a8d04ae0428107197202fc29f968116623b04265976f2daa34c46a38c6d023a051208cc11908b504761be80a9060633dc9e996f1103a34f43fd94272bbe337a042c1450606021208cc42b0105041e18d80bf9ab602fc480813b261a12dc6a7810716620c5c99240bf839632e467b8d5b01521dac1be81bb0a7e028440e89010ff604c408c80bf03223a645df811d2cda12f4598411d86fa030c06089d513a6019c03495c10f0609bc636411986fa02a43b5807e820f059c054837d0a262efc8579462800300041364105800217ea07fc0012e5d0016000800481fb000436440f980020d1207ac0010d0103be000819e81cb00040ec40cf8002033a06fc0010cd1035e000865881a300040ca40cd800218ba065c0010df903260008622818b00041c940bd800207da05dc0010bb102e600085d0816f00042e640ab8002267a051c0010b1d02860008e9c813b00045ad409b8002538a047c0010a69020e000888081030004579407380023202037c00116a501b6000830680d7000458e40638002322a030c0011931017e0008ca080bb000411a405b8002196a02cc0011a41014e0008c92809b000421e85cd2cd21742020cc6d077e31e2016c4030b32011c2ea85c0804334ec17785e719e900769a2838480070d3415940019212013404180210006338c000848b0082019c02c831d010200040d680038106016c000848b00420104033804d00b2080c31a801d0c8a01b41f78003016e014c10380a5011602f445d81cf008e00b476993a50f2a153c2bb85390af2046c3d5890d034e491c1b186a080b341748ac81411c5d0136020806702390106010804100b6020c03182630006013436580591f2e5d7c1a680b700a630aca4594c50ede367a02cc001009a0c0c010848b010619142088161040a38bc1d9404d804200042458083009a08340b08e2f20b901367cb975f014a03ba010c00101120004010973f0191008613185f1042e000424583ef00b601040dc808300c6000c322863520c200841a68503009a0e941cc82031042206c3d087df01ca038c12180c71852528c61088ed088e413a026c2630042085c02d804101060d342818635003a191403680010916018c00183030d965dfc02c81e9009a031c6148c2b04ea25ac61640218c8a418431a801d00da085c000848b07de010402d808300c6098c001855500420c0ca9c86cb2efe016445381e90f2e0134061806900e1013610b81b901ca53143cd879f26ce222c126804d0ede1514a1d850f01360ed456e404d96b225ac61940218c8a4184020805b0106000c31a867d040631aca5180c5250212d403f4001803a020c03186450146000424f8d8308b215d200ec04d00b601040dc808300c6000c01080a32d625dfc181801d008a0d3409b8398808b100c7cb401d80c600841318647003a5e24b9f813929c225e200ec06304c6013401096b12efe028c02280830c8e000c0199423027225e47fe84d90d52007411881d5099100ce201855480430134022805b0106018c1318495081a101402e85f100be5dfc010909d00c20c0c10b848b006623b404d934d08bd0086026826300c6017402f977f060617c410b840d080a008424a848b07de011402d80830c86191c0018139284654449a0806b006623b40c0845e80d718d49ec81c518d60d8c29e405f8b1a126c19f813880bb1034026840507de020c0318263000618d4671975f11ba3a8c0c3805d06065dfc2c6955d01ae126c09c9319066e382a02ec08319c60d34322955b00b601040dc80030c6a41741cc820310420afc3d0928129450136041840b0001011605b808300c61914022840501465ac4bbf83031922010420280a304ee016c0dc806304c6190c3238003042e542c37186f71ffa005400e82310abe0f2424794c7069a0e6440c9367009a13bc6158118809b30a45ac84032f1d011605b8645008a3dcc051404584c6018c022805d0b1a02dc01083ef00be0134a63405f8106000c31a88dd2e020afa02ec0b70e06020c13186430006239c371822f19c6237424080bb030d011605b808300c6098c32186470c8a18d422080450152101402e93fd0271017631a86450c8e190c13180630106110402280a9080a02dc2c680612efe01749a6831d062e020433a89bb125a338a02ec63501524cacad38081298d011605b83ef19223dcca8586e30dee3ff49db80152a390106484804101060174181831d00890176020806307a6098c1f4805d00b6020c02f93ed03d25dfc044800080bf0a4c1b4810b26ce206479092d7073208643b483030f7e0ee202ec04100b6020c031826300ba4cac78a845707a60fa41a895c32c6a10643f29491101a041a02ec90900de058402e806b1042205c02f881926ce0104041826307d258d49f6845703d20ddcbbf8303008901be02080630c8e4f441e9405f80ba010403180030c6a00dc02f807328da01bc1e940738006017401b804104c60fa4037c4950806028a035c04100d6087410c406b82c2010402d86430c8e1d8c1cd8303043a4eb406f830102561a54251843b0d1e0ee202fd21900de1b5a02ec04100b6020c031826300060dac10c83e7081e125406680a300ba0fdc065405d847608dc05c404180b6020c031826300822214448936710460e7ca6993d3069a0da4181805d02c2) (q (ReplayFast.packedGroup 6 0x1fc0ff407b80e6010490481c909de0182020c013010a01cc25c95c5008201ec09b80d080f7021425c801301aa571203cc073012d004e039801300f6024404b8078812303c431d88bd0f42223403980130cc2024c90481c9298e01ec030876b09d6025c07380ed2df214741ae90b9190e31bc048885081cf1daca2b8ca31406039c1e5812d26ba0b0a078c0732412072400994c700f601843658543005659649e9861d104222343d0809700c201cc90481c909d6039c2538c7b01da11d40c495b681cf1dac6518a03025a2baa03dc01300e6018403d9209298e039c0e48061125e4e4409884b718ca144c57380c98a4a0322073d2090ead01ee0098079010a049c039813680f3021425c80410a11004e042806100e6004c03c835b00f6039c0789209008200ac79f813d035503c603d806100f206ec9ea94c9039213bc226977881cf31e462f92092a6d01ee03080792e621874009808500e601ec0e49209190a11d463c407b80c201e49ea889110460d6c36593d3005501e6042807300c212e490481c909de12b404b82c3169200aa009c061010a004c03984b92412072427784ad00f212a42dd972907b603d203cc073010a018400984b92412110403d81ff01ce0b0c2dd813100f1039e30389f280f7021403080130972110403d8e2f216d01ee03d949080271dac0dd93d52e620d6c9cb8889110a221c44894c90e6e1cd430e861b0c32518440588730fbe21340c781910182030c034844f08a20e9c200857d01ce03c427f84292d1a2124423808b0f7609e415480130cb903c663b94cd0851039e0e681d10481004e2be8401074e039c3e6808b2aea09040e88327002603c42148845260622cc413858713ca0422078c4ff0752230c2c340e79092232c214858709fd022e3ed87cd044a55d4120408580c2022c042870300e600ac1b5939d0ade1422045c0850c020184169851b005606f434c4085811601840db8703010a0b0c25681bf09d2129c07b84fa811711d4045870301ab01cc04b8040811701840db870300e60c34161861d037e37940be88b702b2056c46384cf0dde21f2042c04100e60604042808308ba0104030844100e603fc22a808b026e580a045c6010ed606ec31e835b257251849bc92a90c320304b278eb4810b020c0208073030252043a4815b287e10ac3f8942702be12dc06a84731de6373c189404180c206ec0208af7010a1f74575408580c20104042847515ce13bc27481c92ede2bb2042c04115ee180403081bb15de1904088404180c243fc0208c9700ff23fc01540418082018487f8475010a13bc27481c92ede323a020c06121fe261c4c1876b088201cc642861d0f1e031c13294f512b6279c255841928c217f42fb80d10f361e8c2d883cb0a26214c0208c9708f6255420b942500724c6c0788c4b0dd2022c1c6835d0dca327c7008655096501ce1a6806100561dbca698821111a1e8403f838906fe039c039812d058653d4575412dadf207fca7a8c7c80e7018401594d310421e840b294252a06106471181c909d6050409694f500e5050635284a6825b1e3c25b8c7a81cf0d34030802b00fe51f4a698821111a0e241bf80e702ca509c02d85c9025a5e7435280ec825b1a94adb40e780c200ac3b7849d01ce5be405781c909de11d463240e7893a018405781c909de11d4573407f80fe083407383230391039e064814103590326b71892e80ff04b40e48a7f1d4a24ba030c07f0606018464e8169019209dc66140c98192039a0b4c061193a01fc047920919860586a63919480c301fc251802b037201843b68b7f222a0dac300915b0b62597440d8735118e1c4c33886c11d12072203fcb7f02d20184251820300fe00ac04781b912c2596440d861d0fbe31fca1782170c662bc4121836b06a2327406e8c4680ff128c030802b02e218e43018c7302d601fc063816082e301843018c7302d60184251847500563d7c63f416b98ce05a403084a3062e0c8c61d81c900560d0c34f87650b7206e44b08af1233a3d3446a881d1042206439a86170c3e16043fd87b710162fdc5bf843128764454101818f032223040b787cf1d3105a60a2806100ce128c2e3802a82c311d463f40fb843a03ea0abce6b008e368a0aac4411c5e4b42073d3bf288200249db40bd88ee039a02ac0552e6e4f340c5407b82c23c5403d845500ba05246c48425158501ee0478161285606940aa815702b601ec1d7825f017a360429b416181ba4e6a0a4c42f011d010e021814882a7262435b414782820b1417e413b898e158426c85eb090104e601e860d037e153209bc3430a4d04ae0f0812680872364418879902d605a4a67804300e1049e0428d552afe33dc0938d5b061607d4636412799ee0df4054896110421e841b3811d183e04ac6ad8cf706fa02a4181896110361f7c40e87fb0eda02146aa821d13aa274c18b8cb90d3e0c74101820d18da596c00d8bbf024e5b4c69e942f042e08fc0ed948b020e25c2095c0852afe355208ec247011d041e060807e817f0f1c266408586fa021403380a926f202fc598808500ce0df405480e30f3e207c67b8f35177d02fe05f853f11ee119c02d40bf810a019c0838cb9017e02a43b5837d06060c7c08e8cf718da04f49e994fd19be546c0bd4085820e32e4042812b028a04749a68141275d047605f832118da) (ReplayFast.packedGroup 6 0x95c3be87590cce265a068c0c9012e00b4106902b00da151c75d80cd88b6016a064c097005a0834047947f01920e141bf8547020a020cb88942f0d26083403680cb87c21322064c07d041a023ca3f80af285e020c08684530a662332057c20d0666089c03686b109860fca04bc07d011e025c055c21d0106016c31880db0fc215ac1d64097841a23da023c557048900b6106808f005a011c048c07300be199401c947f0af615641e7874f0e9251042d54047826e0012016c181005a011a043c1af2115011e0098a6f0ae606bc0aa908b10aa40c2016c20d2e9a08443fa8005001a06bc1fe908a801b246c1b78b1e800b0014016800d08ee151c353821d025655ec84b400d821a00b40068211011e091c0028547024e04ac0548441008e0dac1098ceb02c61f72023d47f231e024c8ef81af0afe1e04943402d800a0d34abf808f000a151c09580a928fe0bbc67a816301ca22fc40d8d3b0fbe0046008942e801b1984a3f8215000a151c095947f041e003410690071f623e9c2bf808f048e52cc14a821d0035003600682ef000a151c093812b015233d40b1836b01ca22fc40d8d3b0fbe02dc008c21704850036002831f0a8e019c04782470ae200b4a7f8388800b51fc00882770256023c1238005041e08340068fa722aa46dc0238e6b0fa61e5c865400d802209dc002831f041a083c009812b03ba0034048407ba8fe09cc04082be801b0044002831f0026077403d820d04ee083c04782470ae200b418c812b054a0af404380ab0102003404b8fce815751fc8f691cf012f1b5436883410c561d62043c381011e492c9638dd30682021c1398fd102ee096c3aa4091a8fe3e4c8a1808121d10016330801104ee024414a808f048e04ac04b80052ab602aca59927b22865c1c95540aba8fe4754874970723c5025e03d801104ee51fc0488295025645548db90d30b3246dc0b380052ab6233c2e04091811e09dc095947f002615c40a580911ba601fa048d18f24b20216158830e80f7004403d8689024e04ac338957b0152042c03c86b328e901e603c80a880f701ec10682110dbe0042040c08f048e1664667407b802251fc3308215063e023c0018247015e00b6a3f9209012600dc095918f23be5e043958e6a8043018ca124011815251fc6a982ef002201ec0168081165e242c28e86f51a5e512c01082150b621aac4ad8d3b0292509c1194021965e02a43b589d1139a0bbc181808514de004c67a8c3500420ba4a10966d020e02dca13818f018601a440c821719ba1f4448695ec810b0c0c59782ef037602a43b589d1139a0d3467a8021284259b4a1d8107016e509c4108819031e030c034821719ba1edc405816f121a0caa040c02d076901fea178082805b0bbc6a980a900ce023c67a82470059004605482ef1aa606ec093801100ce23cc67a802d889a171a008c0fd024e04ac6a982ef037602a4016834d273a044428d8d4d1a5e056c008402da8fe04ac09382ef015233d41b5911523be00dc187811b005901ee6a982ef037602a49ea94c919ea11344764079962206dc6784073859a0a5c009406d85a20a740094063810610ac02d40618c62036c3f0405f855e014e16a801280830d341ab8a6f002500ae3af852106ea102445e88e32831004e01580130082017c244805280bf087400940538026151c3208389019638bc84b404180260104abf81c88083004c2a3805f00820874b2d80cc8083018c02f80530026087403080410026151c036896d2c660c24570406d8b7201040dc8c3915d60c241a3836d1e424674384935910410186009805300c601042dc91150d7201845bd406380be1ae402080530026151c0938c8512da13b41158061191d017e0098547043a1904009854700be014c09385b90082014c0dc893b0026151c03184772b89018e00985471709017e029805f00da16e4009804100a606e449d854700c6032a036c0530082004c10e8ae714be11dc62f405f8026151c10e864080a7014c02f80a880c711dc0094061862e071c7838ab10dc22b8c03e815d1cc9017e009821d0102072403180410026151c02f876300c1018e033806d09da018a036c6c500250186b3680f880830104029d57f00250106009854709720724020821d0586146429081ff05a6202424484a709da12b2020c06d0026151c25c802b092218041b580fb1001004e0158013092201840208f3f11da04741a68b5f00a6000c320816116e1014e18185268083004c030807300822df4287851316f201d427b852509f501060298073298e0104009947b124d01ce02081c90026018449384ef02622ddc9ed807506fe144ca968b7c80a7010400989032fba20fc493404180260c8c3df89032fba17744be40138056004c036807300c2010404087b111fe017c029920901561bd4a638f888083004c03980610362010409b80a880830224b7180aa80270184039804124120724275801300f201fc03d876b010a0244076847518f6031ca1d802a8123010403d8079010a04c403c807f008201cc03094c71406328c27283cb13ce00ac63e88ff15d5021603992091db6531c50181fa802701ec03980412412004c3018c5f00ba1abcadb407980e6010490481c9275e01e4064407f80f601cc256807f012e0b0a03fc0130c060b4c03d84ad00e6010490480610b764f1439485610382)))) (q (q (ReplayFast.packedGroup 6 0x1ae4a3f80170c7e004c8119073054a40f2012c01100021984010820d1922095c00280150d72100c35f8f731efe0c741a1831700360dfc38e822901c900863308001002251fc10a8067008e00140008661002213b400a86cb00424284012803311f6408a012c66100020092019c0050d9640f2010c0050d961b0c85d86b928fe18fc261902320e60a6c010915304fa46b2010c101053647c472085850f4e5d4c96040018cc20044a3f80210cfe00042824021804200442d08551047200cc04b83ff092d00ce00a832f04ae51fc10a80210022360c18e8343028e004c1c4837f0ab2039c38f82290d2214ea010c01528fe008410a802988b20292010d47f0cfe14143a093b301fd005600a820d000a19844958091007202aa00ac66100220084b0080150b410086008866100420b0401540218cc20044010820d005200ae01987f4805300841068661002200a404980c901320112014c021041a198400880290b4251fcb9f8459285e0432014c021041a1984008823d0aa25cfc0228b7280431984002840725a9005e165809e802b08f42a84011802200541b5812706c6004c1a68a6e802b00441a68041002a001435c8247002e0d542b1957b050e00840708f0f0e02095c346877d00c6037c2cf90628043004412380150082005cabd856306aa00840e183b08043049c67786e702c602a40028cf12cee1c4435f835a802f005c06e803e802f151c02d844101061174678800501521d9435c89ab0db22c44192801719de053cb7c8513110a221c1ad973126f2518443987df0e6a18640608501011627d200bc5470041004602080050d72005c054947f002200ac2a38cf1010650bc10b80291622518c2898cef00c651e422140298a8e016c041948301ba00a2015c005002a00440208163024e00ac03c8cf10106016c0888cef02b650fc25b95f08057049c00a80110082058c054821d16221f7401580bd19d5004603081270a8e02a400286b9002e01044b0881b0fbe0054a3f80110105018600a80a9000a1ae400b80608083005400286b9002e02a41098041069e151c093806186d6573440f88b91036231c091863a8083084c020836906d60d44145812701ba1082020d47f0152005410980050d72005c9e9881f11725d041b0942f042e206c3ef8242802b001435c8017015251fc09585470106016ca178217002a520c06e8041069e084c1bd8421037a0182020c12b01ba151c0548163008233c46a48cd900c324c4b17404182560374054800509d600a401f85c706a2019cb718cd6807f01046644029807e3324677944910261e8401480e2807f02a42e3802980ce0ed200ad47f0256151c041942f042e016c05486030c02001435c80170216034400a8b11165658bc2e385d311da2064061806909d6202c0388b2702621e540768d8710fe14a4a248b070452035200ac0050d72005c09580d10a8e042c041845d00b602a43018765048e51fc0768029002a33c44e489c501de35042e385d3020e2074410818f0322030c03488670f6e05bc01f83cb1076041403086eb209500fe34e84d702061e0a00ac0290256151c02d80ed000a1ae400b80d128fe020ca1780a928c602b437a88ef00c6037c2859425033252342b383eb1d5600542a640298256151c02d80ed000a1ae400b80d1021651fc041845d0152180c12380bf08a611540318469085a04d4753802928c6144c6778cb12c5e171c2e9881d209a064437587fb29e220ec84d4029815251fc67885c700ce036401f8028817f04ac2a380050d72005c068808301521d943ec80f307c651e40758cf11392271405f40eb825603b400286b9002e0344054876528c6144c67789c1138602fe2e385d3020e02fc061806901d503b61a68a6f186902fe095854700b6001435c801701a2042ca3f8083285e085c054962f0b8e174c1b488211032206c0c780c300d21edc40587df02de08fc0768d492892336411382290052158405f40ed839a0da400280a90eca041c3c5844b1386045a068c5470d720d3c109828b11da144c2f7837b0dea018ca1a402d863a004a00bc247089a005c148400da8fe1554964815718d500160068323000a00b4043c7bf0bb900b600680072da90016016821101a21fd40069209000a0ff4043820d1b4a31c2068c02d0072023c10680ab012100b6068802d001a482407694f32d3a004a076c00d29fe13ec02d40d1801a034422c80ff29fe38ba068c005006619843fa402d800a00b4068973f0066198404940d199c601140a8402d831a0012006c02d001a051203fc379002500360478005005a03442a3820f00fe095c18e8013001a0d0c18b80cd06fe0ccc073871f131208a437b80e50326169409d906281cb1c7c4c48547020a039483140e79d8e100c71340e58e3e164427340d5878a1584266407fa8fe01fa066c0cd006d0346006802d000a03441078343063a006c1c480cc801b00140688343063a0032068c02d0289033620180928193024cb008329006500360068012812f3efc2a885a107fa266a016c097011e0014a3f807d005a0f3c000c74127660002016c211000a03244b980c9005a0844106800528fe03440668333277e0352066c097005a0e149cd854701990356047825504ae01f410683330676089c9a286b1038e0fcc06a848106f2199c009925d23260ac409240d5811e) (q (ReplayFast.packedGroup 6 0xcc83982a52045012600b80488067023c12380051bd6055a014c01707fe100cbdf400d8406083c0068013002e48bc0118065080600bc00e400d8052083c10180330026005c002922f0046100c032800d120d019600b8065056e0922032c01700c901867b382a51ed9016600b80052951015e00b80051f5a3e0a019c033000e080c0028317271a50ac02ac389011e01641bf4033800e16440028033011e01e412b82092d0200f2019c079006500fe00b8005234500f6000802480731c7438f848103ae139c2d28152806702dc06b40258712023c1bf871d0e3e08a42738bb48047005c0028037056e0a7c7c24021a1ce0a948e640078026080c10784f5002e001c0028ec71c4e141c07382a70d7e020486c40178cc2001400b801ba8fe085200bc31700aa005c02b801b000a581c0118138802f005c0108057055e004a010c01700ae19841018013000a0ae401b8093061e033401782bd23c2007608e8156802f015402b80130042006c047805500ae04cc01e8203003a005c6e18b510226132200ec0572f8d006e02b80130072007400d818b056e41e200dc03900ae004c330801b01260adc811401b806601542c8803900ae080c01281a90daa1b4418c96070046006c6cc8ce280370604002803f00350096019868900aa00e402b8005004a0184006c00d011d01860c08203000a330401fc01312ba403c15b904880730154019863f000a276a019c03300ae004c15c8d3e8067198402b80130066408c15e90ba806701a402b8203011e091c01c803305ae0154030803f00de061a01fc3ef000a4b24330803f0f861f2c9738797080a01c418881ef1f65018603480570406023c123803900660b5c1f7866109ea004c002806b00c201be27084c880d70af400292c90cc200fc3e192e700d500ce1f780052592015433084f5002601dc030803f0f961e5c03d803300dd01ee00292c90cc20fbc27a8061007e1f2c3cb801300f6101403897ca807301a418b806900ae0cd403b80b70106151c01c407b8f864b9c0098005057a5f2c735900e80f3151c38d40778666398a038c9071be6479a037c507000a03a442591ea80d70014be58e55201d01a602a80570042004a02bc31d0075015602a97b100760b1c2664055800a4b2a01dc005028900e6bc68388802b0fbc01d4007857a4352002c089000e004c033820d002a001400782c10519001600080150cfe02641068ae3000a08441028067011e00e4789824524ba568201dc0010509001600a820d000e004c03386b9000a00ec00e818b048a1bfc33082b72a62024c3e58d89105e494c44980b48077083400382110075005610680070026019c00a800f05320ac4146801d00aa18fc8094055800e004c033800f010e007201dc96b0bb9005600a82112ab605340338001040a078c3e5882f0072015412240398002001c00982b116e2176cb888124802b001c0098015003a138a00ac0070bba1a2435c8005000e004c033828d002a4e541224015800e004c0338014803b0aac0424015850a0a341224007841a02241088067000e151c00a803b001e00e4a8e8da5043a37a4a3586cd011e0814a17801c80730844003801500ce003c21b8de9043a369423b801d8002176c19e80f90ab6193c30e80c7280617141e68bd6802b001c0e3821d002a151c047807d040a043406d942f0d9a007403986651eb200e202ad08507fa015200ac015000d00e6039820500ee01f404786b1007200442d58749113100e6047812f05fe278c5a840159bd2071c9d9864b163201a421f400780b6001c1028067001e08440478da503ea00e42c886930d0a2b8c00a853104be015c3fe81ae80af023c05783848073001c036808f040a020c18984c9020a5c441f04007800e023c102803901060c4c05594b0800f001c108955b052a05340f287cb105e11040338001011e081403e8077048e01ac02b974d105e1eb40a682950d26318c3fe8093061e475c08f818480af0b249df834d00021104349811918c6015c122942b03ea156c5c784351e7e0482035c20500da020c189953f01765c4406540698e7a512a032c30f054a471a031c31d0711017622d805c80c35d7c0c382730d7e01ea02cc71d00121c7c344859109864e34b5189410452089c12a82570cbe162c83183c300c9011e3498012808b57640094027804e004a01fc4f503c500ae33080450056151c10e802500be0c7400995e9007e16e404e806b06e60162015c045004a04dc394805f063a57a4277916c80030004047402587de04dc2c882c10ce2011433084c32b820514965938d0056004c020854700b6110422980248083069c08a4025a59205141818703298e4e44012804700820a7c15084031f0101060858b17014220743fd804101362c02023c403277101060858b17074220743fd8b010b7213bc0624025808e042c0128041162d011e0b6903d1d7a23c42d74045832e00da020c4ef00de181446a403f857245aa008c01100bd00962a08b5480430a34147401785da0b1405283810712023c14480b101a6405a00ac1bf09ee0d0c0a140119b5e01ca006c247001900063308001002a0044010820d004a3dec1ff92e92142005c85d803f052a0b1483990230ca2040486687ab0f5a1f24464957328b246da01fc20d1ef60ffc85080172176004c81e8033857a408a00bc20d000a) (ReplayFast.packedGroup 5 0x912006c00d0029006603681452ea2004e00c80132e221ac43a780ce801b0c3c049800b006a0032001c295000500ae14a85dc8053023c14a8290804b22640474023852a17b2010d6b3011d007e1cb808e80270c54009401d9786004a00cc2830025005e14a8182800b00148be4015800a45d2006c0052299002e00286d6801329fc003c20d06460024003821d037e00040534009800a002c006955b027e1544003802d052a080c61a8008801b002c006832300550036002808d000e26bc016400b805a0a5400583ab012a002c003938d064600b414a83891c1a1a4401e400b899a0c5c191802d052a002c31f97c680174e3418b83230406001c000802d052a002c26185910032200c4ac80250b22510c9c680150d06164402d8083078e114c29680390aa5002e0028203005a15a4073800a800f08341da80068013001436b8037229a10541dd4007802e0024006820307de00b414a92cb271a023c123800706b25ec49d440178012080c1f7802d052a023c3208247000d00260068417005a0a5400b8389014a11d41bf85590dee56cc38f80090b660fb49c6813b1c19005e0068417005a005c03182950e3a1c7c2d992cb0e3e1a242a384c70d22158433385df0bd218a402e40178406005a005c00b011d00661c4871d001207e41bf4017800a10e2006c005040600b414a92cb13b6510c9c6800d0b22130c0478055011a129402083590a8e043c9d482572c0e006400f83bf0b3601340514015a71e0e0a006c08f04060fbc0028569005a0a5400589f10119002e002824728860a54236838906fe1d0438183250172226417e80b31c4e3b1c0ab90bf22961f3c8ab4007800a1b5c01b8031000a024c01b81572299001601d831d0076080c1078013000a008c00980170cf6100c0178013003a0192002c029041e0034aad82030606004c00b8005039a029409f808f0882091c003803f00ae0164019859902520e8c22a83fd2a2a3bfc407956b104e20bc2fb863725ce4c0c3dd8e4703de09c434d800b009e012c7e582e70846552c3ff400780520294220800d0406083c0098017000e5efc00a8eff10621e644908020802b004c00b80152f7d001e014808f048e02942208005001a04fc107955b000e080c009804900c2545475a8001082a105c22a8043054a43a487290e10472377486b90e3065e5c5412a881100d2136426d8481202e0e22034c663098240440bb857a8087005c86c8e910086472a030c0130406003404782470092001409f801702ae437a024c005027e005c1f784010002205486f4029801a080c1078013002e001401480608067005c00288608053004c00b80290092))) (q (ReplayFast.packedGroup 3 0x246c090979e801f00440038205000601f40338001000a55045da94d11722004c00784c68027534437b801709760a74010871f0d22139a008c007040a000c000800500a25dd4309800c8007001436f896b063600ac006807315c6000c0df8022800b0014016859c800b00b40a2802d000a071c370820500fa1b740e38b1915c60074009805300e60044332801f0e920092009c21d0a8e0e14adf8024800b01140168145000a0814016804700be01fc00c4005804e0004102801300ce00b4002805100e90016000802f000a2e3c2778baf27ba2fb2017c00117422ee49ee8126802700b40094007841e001a002c00507fa) (q (ReplayFast.packedGroup 1 0x1c29f8089040a0054005800307fa00a2000c0070b3a002400381450022001c1028003000200347528a88801b001c102800300020014007800d135e) (ReplayFast.packedGroup 0 0x661000e006c0028001043a151c30997750126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36857 : (runProg 6 (evenMask 217) (s36857,get4 s36857 0) p36857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [18, 24] [30] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h44 h74 h76 h82 h84 h86 h88 h96 h104 h106 h110 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z6860,(R u1 Z3 1)⟩,⟨Z969,Z4718,(R Z7432 u118 118),Z969⟩,⟨Z1834,(R Z5454 u96 96),Z1834,Z1834⟩,⟨Z2768,(R (R Z6086 u6 6) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u84 Z183 84),Z3747,(R Z6976 u6 6),(R u84 Z183 84)⟩,⟨Z1262,(R Z4857 u96 96),Z7689,Z1262⟩,⟨(R u104 Z2063 104),Z5563,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z2994 106),(R Z6223 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R Z7104 u74 74),(R u1 Z414 1)⟩,⟨Z1393,Z5125,Z1393,Z1393⟩,⟨Z2319,(R Z5722 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6531,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4416,(R Z7237 u82 82),(R (R Z722 u74 74) u110 110)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5337 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),Z5828,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R (R Z6731 u74 74) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R (R (R Z6897 u6 6) u74 74) u110 110),(R u65 Z26 65)⟩,⟨Z1046,(R Z4785 u86 86),(R Z7486 u118 118),Z1046⟩,⟨Z1893,Z5473,Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z6110 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R Z6998 u6 6),(R u65 Z237 65)⟩,⟨Z1294,Z4878,Z7738,Z1294⟩,⟨(R u104 Z2079 104),Z5585,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u63 Z3031 63),Z6263,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4142,(R (R Z7126 u74 74) u118 118),(R Z484 u42 42)⟩,⟨(R u76 Z1436 76),(R Z5147 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2368,(R Z5751 u96 96),Z2368,Z2368⟩,⟨(R (R Z3224 u110 110) u118 118),Z6572,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4502,(R (R Z7263 u82 82) u118 118),(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),(R (R Z5363 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z5872,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z6755 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R (R Z6916 u6 6) u82 82),Z88⟩,⟨(R (R Z1099 u6 6) u24 24),Z4807,Z7609,(R (R Z1099 u6 6) u24 24)⟩,⟨Z1924,(R Z5521 u96 96),Z1924,Z1924⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6140 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3837,(R (R Z7038 u74 74) u82 82),(R u15 Z302 15)⟩,⟨Z1311,(R Z5076 u86 86),(R Z7840 u118 118),Z1311⟩,⟨Z2135,Z5643,Z2135,Z2135⟩,⟨Z3086,Z6303,Z3086,Z3086⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z4278 u86 86),(R (R Z7169 u74 74) u110 110),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1492,Z5168,Z1492,Z1492⟩,⟨(R u44 Z2466 44),Z5775,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3250 127),(R Z6622 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4569,Z7296,(R u79 Z786 79)⟩,⟨(R u106 Z1752 106),(R Z5382 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2671 u20 20),Z5995,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R Z6791 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R Z6936 u6 6),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4825,Z7646,(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1990,Z5543,Z1990,Z1990⟩,⟨(R u113 Z2943 113),(R Z6172 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3877,(R Z7060 u74 74),(R (R Z374 u6 6) u24 24)⟩,⟨Z1356,Z5102,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z5676,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),Z6440,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4338,(R Z7199 u82 82),(R u79 Z658 79)⟩,⟨Z1510,(R Z5314 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z5792,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6707,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z886 u20 20),Z4618,Z7352,(R Z886 u20 20)⟩,⟨Z1808,(R Z5411 u86 86),Z1808,Z1808⟩,⟨Z2700,(R (R Z6032 u6 6) u74 74),Z2700,Z2700⟩,⟨Z3531,(R Z6827 u118 118),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3587,Z6882,(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z4753,Z7436,(R u84 Z1004 84)⟩,⟨(R u104 Z1850 104),(R Z5459 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2773,(R Z6091 u6 6),Z2773,Z2773⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3760,(R Z6981 u6 6),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1273,Z4862,(R Z7701 u110 110),Z1273⟩,⟨(R u104 Z2067 104),Z5573,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u106 Z3003 106),(R Z6230 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z429,Z4010,(R Z7108 u74 74),Z429⟩,⟨Z1401,Z5129,Z1401,Z1401⟩,⟨(R Z2344 u110 110),(R Z5730 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3194,Z6539,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R Z4426 u96 96),(R Z7242 u82 82),(R u15 Z728 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5342 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2550 49),Z5855,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R Z6737 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z6901 u6 6) u82 82),(R u65 Z34 65)⟩,⟨Z1064,(R Z4789 u86 86),(R Z7576 u118 118),Z1064⟩,⟨Z1897,Z5484,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6121 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z277,Z3800,(R (R Z7007 u6 6) u118 118),Z277⟩,⟨Z1298,Z4889,(R (R Z7764 u110 110) u118 118),Z1298⟩,⟨Z2083,(R Z5599 u96 96),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6280 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R (R Z7133 u74 74) u110 110),(R u15 Z531 15)⟩,⟨Z1465,Z5152,Z1465,Z1465⟩,⟨(R Z2373 u42 42),Z5756,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6587 u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4518 u96 96),(R Z7269 u82 82),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5368 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z5955 u6 6),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,(R Z6763 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R Z6921 u6 6),(R u1 Z92 1)⟩,⟨Z1141,Z4812,(R Z7629 u110 110),Z1141⟩,⟨Z1941,Z5530,Z1941,Z1941⟩,⟨Z2912,(R (R Z6154 u74 74) u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R (R Z7043 u74 74) u82 82),(R u15 Z314 15)⟩,⟨Z1321,(R Z5080 u86 86),Z1321,Z1321⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R Z5653 u96 96),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨(R u44 Z3090 44),(R Z6334 u110 110),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4298 u86 86),(R Z7173 u82 82),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1497,Z5181,Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z5779,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4575,Z7322,(R u79 Z793 79)⟩,⟨Z1761,(R Z5388 u86 86),Z1761,Z1761⟩,⟨Z2681,Z6006,Z2681,Z2681⟩,⟨Z3493,Z6809,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z154,Z3725,(R (R Z6944 u6 6) u118 118),Z154⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4836,Z7657,(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2004 104),Z5548,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R Z6190 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3881,(R (R Z7066 u74 74) u118 118),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1366,Z5106,Z1366,Z1366⟩,⟨(R u44 Z2247 44),(R Z5708 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3128 63),Z6454,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,Z4354,(R Z7218 u82 82),Z678⟩,⟨Z1514,(R Z5319 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z5805,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z6714 u6 6) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z917,Z4646,Z7374,Z917⟩,⟨Z1814,(R Z5415 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z6043 u6 6),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,Z6831,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R (R Z6886 u6 6) u74 74),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4759,Z7443,(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z1857 104),Z5464,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2777,(R Z6098 u6 6),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z212 1),Z3764,(R Z6986 u6 6),(R u1 Z212 1)⟩,⟨Z1286,Z4866,(R Z7710 u118 118),Z1286⟩,⟨(R u104 Z2071 104),Z5577,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u106 Z3008 106),Z6241,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4030,(R Z7115 u74 74),(R u65 Z450 65)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5138 u96 96),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2351,(R Z5741 u96 96),Z2351,Z2351⟩,⟨Z3198,Z6559,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4462,(R Z7247 u82 82),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z5863,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,(R Z6745 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z6906 u6 6) u82 82),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z4794 u86 86),(R Z7586 u118 118),(R Z1072 u86 86)⟩,⟨Z1906,Z5504,Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R Z6128 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z291,Z3817,(R Z7024 u6 6),Z291⟩,⟨Z1302,Z4896,(R Z7791 u110 110),Z1302⟩,⟨(R Z2105 u42 42),Z5612,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6286 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4186,(R Z7142 u74 74),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,Z5156,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5760,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6594 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4534 u96 96),(R (R Z7287 u82 82) u110 110),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5372 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z5963 u82 82),Z2647,Z2647⟩,⟨Z3451,(R Z6777 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R Z6926 u6 6),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),Z4816,Z7633,(R Z1154 u24 24)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5534 u96 96),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u49 Z2921 49),(R Z6159 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3860,(R (R Z7050 u74 74) u82 82),(R u79 Z334 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5085 u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u44 Z2191 44),(R Z5659 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3101,Z6402,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),(R Z4308 u86 86),(R (R Z7184 u82 82) u110 110),(R u15 Z630 15)⟩,⟨Z1502,Z5186,Z1502,Z1502⟩,⟨(R u49 Z2514 49),Z5783,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z6690 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4583,Z7331,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,(R Z5396 u86 86),Z1786,Z1786⟩,⟨Z2687,Z6019,Z2687,Z2687⟩,⟨Z3500,Z6817,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3732,(R (R Z6967 u6 6) u110 110),(R (R Z165 u12 12) u20 20)⟩,⟨Z1239,Z4845,(R Z7665 u118 118),Z1239⟩,⟨(R u104 Z2010 104),Z5554,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2965,(R Z6199 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),Z3885,(R Z7072 u74 74),(R u88 Z391 88)⟩,⟨Z1377,Z5111,Z1377,Z1377⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z5713 u96 96),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3151 127),(R Z6486 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4374,(R (R Z7225 u82 82) u118 118),(R Z693 u6 6)⟩,⟨Z1518,(R Z5327 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2537 113),Z5810,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6720 u6 6),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4682,Z7412,(R Z940 u20 20)⟩,⟨(R u44 Z1820 44),(R Z5420 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2745 113),(R Z6063 u6 6),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,(R Z6837 u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z6891 u6 6) u74 74),(R u65 Z21 65)⟩,⟨Z1025,Z4764,Z7458,Z1025⟩,⟨Z1871,Z5469,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R (R Z6104 u74 74) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3771,(R Z6991 u6 6),(R u65 Z226 65)⟩,⟨Z1290,Z4871,(R (R Z7728 u110 110) u118 118),Z1290⟩,⟨(R u104 Z2075 104),Z5581,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3018,Z6252,Z3018,Z3018⟩⟩,⟨⟨(R Z480 u12 12),Z4046,(R Z7119 u74 74),(R Z480 u12 12)⟩,⟨(R u84 Z1429 84),(R Z5143 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2358,(R Z5747 u96 96),Z2358,Z2358⟩,⟨Z3202,Z6566,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),Z4482,(R Z7254 u82 82),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),(R Z5359 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z5868,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z6751 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z6911 u6 6) u82 82),(R u65 Z62 65)⟩,⟨Z1083,(R Z4798 u86 86),(R Z7595 u118 118),Z1083⟩,⟨Z1919,Z5513,Z1919,Z1919⟩,⟨Z2870,(R Z6134 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R Z297 u86 86),Z3829,(R (R Z7034 u6 6) u118 118),(R Z297 u86 86)⟩,⟨Z1306,Z4903,(R (R Z7813 u110 110) u118 118),Z1306⟩,⟨(R u106 Z2112 106),Z5616,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R Z4266 u86 86),(R (R Z7150 u74 74) u118 118),(R u79 Z556 79)⟩,⟨Z1481,Z5161,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5765,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z6600,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4550 u96 96),(R Z7291 u82 82),(R u15 Z766 15)⟩,⟨Z1735,(R Z5378 u86 86),Z1735,Z1735⟩,⟨Z2664,Z5983,Z2664,Z2664⟩,⟨Z3458,Z6783,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z6931 u6 6),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),Z4821,(R Z7641 u118 118),(R u88 Z1162 88)⟩,⟨(R u104 Z1963 104),(R Z5539 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2930 49),(R (R Z6164 u74 74) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R Z7055 u74 74),(R u79 Z344 79)⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨Z2229,Z5668,Z2229,Z2229⟩,⟨(R Z3118 u108 108),Z6414,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4322,(R Z7190 u82 82),(R u79 Z647 79)⟩,⟨Z1506,Z5190,Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z5787,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z6702 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4602,Z7344,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,(R Z5407 u86 86),Z1791,Z1791⟩,⟨(R u84 Z2691 84),Z6026,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3519,Z6821,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3741,(R Z6971 u6 6),(R u76 Z176 76)⟩,⟨Z1254,(R Z4853 u96 96),(R Z7684 u110 110),Z1254⟩,⟨(R u104 Z2059 104),Z5558,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2989 u42 42),(R Z6210 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 Z397 104),(R Z3911 u86 86),(R Z7081 u74 74),(R u104 Z397 104)⟩,⟨Z1388,(R Z5116 u96 96),Z1388,Z1388⟩,⟨Z2303,(R Z5717 u96 96),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6495,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4410,(R Z7230 u82 82),(R Z718 u74 74)⟩,⟨Z1533,(R Z5331 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2542 49),Z5814,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R (R Z6727 u6 6) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u84 Z950 84),Z4702,Z7423,(R u84 Z950 84)⟩,⟨(R u44 Z1827 44),Z5429,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2761,(R Z6070 u6 6),Z2761,Z2761⟩,⟨Z3574,(R Z6846 u118 118),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R Z6872 u118 118),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4726,Z7433,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u44 Z1838 44),(R Z5455 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,(R (R Z6087 u6 6) u110 110),Z2769,Z2769⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3756,(R (R Z6978 u6 6) u110 110),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1264,(R Z4858 u96 96),(R Z7693 u110 110),Z1264⟩,⟨(R u104 Z2064 104),Z5564,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z2997 106),(R Z6224 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R (R Z7105 u74 74) u118 118),(R u1 Z415 1)⟩,⟨Z1394,Z5126,Z1394,Z1394⟩,⟨Z2338,(R Z5723 u96 96),Z2338,Z2338⟩,⟨Z3177,Z6534,Z3177,Z3177⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4417,(R Z7238 u82 82),(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1549 u96 96),(R Z5338 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2547 49),Z5833,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R Z6732 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z6898 u6 6) u74 74),(R u65 Z28 65)⟩,⟨Z1048,(R Z4786 u86 86),Z7567,Z1048⟩,⟨Z1894,Z5477,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R Z6112 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R (R Z6999 u6 6) u118 118),(R u65 Z239 65)⟩,⟨Z1295,Z4879,(R Z7739 u118 118),Z1295⟩,⟨(R u104 Z2080 104),Z5586,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u63 Z3037 63),Z6264,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4146 u96 96),(R Z7127 u74 74),(R (R Z485 u12 12) u42 42)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5148,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2369 u42 42),(R Z5752 u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3225 u118 118),Z6578,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4506,(R Z7264 u82 82),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5364 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z5882 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R (R Z6760 u82 82) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R Z6917 u6 6),(R u1 Z89 1)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4808,Z7611,(R (R Z1100 u6 6) u24 24)⟩,⟨Z1929,Z5522,Z1929,Z1929⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6146 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3842,(R (R Z7040 u74 74) u82 82),(R u15 Z305 15)⟩,⟨Z1314,(R (R Z5077 u86 86) u96 96),(R (R Z7849 u110 110) u118 118),Z1314⟩,⟨(R u106 Z2170 106),Z5648,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u44 Z3087 44),Z6310,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4282 u86 86),(R (R Z7170 u74 74) u118 118),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1494,Z5178,Z1494,Z1494⟩,⟨(R u44 Z2467 44),Z5776,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3251 127),(R Z6623 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4571,Z7298,(R u79 Z788 79)⟩,⟨(R u106 Z1753 106),(R Z5385 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2672 u20 20),Z5996,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3488,Z6806,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z6937 u6 6),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4827 u96 96),(R Z7648 u110 110),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z1999 u40 40),Z5545,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6174 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3878,(R Z7062 u74 74),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1361,Z5103,Z1361,Z1361⟩,⟨(R Z2238 u108 108),Z5679,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6442 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4346,(R Z7201 u82 82),(R u79 Z659 79)⟩,⟨Z1511,(R (R Z5316 u86 86) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2528 113),Z5802,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6708,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z887 u20 20),Z4630,(R Z7360 u118 118),(R Z887 u20 20)⟩,⟨Z1809,(R Z5412 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R (R Z6034 u6 6) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z6828,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z6883 u118 118),(R u1 Z8 1)⟩,⟨(R u84 Z1006 84),Z4754,(R Z7440 u110 110),(R u84 Z1006 84)⟩,⟨(R u104 Z1851 104),(R Z5460 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2774,(R Z6092 u6 6),Z2774,Z2774⟩⟩,⟨⟨Z194,Z3761,(R Z6982 u6 6),Z194⟩,⟨Z1282,Z4863,Z7702,Z1282⟩,⟨(R u104 Z2068 104),Z5574,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3004,(R Z6231 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),Z4014,(R Z7109 u74 74),(R u65 Z446 65)⟩,⟨Z1407,Z5134,Z1407,Z1407⟩,⟨(R Z2345 u110 110),(R Z5731 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3195,Z6546,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),Z4434,(R (R Z7244 u82 82) u110 110),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5343 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z5857,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,(R Z6738 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R Z6902 u6 6) u82 82),Z35⟩,⟨Z1069,(R Z4790 u86 86),Z7577,Z1069⟩,⟨Z1899,Z5486,Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R Z6122 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z282,Z3811,(R (R Z7012 u6 6) u110 110),Z282⟩,⟨Z1299,Z4890,(R Z7766 u118 118),Z1299⟩,⟨Z2095,(R Z5604 u96 96),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z6282,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4174,(R Z7134 u74 74),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1468,Z5153,Z1468,Z1468⟩,⟨(R Z2374 u42 42),Z5757,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6590,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4520 u96 96),(R (R Z7270 u82 82) u118 118),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5369 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5959 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z6764,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R Z6922 u6 6),(R u1 Z100 1)⟩,⟨Z1142,Z4813,(R Z7630 u118 118),Z1142⟩,⟨(R (R Z1946 u6 6) u40 40),Z5531,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u49 Z2914 49),(R (R Z6155 u74 74) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3849,(R (R Z7044 u74 74) u82 82),(R u15 Z317 15)⟩,⟨Z1327,(R Z5082 u86 86),Z1327,Z1327⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5654 u96 96),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u44 Z3091 44),Z6338,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z618,(R Z4300 u86 86),(R Z7175 u82 82),Z618⟩,⟨Z1499,Z5183,Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z5780,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6664,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z811,Z4578,(R Z7328 u110 110),Z811⟩,⟨Z1765,(R Z5389 u86 86),Z1765,Z1765⟩,⟨(R u84 Z2682 84),Z6007,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3495,Z6810,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3726,(R Z6945 u6 6),(R (R Z162 u12 12) u20 20)⟩,⟨Z1235,(R Z4838 u96 96),(R Z7658 u118 118),Z1235⟩,⟨(R u104 Z2006 104),Z5549,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z6194 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3882,(R Z7067 u74 74),(R u88 Z382 88)⟩,⟨Z1369,Z5107,Z1369,Z1369⟩,⟨(R u44 Z2248 44),(R Z5709 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3137 63),Z6455,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z684,Z4358,(R Z7219 u82 82),Z684⟩,⟨Z1515,(R Z5323 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z5806,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z6716 u6 6),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z934,Z4674,Z7396,Z934⟩,⟨Z1815,(R Z5416 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R Z6050 u6 6),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,Z6833,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R Z6888 u6 6) u74 74),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),Z4760,Z7444,(R u84 Z1016 84)⟩,⟨Z1860,Z5465,Z1860,Z1860⟩,⟨Z2778,(R Z6099 u6 6),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R (R Z6988 u6 6) u110 110),(R u1 Z213 1)⟩,⟨Z1287,Z4867,(R Z7719 u110 110),Z1287⟩,⟨(R u104 Z2072 104),Z5578,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u106 Z3010 106),Z6242,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R (R Z7116 u74 74) u118 118),(R u65 Z452 65)⟩,⟨(R u84 Z1422 84),(R Z5139 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2352,(R Z5743 u96 96),Z2352,Z2352⟩,⟨Z3199,Z6560,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),Z4466,(R Z7248 u82 82),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5352 u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5864,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3352,(R (R Z6746 u74 74) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z6907 u6 6) u82 82),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R Z4795 u86 86),Z7587,(R Z1074 u86 86)⟩,⟨Z1911,Z5505,Z1911,Z1911⟩,⟨Z2855,(R Z6130 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z3823,(R Z7026 u6 6),(R Z294 u86 86)⟩,⟨Z1303,Z4897,(R Z7794 u118 118),Z1303⟩,⟨(R Z2107 u42 42),Z5613,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6287 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4254 u86 86),(R Z7144 u74 74),(R u79 Z550 79)⟩,⟨Z1478,Z5157,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5762,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6595 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4538 u96 96),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u15 Z760 15)⟩,⟨Z1712,(R Z5373 u86 86),Z1712,Z1712⟩,⟨Z2652,Z5968,Z2652,Z2652⟩,⟨Z3452,Z6778,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R Z6928 u6 6) u110 110),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),Z4817,Z7635,(R u88 Z1156 88)⟩,⟨(R u104 Z1951 104),(R Z5536 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2926 49),(R Z6160 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R (R (R Z7051 u74 74) u82 82) u118 118),(R u79 Z340 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5086 u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u44 Z2197 44),(R Z5661 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3108,Z6406,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R Z4310 u86 86),(R Z7185 u82 82),(R u15 Z634 15)⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z5784,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6691 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4585,Z7332,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,(R Z5404 u86 86),Z1787,Z1787⟩,⟨(R u84 Z2688 84),Z6020,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3505,Z6818,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3733,(R Z6968 u6 6),(R (R Z166 u12 12) u20 20)⟩,⟨Z1242,(R Z4849 u96 96),Z7666,Z1242⟩,⟨Z2029,Z5555,Z2029,Z2029⟩,⟨Z2978,(R Z6200 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u104 Z392 104),Z3886,(R (R Z7078 u74 74) u110 110),(R u104 Z392 104)⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),(R Z5714 u96 96),(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨(R u127 Z3152 127),Z6490,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4378 u96 96),(R Z7226 u82 82),(R Z695 u6 6)⟩,⟨Z1519,(R Z5328 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z5811,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z6721 u6 6),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z941 u20 20),Z4686,Z7413,(R Z941 u20 20)⟩,⟨Z1821,Z5421,Z1821,Z1821⟩,⟨(R Z2750 u118 118),(R Z6066 u6 6),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3563,Z6838,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z6892 u6 6) u74 74),(R u65 Z22 65)⟩,⟨Z1026,Z4766,(R Z7459 u118 118),Z1026⟩,⟨Z1873,Z5470,Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R Z6106 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R Z6992 u6 6),(R u65 Z227 65)⟩,⟨Z1291,Z4872,(R Z7730 u118 118),Z1291⟩,⟨(R u104 Z2076 104),Z5582,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3019 63),Z6255,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4126 u86 86),(R Z7120 u74 74),(R (R Z481 u12 12) u42 42)⟩,⟨(R u76 Z1430 76),(R Z5144 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2362,(R Z5748 u96 96),Z2362,Z2362⟩,⟨Z3203,Z6567,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4490,(R (R Z7255 u82 82) u118 118),(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),(R Z5360 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z5869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z6752 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R (R Z6913 u6 6) u82 82) u110 110),(R u65 Z65 65)⟩,⟨Z1085,(R Z4802 u96 96),Z7596,Z1085⟩,⟨Z1920,Z5517,Z1920,Z1920⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6135 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z298 u86 86),Z3830,(R Z7035 u6 6),(R Z298 u86 86)⟩,⟨Z1307,(R Z5073 u86 86),(R Z7815 u118 118),Z1307⟩,⟨(R u106 Z2113 106),Z5621,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u44 Z3079 44),Z6298,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4270 u86 86) u96 96),(R Z7151 u74 74),(R u79 Z557 79)⟩,⟨Z1482,Z5162,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5766,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z6618,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4554,(R (R Z7292 u82 82) u118 118),(R u15 Z767 15)⟩,⟨(R Z1736 u42 42),(R Z5379 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z5990,Z2668,Z2668⟩,⟨Z3460,Z6784,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R Z6933 u6 6),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),Z4822,Z7642,(R u88 Z1165 88)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5540 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6166 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,(R Z7056 u74 74),(R u79 Z346 79)⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨Z2230,Z5669,Z2230,Z2230⟩,⟨Z3119,Z6416,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),(R Z4326 u96 96),(R Z7191 u82 82),(R u79 Z648 79)⟩,⟨Z1507,Z5191,Z1507,Z1507⟩,⟨(R u49 Z2524 49),Z5788,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z6703 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z881,Z4606,(R Z7349 u110 110),Z881⟩,⟨Z1796,(R Z5408 u86 86),Z1796,Z1796⟩,⟨(R u84 Z2692 84),Z6027,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3525,Z6823,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3742,(R Z6972 u6 6),(R u84 Z177 84)⟩,⟨Z1256,(R Z4854 u96 96),(R Z7685 u118 118),Z1256⟩,⟨(R u104 Z2060 104),Z5560,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z2990 u42 42),(R (R Z6218 u82 82) u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3978,(R Z7095 u74 74),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1389,Z5117,Z1389,Z1389⟩,⟨Z2304,(R Z5719 u96 96),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6521,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4413,(R (R Z7234 u82 82) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1536,(R Z5334 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z5815,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z6728 u6 6),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u84 Z951 84),Z4706,Z7424,(R u84 Z951 84)⟩,⟨Z1828,(R Z5432 u96 96),Z1828,Z1828⟩,⟨Z2763,(R Z6071 u6 6),Z2763,Z2763⟩,⟨Z3575,(R Z6852 u110 110),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R Z6878 u110 110),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4730,Z7434,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z1845 104),(R Z5456 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2771,(R Z6089 u6 6),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z185 76),Z3758,(R Z6979 u6 6),(R u76 Z185 76)⟩,⟨Z1265,Z4859,Z7694,Z1265⟩,⟨(R u104 Z2065 104),Z5565,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3001 106),(R (R Z6226 u82 82) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4002,(R Z7106 u74 74),(R u1 Z420 1)⟩,⟨Z1395,(R Z5127 u96 96),Z1395,Z1395⟩,⟨(R Z2342 u110 110),(R Z5724 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3185,Z6535,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z726 15),Z4418,(R Z7239 u82 82),(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5339 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2548 49),Z5853,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z6735 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R (R Z6899 u6 6) u74 74) u118 118),(R u65 Z29 65)⟩,⟨Z1049,(R Z4787 u86 86),Z7568,Z1049⟩,⟨Z1895,Z5479,Z1895,Z1895⟩,⟨(R u127 Z2837 127),(R Z6119 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3797,(R (R Z7005 u6 6) u110 110),Z244⟩,⟨Z1296,Z4881,Z7745,Z1296⟩,⟨(R u104 Z2081 104),Z5589,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3045 127),Z6270,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4154,(R Z7128 u74 74),Z512⟩,⟨Z1447,Z5149,Z1447,Z1447⟩,⟨(R Z2370 u42 42),Z5753,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3226 u110 110),Z6579,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4510,(R Z7266 u82 82),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5365 u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z5890,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3410,(R Z6761 u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R Z6919 u6 6),(R u1 Z90 1)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4809,(R Z7627 u110 110),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1930,Z5526,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6147 u74 74),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3843,(R (R Z7041 u74 74) u82 82),(R u15 Z308 15)⟩,⟨Z1315,(R Z5078 u86 86),(R Z7850 u110 110),Z1315⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5649,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u44 Z3088 44),Z6311,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4290 u86 86),(R Z7171 u74 74),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1495,Z5179,Z1495,Z1495⟩,⟨(R Z2478 u40 40),Z5777,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),Z6627,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4573,(R Z7305 u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u106 Z1755 106),(R Z5386 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2673 u20 20),Z5998,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3489,Z6807,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3704,(R Z6938 u6 6),Z139⟩,⟨(R u88 Z1218 88),Z4828,Z7649,(R u88 Z1218 88)⟩,⟨(R Z2001 u40 40),Z5546,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6182 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3879,(R (R Z7064 u74 74) u110 110),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1363,(R Z5104 u96 96),Z1363,Z1363⟩,⟨(R Z2240 u108 108),Z5704,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z6445,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R Z7215 u82 82),(R u79 Z660 79)⟩,⟨Z1512,(R Z5317 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z5803,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6711 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z888 u20 20),Z4634,(R Z7368 u118 118),(R Z888 u20 20)⟩,⟨Z1812,(R Z5413 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R Z6040 u6 6),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,Z6829,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R (R (R Z6884 u6 6) u74 74) u82 82),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4757 u96 96),Z7441,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1854,(R Z5462 u96 96),Z1854,Z1854⟩,⟨Z2775,(R (R Z6094 u6 6) u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z207 1),Z3762,(R Z6983 u6 6),(R u1 Z207 1)⟩,⟨Z1283,Z4864,(R Z7708 u110 110),Z1283⟩,⟨(R u104 Z2069 104),Z5575,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u106 Z3005 106),Z6235,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4018,(R Z7110 u74 74),(R u65 Z447 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5136,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2347,(R Z5739 u96 96),Z2347,Z2347⟩,⟨Z3196,Z6547,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),Z4438,(R Z7245 u82 82),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5344 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z5859,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z6739 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R (R Z6904 u6 6) u82 82),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R Z4791 u86 86),(R Z7584 u110 110),(R Z1070 u86 86)⟩,⟨Z1901,Z5487,Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R Z6123 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3813,(R Z7013 u6 6),Z284⟩,⟨Z1300,Z4894,Z7767,Z1300⟩,⟨Z2102,(R Z5607 u96 96),Z2102,Z2102⟩,⟨(R u127 Z3056 127),Z6283,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4178,(R (R Z7135 u74 74) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1469,Z5154,Z1469,Z1469⟩,⟨Z2401,Z5758,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z6591,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4522 u96 96),(R Z7280 u82 82),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5370 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5960 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z6766,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R Z6923 u6 6),(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),Z4814,Z7631,(R Z1150 u24 24)⟩,⟨(R (R Z1947 u6 6) u40 40),(R Z5532 u96 96),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R u49 Z2917 49),(R (R Z6156 u74 74) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R (R Z7045 u74 74) u82 82),(R u15 Z320 15)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5083 u86 86),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R Z5655 u96 96),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨Z3093,Z6340,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),(R Z4302 u86 86),(R Z7177 u82 82),(R u15 Z621 15)⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z5781,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6670,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4581,Z7329,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,(R Z5393 u86 86),Z1770,Z1770⟩,⟨(R u84 Z2683 84),(R Z6015 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3496,Z6815,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3729,(R Z6959 u6 6),(R Z163 u12 12)⟩,⟨Z1236,Z4839,(R Z7663 u110 110),Z1236⟩,⟨(R u104 Z2007 104),Z5550,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z6195 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3883,(R Z7070 u74 74),(R u88 Z385 88)⟩,⟨Z1370,Z5109,Z1370,Z1370⟩,⟨(R u44 Z2250 44),(R Z5711 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3139 63),Z6460,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z690,Z4362,(R (R Z7223 u82 82) u110 110),Z690⟩,⟨Z1516,(R Z5325 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z5807,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6718 u6 6),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z938 u20 20),Z4678,(R Z7397 u118 118),(R Z938 u20 20)⟩,⟨Z1817,(R Z5417 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6054 u6 6),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R Z6835 u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z6889 u6 6) u74 74),(R u65 Z19 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4762,Z7450,(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z1863 104),Z5467,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2779,(R (R Z6102 u74 74) u82 82),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R Z6989 u6 6),(R u65 Z221 65)⟩,⟨Z1288,Z4868,Z7720,Z1288⟩,⟨(R u104 Z2073 104),Z5579,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3011 106),Z6244,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z455 u74 74),Z4038,(R Z7117 u74 74),(R Z455 u74 74)⟩,⟨(R u76 Z1423 76),(R Z5140 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2356,(R Z5745 u96 96),Z2356,Z2356⟩,⟨Z3200,(R Z6562 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z739 15),(R Z4470 u96 96),(R Z7249 u82 82),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5353 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z5865,Z2594,Z2594⟩,⟨Z3355,(R Z6747 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z6908 u6 6) u82 82),(R u1 Z44 1)⟩,⟨Z1075,(R Z4796 u86 86),Z7588,Z1075⟩,⟨Z1912,(R Z5510 u96 96),Z1912,Z1912⟩,⟨Z2859,(R Z6131 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z295,Z3826,(R (R Z7031 u6 6) u110 110),Z295⟩,⟨Z1304,Z4899,Z7805,Z1304⟩,⟨(R Z2108 u42 42),Z5614,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6288 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4258 u86 86),(R (R Z7148 u74 74) u110 110),(R u79 Z551 79)⟩,⟨Z1479,Z5159,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5763,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z6598,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4542 u96 96),(R (R Z7289 u82 82) u110 110),(R u15 Z761 15)⟩,⟨(R Z1733 u42 42),(R Z5376 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2655,Z5970,Z2655,Z2655⟩,⟨Z3455,Z6781,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z6929 u6 6),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),Z4818,(R Z7639 u110 110),(R u88 Z1158 88)⟩,⟨(R u104 Z1954 104),(R Z5537 u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2927 49),(R (R Z6162 u74 74) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R (R Z7052 u74 74) u82 82),(R u79 Z341 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5087 u86 86),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u44 Z2198 44),(R Z5662 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3110,Z6410,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),Z4314,(R (R Z7186 u82 82) u118 118),(R u79 Z645 79)⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨(R u49 Z2516 49),Z5785,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3260 127),(R Z6692 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4587,(R Z7341 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1788,(R Z5405 u86 86),Z1788,Z1788⟩,⟨(R u84 Z2689 84),(R Z6022 u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3506,Z6819,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3735,(R (R Z6969 u6 6) u118 118),(R (R Z167 u12 12) u20 20)⟩,⟨Z1245,(R Z4850 u96 96),(R Z7682 u110 110),Z1245⟩,⟨(R u104 Z2057 104),Z5556,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2986 u42 42),(R Z6202 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z3895,(R Z7079 u74 74),(R u88 Z393 88)⟩,⟨Z1383,Z5113,Z1383,Z1383⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),(R Z5715 u96 96),(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨(R u127 Z3153 127),Z6491,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,Z4390,(R Z7227 u82 82),Z705⟩,⟨Z1520,(R (R Z5329 u86 86) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z5812,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6722 u6 6),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u84 Z948 84),Z4694,Z7420,(R u84 Z948 84)⟩,⟨Z1822,Z5423,Z1822,Z1822⟩,⟨Z2755,(R Z6067 u6 6),Z2755,Z2755⟩,⟨Z3566,Z6839,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R (R Z6893 u6 6) u74 74),(R u65 Z24 65)⟩,⟨Z1027,Z4767,Z7465,Z1027⟩,⟨Z1874,Z5471,Z1874,Z1874⟩,⟨(R u63 Z2814 63),(R Z6107 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z6993 u6 6),(R u65 Z232 65)⟩,⟨Z1292,Z4874,Z7731,Z1292⟩,⟨(R u104 Z2077 104),Z5583,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u63 Z3024 63),Z6256,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4130,(R (R Z7124 u74 74) u110 110),(R (R Z482 u12 12) u42 42)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5145 u96 96),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2363,(R Z5749 u96 96),Z2363,Z2363⟩,⟨Z3210,Z6570,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),Z4494,(R Z7257 u82 82),(R u79 Z744 79)⟩,⟨Z1629,(R Z5361 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z5870,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R Z6753 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R Z6914 u6 6) u82 82),(R u65 Z68 65)⟩,⟨Z1094,Z4803,Z7602,Z1094⟩,⟨Z1922,Z5519,Z1922,Z1922⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6136 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z299 u86 86),Z3831,(R (R Z7036 u6 6) u118 118),(R Z299 u86 86)⟩,⟨Z1308,(R Z5074 u86 86),Z7816,Z1308⟩,⟨(R u106 Z2115 106),Z5623,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u44 Z3083 44),Z6299,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4274 u86 86),(R (R Z7167 u74 74) u110 110),(R u76 Z599 76)⟩,⟨Z1490,Z5163,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5767,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z6619,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4558,Z7294,(R u15 Z768 15)⟩,⟨(R Z1737 u42 42),(R Z5380 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2669 u20 20),Z5991,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,Z6787,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z6934 u6 6),(R u65 Z127 65)⟩,⟨Z1167,Z4823,Z7643,Z1167⟩,⟨Z1977,(R Z5541 u96 96),Z1977,Z1977⟩,⟨Z2935,(R Z6168 u74 74),Z2935,Z2935⟩⟩,⟨⟨Z349,Z3874,(R Z7057 u74 74),Z349⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨Z2235,Z5670,Z2235,Z2235⟩,⟨(R Z3120 u108 108),(R Z6434 u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4330,(R Z7192 u82 82),(R u79 Z656 79)⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z5790,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6704 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z882,Z4610,Z7350,Z882⟩,⟨Z1797,(R Z5409 u86 86),Z1797,Z1797⟩,⟨(R u84 Z2693 84),(R (R Z6030 u6 6) u74 74),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3527,(R Z6825 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3745,(R Z6973 u6 6),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1259,(R Z4855 u96 96),(R Z7687 u118 118),Z1259⟩,⟨(R u104 Z2061 104),Z5561,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2991 u42 42),(R (R Z6219 u82 82) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z3986 u86 86),(R Z7096 u74 74),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1390,Z5118,Z1390,Z1390⟩,⟨Z2317,(R Z5720 u96 96),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6522,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4414,(R Z7235 u82 82),(R (R Z720 u74 74) u110 110)⟩,⟨Z1545,(R Z5335 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2544 49),Z5816,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u96 96),(R (R Z6729 u6 6) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u84 Z952 84),Z4710,(R Z7430 u110 110),(R u84 Z952 84)⟩,⟨(R u44 Z1832 44),Z5433,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2766,(R Z6078 u6 6),Z2766,Z2766⟩,⟨Z3577,Z6853,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z6881 u118 118),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4752 u86 86),Z7435,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1848,(R Z5458 u96 96),Z1848,Z1848⟩,⟨Z2772,(R Z6090 u6 6),Z2772,Z2772⟩⟩,⟨⟨(R u84 Z186 84),Z3759,(R (R Z6980 u6 6) u118 118),(R u84 Z186 84)⟩,⟨Z1268,Z4860,(R Z7695 u118 118),Z1268⟩,⟨(R u104 Z2066 104),Z5572,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3002,(R (R Z6227 u82 82) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),(R Z4006 u96 96),(R Z7107 u74 74),(R u1 Z426 1)⟩,⟨Z1398,Z5128,Z1398,Z1398⟩,⟨(R Z2343 u110 110),(R Z5728 u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3191,Z6536,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z727 15),Z4419,(R Z7240 u82 82),(R u15 Z727 15)⟩,⟨(R Z1551 u86 86),(R (R Z5341 u86 86) u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2549 49),Z5854,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z6736 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z6900 u6 6) u74 74),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z4788 u86 86) u96 96),Z7575,Z1063⟩,⟨Z1896,Z5480,Z1896,Z1896⟩,⟨(R u127 Z2840 127),(R Z6120 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3799,(R Z7006 u6 6),Z275⟩,⟨Z1297,Z4882,(R Z7763 u110 110),Z1297⟩,⟨(R u104 Z2082 104),(R Z5598 u96 96),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u127 Z3049 127),Z6272,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4158,(R Z7129 u74 74),(R u15 Z524 15)⟩,⟨Z1452,Z5151,Z1452,Z1452⟩,⟨(R Z2371 u42 42),Z5755,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R (R Z3227 u110 110) u118 118),Z6580,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4514 u96 96),(R (R Z7268 u82 82) u110 110),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5367 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5954 u6 6),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R (R Z6762 u82 82) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z6920 u6 6),(R u1 Z91 1)⟩,⟨Z1129,Z4811,(R (R Z7628 u110 110) u118 118),Z1129⟩,⟨Z1932,Z5528,Z1932,Z1932⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6148 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R (R Z7042 u74 74) u82 82),(R u15 Z309 15)⟩,⟨Z1318,(R Z5079 u86 86),(R Z7852 u118 118),Z1318⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),Z5652,(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨Z3089,Z6314,Z3089,Z3089⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4294 u86 86),(R (R Z7172 u74 74) u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨Z1496,Z5180,Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u110 110),Z5778,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3253 127),Z6662,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4574,Z7321,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u106 Z1756 106),(R Z5387 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2678,Z5999,Z2678,Z2678⟩,⟨Z3491,Z6808,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z6943 u6 6),Z141⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4834,(R Z7650 u118 118),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2002 u40 40),Z5547,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6186 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,(R Z7065 u74 74),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z5105,Z1364,Z1364⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6447,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4350,(R Z7216 u82 82),Z671⟩,⟨Z1513,(R Z5318 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z5804,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R (R Z6713 u6 6) u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z889,Z4638,Z7369,Z889⟩,⟨Z1813,(R Z5414 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R Z6042 u6 6),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z6830,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R (R Z6885 u6 6) u74 74),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4758,(R Z7442 u118 118),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z1856 104),(R Z5463 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2776,(R (R Z6095 u6 6) u118 118),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z211 1),Z3763,(R Z6984 u6 6),(R u1 Z211 1)⟩,⟨Z1285,Z4865,Z7709,Z1285⟩,⟨(R u104 Z2070 104),Z5576,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u106 Z3007 106),Z6236,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4026,(R (R Z7114 u74 74) u110 110),(R u65 Z449 65)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5137,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2350,(R Z5740 u96 96),Z2350,Z2350⟩,⟨Z3197,Z6558,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),Z4454,(R (R Z7246 u82 82) u118 118),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5348 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z5860,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R Z6740 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z6905 u6 6) u82 82),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R Z4793 u86 86),Z7585,(R Z1071 u86 86)⟩,⟨Z1905,Z5495,Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R Z6126 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,Z3814,(R (R Z7014 u6 6) u118 118),Z288⟩,⟨Z1301,Z4895,Z7773,Z1301⟩,⟨(R Z2104 u42 42),Z5608,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z6284,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4182,(R Z7136 u74 74),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,Z5155,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5759,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6592,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4530 u96 96),(R (R Z7281 u82 82) u118 118),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5371 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z5962 u82 82),Z2645,Z2645⟩,⟨Z3420,Z6768,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z6924 u6 6),(R u1 Z102 1)⟩,⟨(R Z1153 u24 24),(R Z4815 u96 96),(R Z7632 u118 118),(R Z1153 u24 24)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5533 u96 96),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u49 Z2920 49),(R Z6158 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R (R (R Z7049 u74 74) u82 82) u110 110),(R u79 Z328 79)⟩,⟨(R Z1336 u82 82),(R Z5084 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2189,(R Z5657 u96 96),Z2189,Z2189⟩,⟨Z3099,Z6347,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R Z4306 u86 86),(R Z7180 u82 82),(R u15 Z622 15)⟩,⟨Z1501,Z5185,Z1501,Z1501⟩,⟨(R u49 Z2512 49),Z5782,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3257 127),Z6671,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4582,(R Z7330 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,(R Z5395 u86 86),Z1782,Z1782⟩,⟨Z2684,Z6018,Z2684,Z2684⟩,⟨Z3498,(R Z6816 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3730,(R Z6960 u6 6),(R Z164 u20 20)⟩,⟨Z1238,Z4844,Z7664,Z1238⟩,⟨(R u104 Z2009 104),Z5553,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z6198 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z3884,(R Z7071 u74 74),Z390⟩,⟨Z1371,Z5110,Z1371,Z1371⟩,⟨(R u44 Z2259 44),(R Z5712 u96 96),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3140 63),Z6482,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4366,(R Z7224 u82 82),(R Z692 u6 6)⟩,⟨Z1517,(R Z5326 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2536 113),Z5809,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R Z6719 u6 6),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z939 u20 20),Z4680,Z7411,(R Z939 u20 20)⟩,⟨Z1818,Z5418,Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R Z6062 u6 6),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,Z6836,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z6890 u6 6) u74 74),(R u65 Z20 65)⟩,⟨Z1023,Z4763,(R Z7451 u118 118),Z1023⟩,⟨(R Z1868 u108 108),Z5468,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2806,(R (R Z6103 u74 74) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3769,(R (R Z6990 u6 6) u118 118),(R u65 Z225 65)⟩,⟨Z1289,Z4870,(R Z7727 u110 110),Z1289⟩,⟨(R u104 Z2074 104),Z5580,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3013,Z6248,Z3013,Z3013⟩⟩,⟨⟨Z465,Z4042,(R Z7118 u74 74),Z465⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5142 u96 96),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2357,(R Z5746 u96 96),Z2357,Z2357⟩,⟨Z3201,(R Z6563 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),Z4478,(R (R Z7253 u82 82) u110 110),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5354 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z5866,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z6749 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R (R Z6909 u6 6) u82 82),(R u1 Z45 1)⟩,⟨Z1081,(R Z4797 u86 86),Z7594,Z1081⟩,⟨Z1918,Z5511,Z1918,Z1918⟩,⟨Z2860,(R Z6132 u74 74),Z2860,Z2860⟩⟩,⟨⟨(R Z296 u86 86),Z3827,(R (R (R Z7032 u6 6) u110 110) u118 118),(R Z296 u86 86)⟩,⟨Z1305,Z4900,(R Z7812 u110 110),Z1305⟩,⟨(R u106 Z2110 106),Z5615,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,Z6290,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R Z4262 u86 86),(R Z7149 u74 74),(R u79 Z555 79)⟩,⟨Z1480,Z5160,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5764,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z6599,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4546 u96 96),(R (R Z7290 u82 82) u118 118),(R u15 Z762 15)⟩,⟨(R Z1734 u42 42),(R Z5377 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,Z5978,Z2658,Z2658⟩,⟨Z3456,Z6782,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R (R Z6930 u6 6) u118 118),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),Z4820,Z7640,(R u88 Z1159 88)⟩,⟨Z1957,(R Z5538 u96 96),Z1957,Z1957⟩,⟨(R u49 Z2929 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7053 u74 74),(R u79 Z343 79)⟩,⟨Z1341,(R Z5091 u96 96),Z1341,Z1341⟩,⟨Z2215,Z5666,Z2215,Z2215⟩,⟨Z3112,Z6411,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),Z4318,(R Z7187 u82 82),(R u79 Z646 79)⟩,⟨Z1505,Z5189,Z1505,Z1505⟩,⟨(R u49 Z2517 49),Z5786,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3261 127),(R Z6699 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4590,Z7343,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1789,(R Z5406 u86 86),Z1789,Z1789⟩,⟨Z2690,(R Z6023 u118 118),Z2690,Z2690⟩,⟨Z3517,Z6820,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3738,(R Z6970 u6 6),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1247,(R Z4851 u96 96),(R (R Z7683 u110 110) u118 118),Z1247⟩,⟨(R u104 Z2058 104),Z5557,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2988 u42 42),(R Z6203 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3903,(R (R Z7080 u74 74) u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1387,Z5114,Z1387,Z1387⟩,⟨Z2300,(R Z5716 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6494,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,Z4406,(R Z7228 u82 82),Z711⟩,⟨Z1532,(R Z5330 u86 86),Z1532,Z1532⟩,⟨Z2541,Z5813,Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R Z6723 u6 6),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u84 Z949 84),Z4698,Z7422,(R u84 Z949 84)⟩,⟨(R u44 Z1826 44),Z5427,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2757,(R Z6068 u6 6),Z2757,Z2757⟩,⟨Z3572,Z6845,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R (R Z6895 u6 6) u74 74),(R u65 Z25 65)⟩,⟨Z1038,(R Z4784 u86 86),(R Z7483 u110 110),Z1038⟩,⟨Z1892,Z5472,Z1892,Z1892⟩,⟨(R u63 Z2815 63),(R Z6108 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R (R Z6997 u6 6) u110 110),(R u65 Z233 65)⟩,⟨Z1293,Z4875,(R Z7732 u118 118),Z1293⟩,⟨(R u104 Z2078 104),Z5584,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u63 Z3025 63),Z6260,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4134,(R Z7125 u74 74),(R (R Z483 u12 12) u42 42)⟩,⟨(R u84 Z1435 84),(R Z5146 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2364,(R Z5750 u96 96),Z2364,Z2364⟩,⟨Z3216,Z6571,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),Z4498,(R Z7262 u82 82),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),(R Z5362 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),Z5871,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R Z6754 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3661,(R (R (R Z6915 u6 6) u82 82) u118 118),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4804,Z7604,(R (R Z1097 u6 6) u24 24)⟩,⟨Z1923,Z5520,Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6139 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3832,(R (R Z7037 u74 74) u82 82),Z300⟩,⟨Z1310,(R Z5075 u86 86),(R Z7837 u110 110),Z1310⟩,⟨(R u106 Z2116 106),Z5641,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u44 Z3085 44),Z6302,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4276 u86 86),(R (R (R Z7168 u74 74) u110 110) u118 118),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1491,Z5164,Z1491,Z1491⟩,⟨Z2454,Z5774,Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z6620,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4566,Z7295,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u106 Z1749 106),(R Z5381 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2670 u20 20),Z5994,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,Z6790,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R Z6935 u6 6),(R u65 Z128 65)⟩,⟨Z1181,Z4824,Z7644,Z1181⟩,⟨Z1989,Z5542,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z6170 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3875,(R Z7058 u74 74),Z353⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z5671,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),Z6438,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4334,(R Z7194 u82 82),(R u79 Z657 79)⟩,⟨Z1509,(R Z5313 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2526 113),Z5791,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z885 u20 20),Z4614,(R Z7351 u118 118),(R Z885 u20 20)⟩,⟨Z1799,(R Z5410 u86 86),Z1799,Z1799⟩,⟨Z2694,(R (R Z6031 u6 6) u74 74),Z2694,Z2694⟩,⟨Z3528,Z6826,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3746,(R Z6974 u6 6),(R u76 Z182 76)⟩,⟨Z1260,(R Z4856 u96 96),Z7688,Z1260⟩,⟨(R u104 Z2062 104),Z5562,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2992,(R Z6222 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z406,Z3990,(R Z7098 u74 74),Z406⟩,⟨Z1392,Z5123,Z1392,Z1392⟩,⟨Z2318,(R Z5721 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6524,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4415,(R (R Z7236 u82 82) u118 118),(R Z721 u110 110)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5336 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2545 49),Z5824,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z6730 u6 6),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z953 84),Z4714,Z7431,(R u84 Z953 84)⟩,⟨(R u44 Z1833 44),Z5441,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2767,(R Z6079 u6 6),Z2767,Z2767⟩,⟨Z3578,(R Z6854 u118 118),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36857 ok36857)
