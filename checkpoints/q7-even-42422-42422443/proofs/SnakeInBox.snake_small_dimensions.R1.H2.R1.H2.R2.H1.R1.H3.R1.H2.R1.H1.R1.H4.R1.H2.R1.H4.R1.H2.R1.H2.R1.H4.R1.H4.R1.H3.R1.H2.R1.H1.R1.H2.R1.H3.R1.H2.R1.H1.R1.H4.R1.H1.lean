import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s33357 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 8707628891700623392780) (lf 155653)) (node (lf 303139) (lf 107214866743354) (lf 1062947375842918450) (lf 303139)) (node (lf 116561454579844) (lf 9298140883638609985564) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827023) (lf 860280998322323492) (lf 1827023) (lf 1827023))) (node (node (lf 756683911430455428) (lf 3391803) (lf 81370840170516) (lf 756683911430455428)) (node (lf 101166412513444) (lf 963849490866044944) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132727140365) (lf 9150404811357684154414) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 860288695843356722) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817673) (lf 3178869) (lf 8707745998485074772004) (lf 114909770817673)) (node (lf 32439284424723) (lf 9150666003643397701648) (lf 32439284424723) (lf 32439284424723)) (node (lf 133604958691475) (lf 1116998268757999680) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 122609640210514) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111123) (lf 113262784528408) (lf 936846584397054000) (lf 14698111123)) (node (lf 16711622839) (lf 119852807847960) (lf 16711622839) (lf 16711622839)) (node (lf 8120868889) (lf 860288693024784392) (lf 8120868889) (lf 8120868889)) (node (lf 16846315739) (lf 891787497708060680) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335443) (lf 3293449) (lf 8707664920497642422284) (lf 1335443)) (node (lf 30239724216359) (lf 117653516156963) (lf 9003074058645175894072) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 819747497601056808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892515) (lf 90166933577764) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 8707754996888236507156) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 6862945479326081286160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967751) (lf 9150512897748741242926) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957302051044) (lf 101162049855544) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161191059) (lf 3383707) (lf 765703199339659302) (lf 14161191059)) (node (lf 12013838485) (lf 783718697226534936) (lf 12013838485) (lf 12013838485)) (node (lf 7852499029) (lf 131948912312396) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 6789032397843495747592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88521223348365) (lf 837759151358033948) (lf 1098986069003108400) (lf 88521223348365)) (node (lf 16845856947) (lf 117654187327512) (lf 16845856947) (lf 16845856947)) (node (lf 121510733373595) (lf 1098983321566609416) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 7674728314962298044424) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 891789699013197836) (lf 11074084997)) (node (lf 127005875364007) (lf 963886881576763476) (lf 9003074065242245660740) (lf 127005875364007)) (node (lf 7046995977) (lf 9150449844055423057960) (lf 7046995977) (lf 7046995977)) (node (lf 7852564517) (lf 860288695306485802) (lf 7852564517) (lf 7852564517))) (node (node (lf 85771571798148) (lf 3293529) (lf 7231889378995314442276) (lf 85771571798148)) (node (lf 1433647) (lf 9150404794865009737744) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 7822284278442500816950) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 1062972120760156228) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408787) (lf 783715955024183312) (lf 1062940778773151782) (lf 14295408787)) (node (lf 30239992635415) (lf 954858784151683096) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 1080980466318442580) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 9002677715489687502856) (lf 16712130803) (lf 16712130803))) (node (node (lf 778255) (lf 1080956277062393896) (lf 1062964968028782640) (lf 778255)) (node (lf 532543) (lf 756690504405811228) (lf 532543) (lf 532543)) (node (lf 51133398229021) (lf 1004413776973873164) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 6051198665889813790732) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 738671705970737172) (lf 11208351879)) (node (lf 57727112241161) (lf 131954482479200) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 963862685677174824) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 122608700391472) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3490145) (lf 7231925407792333471780) (lf 13892706439)) (node (lf 3288719377) (lf 1080943082922934288) (lf 3288719377) (lf 3288719377)) (node (lf 132505178595473) (lf 1116994970223116346) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 111057654505546) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3825410069) (lf 1080953530431176720) (lf 8707691958588081111082) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 954865381221548056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1117024657037197408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 6789149491433807593480) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1318945) (lf 1116999921649516590) (lf 7453376416366379712562) (lf 1318945)) (node (lf 1153027620231119008) (lf 9150449837458353291292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 121510733455517) (lf 81370236190740) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 8117306059743079727116) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 882782497342357516) (lf 1106053)) (node (lf 1351843) (lf 1116999922454822970) (lf 7453367412465659838520) (lf 1351843)) (node (lf 1630279) (lf 9150666010240467468316) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 882795693293994020) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3350935) (lf 7305712375291212873748) (lf 2885787659)) (node (lf 101166412497032) (lf 1134986279256260624) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 864786791067549742) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 936846585403932722) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155233932) (lf 3252619) (lf 8707755005684329529380) (lf 936836693155233932)) (node (lf 12550856883) (lf 783712100156669976) (lf 12550856883) (lf 12550856883)) (node (lf 8929188018558074372242) (lf 1080977167783411788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 120953259155548) (lf 16309182643) (lf 16309182643))) (node (node (lf 8043618171440365453450) (lf 117660831105048) (lf 909828284765110320) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 138546787221528) (lf 12953526441) (lf 12953526441)) (node (lf 991257) (lf 891787499385962504) (lf 991257) (lf 991257)) (node (lf 16846119099) (lf 1062924286098276360) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 872488965) (lf 3490065) (lf 7674674273965792755724) (lf 872488965)) (node (lf 56627600613383) (lf 131952334995532) (lf 7674755369545411149892) (lf 56627600613383)) (node (lf 4765294601) (lf 837761894768394280) (lf 4765294601) (lf 4765294601)) (node (lf 1990851) (lf 860280998456541222) (lf 1990851) (lf 1990851))) (node (node (lf 1946296333) (lf 3293515) (lf 9003001981259928535060) (lf 1946296333)) (node (lf 3288686605) (lf 7895963147455695224848) (lf 3288686605) (lf 3288686605)) (node (lf 113813078204559) (lf 963865984212058158) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3539327) (lf 801731996492890150) (lf 14161240211)) (node (lf 2007225) (lf 92364077334552) (lf 2007225) (lf 2007225)) (node (lf 7852433429) (lf 1135043453861691468) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028053) (lf 8117197971152999383048) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312397) (lf 89620667432988) (lf 108858631045168) (lf 10537312397)) (node (lf 9224227823600260169882) (lf 119853210615832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 860278797688422412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 7674737322161552801800) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 8117477196528920117260) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 117658683703382) (lf 8707809067571555745862) (lf 8486322021408760414342)) (node (lf 860169) (lf 981877083783921704) (lf 860169) (lf 860169)) (node (lf 15906676901) (lf 891817740988891178) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154239499) (lf 3473755) (lf 8707628904894762926116) (lf 3154239499)) (node (lf 91277957943850287122169894) (lf 9150422809263519252496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412305) (lf 1116992771199696950) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1004417079401119814) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 864780748316999696) (lf 891806189405732906) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1080959575597105176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 9298276022413756923988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 6567779555349635563528) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319055) (lf 864786796906020910) (lf 1098999263142838320) (lf 1319055)) (node (lf 1581247) (lf 8855193845887406506012) (lf 1581247) (lf 1581247)) (node (lf 53332555767837) (lf 105012756545548) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 7231790286609372577804) (lf 974943) (lf 974943)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 7674584206371291693076) (lf 13356032135)) (node (lf 31338833158153) (lf 138551552344160) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162635) (lf 981877084186689576) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121098345) (lf 114354578513968) (lf 8121098345) (lf 8121098345))) (node (node (lf 82208726765350394861289480) (lf 3260771) (lf 7748434241857140441124) (lf 82208726765350394861289480)) (node (lf 35737416622097) (lf 8855364976076177129488) (lf 35737416622097) (lf 35737416622097)) (node (lf 131955422773392) (lf 1080969471202000960) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663541456) (lf 1062972121162809418) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1946378259) (lf 1134996725959720976) (lf 9002893906963499352106) (lf 1946378259)) (node (lf 66524816023607) (lf 105558217064472) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167513) (lf 107764958093380) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 765686706665242632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830173) (lf 878307492667850806) (lf 9002902918560800620594) (lf 6509830173)) (node (lf 614467) (lf 85768350040092) (lf 614467) (lf 614467)) (node (lf 121510666338460) (lf 882786897200971796) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105473) (lf 6272640659568023879692) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 945832893065068556) (lf 1597573)) (node (lf 1351717) (lf 107215269396544) (lf 7674737348549831868472) (lf 1351717)) (node (lf 5839052807) (lf 7822203205952626606120) (lf 5839052807) (lf 5839052807)) (node (lf 1892581) (lf 909832139095752740) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3473729) (lf 801722104512135188) (lf 10403029131)) (node (lf 3959775243) (lf 702640711807500304) (lf 3959775243) (lf 3959775243)) (node (lf 1695823) (lf 9150449847353957941294) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 1062954527366152242) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3219847) (lf 8707800041680603316260) (lf 1543675923)) (node (lf 102816619585683) (lf 85767007469592) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933445) (lf 1117009263874179148) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187077582389332) (lf 129757338239080) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10478164982626875818004) (lf 131952334995480) (lf 1062950674377408560) (lf 10478164982626875818004)) (node (lf 1116998273120780456) (lf 1117005965339246616) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 67626206978123) (lf 945860934235734024) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558125) (lf 7748434226463977652232) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 7305793435686459179020) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 138551552344140) (lf 936856481612562500) (lf 88859811120682653817520134)) (node (lf 860231) (lf 9297996775047603634216) (lf 860231) (lf 860231)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167620109) (lf 3457359) (lf 747687701318516772) (lf 5167620109)) (node (lf 7315218445) (lf 9297915697060171284496) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092566125297806) (lf 1116988373153349678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 936856481008582724) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496389) (lf 105564055560256) (lf 91266444820518) (lf 15944596496389)) (node (lf 2007205) (lf 1080956277062172696) (lf 2007205) (lf 2007205)) (node (lf 64327135043605) (lf 9150548944137946316878) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 6051198663690790535176) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117288054694580748428) (lf 1134996726765027356) (lf 111057654333488) (lf 8117288054694580748428)) (node (lf 1532061) (lf 136347495694360) (lf 1532061) (lf 1532061)) (node (lf 53332555817045) (lf 76972189679628) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050845) (lf 936823496263729160) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1105927) (lf 3326245) (lf 936825695286984716) (lf 1105927)) (node (lf 31338833174565) (lf 1117010368419266646) (lf 8707800062571324244042) (lf 31338833174565)) (node (lf 99740291233317385855918146) (lf 1134999473396219944) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1099008066820014244) (lf 122606955855914) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5301985295) (lf 3244381) (lf 882795691481890852) (lf 5301985295)) (node (lf 131403384938639) (lf 7896071233846752313360) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 9150666024534118629430) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184976) (lf 108858631249990) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 1062942977795948586) (lf 14429642899)) (node (lf 135802102669463) (lf 864791188308672536) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667591) (lf 1117010363385905238) (lf 7986667591) (lf 7986667591)) (node (lf 16577650871) (lf 7453223270889304653832) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269903) (lf 954858784151855150) (lf 7231952437086679138354) (lf 1269903)) (node (lf 1581121) (lf 783712102170083356) (lf 1581121) (lf 1581121)) (node (lf 68725718556749) (lf 1062926485121916940) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 6125057699778824273932) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1677860873) (lf 3309875) (lf 6789149498030877360148) (lf 1677860873)) (node (lf 57728186064937) (lf 702640708586242064) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336231399437) (lf 1116985074618466344) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820840) (lf 115455096930352) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82209907429036952849072136) (lf 3260777) (lf 7674674287159932289060) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 9150539902853831098384) (lf 7583703081) (lf 7583703081)) (node (lf 102158438020456222141603906) (lf 7896161332227578953792) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 990906273606893648) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959644179) (lf 107214061027352) (lf 9002902914162754109482) (lf 3959644179)) (node (lf 35737953443865) (lf 981890277923356696) (lf 35737953443865) (lf 35737953443865)) (node (lf 991319) (lf 860268901815189512) (lf 991319) (lf 991319)) (node (lf 2056315) (lf 7305676339897124077576) (lf 2056315) (lf 2056315))) (node (node (lf 4362346513) (lf 1080963977066709046) (lf 909824988243640370) (lf 4362346513)) (node (lf 1663171) (lf 8043735265026314502172) (lf 1663171) (lf 1663171)) (node (lf 138553297895580) (lf 990896931314827284) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658067521) (lf 765688905688498188) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1098955282677366796) (lf 1597575)) (node (lf 11342749829) (lf 1116999922857476160) (lf 936849884542795832) (lf 11342749829)) (node (lf 1035945575865442498) (lf 9150368779262130241576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876131) (lf 945846088077295652) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3178821) (lf 8117450179329202356244) (lf 13624270987)) (node (lf 129205167055019) (lf 9150287701274697891856) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 1080959575597350958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 936853738202202168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570453523) (lf 3473789) (lf 8707854084876131860516) (lf 5570453523)) (node (lf 16443187379) (lf 85768349646872) (lf 16443187379) (lf 16443187379)) (node (lf 64327135158341) (lf 1117010363385823308) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 5460866824533992112136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86322065875085) (lf 138549404860440) (lf 936856480001851440) (lf 86322065875085)) (node (lf 11584834533905444192282) (lf 1080980466318344216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 104576584825608357357895706) (lf 105012488110088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 8117396129536604045320) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 882782499758440460) (lf 4630683653)) (node (lf 100616656707719) (lf 1080977171206242382) (lf 8707854102468317904964) (lf 100616656707719)) (node (lf 7047094341) (lf 7896071247040891846696) (lf 7047094341) (lf 7047094341)) (node (lf 7852630117) (lf 1098983323579875366) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3227987) (lf 8707610890496253411364) (lf 702640716170477700)) (node (lf 7315169293) (lf 8855220860888101011472) (lf 7315169293) (lf 7315169293)) (node (lf 5436465229) (lf 7084387493895012302902) (lf 5436465229) (lf 5436465229)) (node (lf 16040943823) (lf 107759119622212) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981044251920580612) (lf 107212047581200) (lf 9002839861568947552294) (lf 10182981044251920580612)) (node (lf 1499191) (lf 837765192095219736) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 9150666037728258162766) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 7231790284410349322248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 221207) (lf 864783498371137576) (lf 114356189265968) (lf 221207)) (node (lf 2072769) (lf 1135043453861691416) (lf 2072769) (lf 2072769)) (node (lf 51133398294605) (lf 882782499154460684) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980484317) (lf 9003001974662858768392) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 8707854071681992327180) (lf 9597689991)) (node (lf 26940786663433) (lf 1080983770423492698) (lf 1098993765584797778) (lf 26940786663433)) (node (lf 129207314800843) (lf 7896161319033439420456) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 97862910623792) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892722831) (lf 3375457) (lf 990882084149395492) (lf 13892722831)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096337) (lf 1135009369000869946) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 936859779543466058) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870385950048390) (lf 981874338628845584) (lf 7231952432688632627242) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1080963973643681816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1080983764853325914) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 8707601867903835865096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564823) (lf 95663954616366) (lf 7674728338052042227762) (lf 1564823)) (node (lf 11806492703664705503264) (lf 819740900531290140) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 105181121531399715726983244) (lf 738671709124853780) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056439) (lf 7231862344203410636812) (lf 2056439) (lf 2056439)))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 891794094777827348) (lf 92918464454791)) (node (lf 92919941079177) (lf 837748699420622864) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132727140421) (lf 9298275998224501112872) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 129755190755376) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059465) (lf 3457393) (lf 7305793448880598712356) (lf 114908697059465)) (node (lf 35737416572945) (lf 9298140877041540218896) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605092925651) (lf 963875879816708160) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 1062972121565462608) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361547) (lf 105564055535640) (lf 1062942977796407338) (lf 10537361547)) (node (lf 11511308765289750265880) (lf 1135012667535654936) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967253) (lf 860278797419986952) (lf 8120967253) (lf 8120967253)) (node (lf 16980599027) (lf 9002776794681489833992) (lf 16980599027) (lf 16980599027))) (node (node (lf 12953329821) (lf 864793393975787578) (lf 945853785262669874) (lf 12953329821)) (node (lf 6778626117) (lf 963856088607408156) (lf 6778626117) (lf 6778626117)) (node (lf 778327) (lf 122605479460884) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 7305676342096147333132) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 286725) (lf 17249050817) (lf 9002776796880513089548) (lf 286725)) (node (lf 319523) (lf 1080966176089964602) (lf 1098976173398753330) (lf 319523)) (node (lf 125357547602052) (lf 1080949679992864796) (lf 125357547602052) (lf 125357547602052)) (node (lf 6510321745) (lf 105014366699556) (lf 6510321745) (lf 6510321745))) (node (node (lf 92368171745412) (lf 3440955) (lf 1062930883168043028) (lf 92368171745412)) (node (lf 92919873962120) (lf 79171279847440) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 7822257252446690033710) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 882810542271004722) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3277173) (lf 9002893903664964468772) (lf 720655664502898824)) (node (lf 63225878470707) (lf 9298239956233342550032) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410953375891) (lf 1135012667535917120) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1062964973599031378) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 116559171977240) (lf 97863514603568) (lf 12550627467)) (node (lf 106115288719529) (lf 6443073560) (lf 106115288719529) (lf 106115288719529)) (node (lf 991329) (lf 882780300131205128) (lf 991329) (lf 991329)) (node (lf 16846315707) (lf 936823494652854280) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3375377) (lf 7231952416195958210572) (lf 1597587)) (node (lf 56628003282983) (lf 117660831105100) (lf 7674737355146901635140) (lf 56628003282983)) (node (lf 5436399685) (lf 8855256902879259574312) (lf 5436399685) (lf 5436399685)) (node (lf 1990891) (lf 1062954526426628132) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3162439) (lf 936830093333495828) (lf 1155085)) (node (lf 1053944578863022218) (lf 7084306408210998558736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858267791) (lf 954858784957300782) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554573168874) (lf 1062954527768805432) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12013723795) (lf 3408255) (lf 6567806593440074252326) (lf 12013723795)) (node (lf 16443138213) (lf 819747494782369816) (lf 16443138213) (lf 16443138213)) (node (lf 6241820693) (lf 136347495694412) (lf 6241820693) (lf 6241820693)) (node (lf 16980549875) (lf 7231754255613330292744) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805813389) (lf 864780749122306076) (lf 909835981346619440) (lf 10805813389)) (node (lf 12550758555) (lf 1080981565829988376) (lf 12550758555) (lf 12550758555)) (node (lf 138003407855819) (lf 1099000913752653832) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 882780300735184904) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 8707754992490189996044) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 116559172075604) (lf 936857581124190278) (lf 6715398561535624495238)) (node (lf 860241) (lf 9298023796645367906344) (lf 860241) (lf 860241)) (node (lf 6778560549) (lf 828755796300333098) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3359067) (lf 7305676355290286866468) (lf 1171471)) (node (lf 26941189349415) (lf 7084387473004291375120) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965263) (lf 864791190456238134) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 1098986074036666436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474325) (lf 819744752043212816) (lf 801734195516145706) (lf 14295474325)) (node (lf 65424633258023) (lf 963865983540641816) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 1117009263874277460) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572614215221262) (lf 1134999476013858856) (lf 1098993765584617520) (lf 86441664369572614215221262)) (node (lf 516155) (lf 7895963154052764991516) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 1004417075508805644) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 6567779561946705330196) (lf 13355835527)) (node (lf 31339370061861) (lf 136350381572192) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053962173196812426) (lf 8855401018067335692328) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 108864469516336) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892968591) (lf 3514795) (lf 7305712384087305895972) (lf 13892968591)) (node (lf 7583703087) (lf 1116971880478769168) (lf 7583703087) (lf 7583703087)) (node (lf 16107839694) (lf 9150666026733141884986) (lf 16107839694) (lf 16107839694)) (node (lf 140753663541484) (lf 122609103339594) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3825410057) (lf 1080971122617221136) (lf 7305793452179133595690) (lf 3825410057)) (node (lf 1515577) (lf 102261024309272) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1135039055815114848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 7674593206973476683784) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214830105) (lf 1135002774548742190) (lf 7748524321546269409330) (lf 2214830105)) (node (lf 1597507) (lf 954848888547278876) (lf 1597507) (lf 1597507)) (node (lf 139103053766813) (lf 860285395295158292) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 738667311682322444) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1138821) (lf 1157563659344281792) (lf 891789696731316236) (lf 1138821)) (node (lf 1368227) (lf 1135009371618508858) (lf 7674728341350577111096) (lf 1368227)) (node (lf 5839118407) (lf 6862972514117985091624) (lf 5839118407) (lf 5839118407)) (node (lf 942183) (lf 1004410480049553444) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3375425) (lf 7453286327881157722132) (lf 5033271307)) (node (lf 1400875) (lf 6198808649475800924176) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 7822284274044454305838) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023324234301610) (lf 990896933328093234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233928) (lf 3449251) (lf 8707773020082839044132) (lf 936836693155233928)) (node (lf 12282388627) (lf 819740897712504856) (lf 12282388627) (lf 12282388627)) (node (lf 8929206032956583854226) (lf 1117005965339246668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 122610311299164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 119859854393368) (lf 936849882931986480) (lf 1286173)) (node (lf 16711688377) (lf 963883575726948376) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449786155032) (lf 909801897895477256) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 9298289549712696230074) (lf 1098953083654111240) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 828739304229896204) (lf 1409359877)) (node (lf 56628540137479) (lf 131954482479180) (lf 8117477227315245695044) (lf 56628540137479)) (node (lf 663623) (lf 837761896110571560) (lf 663623) (lf 663623)) (node (lf 1990819) (lf 765703202493775910) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3391821) (lf 1062930883168501780) (lf 42333143965709)) (node (lf 7315267627) (lf 756683908678221840) (lf 7315267627) (lf 7315267627)) (node (lf 131405532717199) (lf 981880382721572910) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 1004411581708681284) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 89619861889040) (lf 828753594659766310) (lf 14161436819)) (node (lf 16443187365) (lf 954855485616750616) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045637) (lf 954876377143345230) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 630578721601978376) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572181645) (lf 107212853477404) (lf 1062958370958917680) (lf 121506572181645)) (node (lf 1581243) (lf 1117012562409111576) (lf 1581243) (lf 1581243)) (node (lf 9224371956933029609626) (lf 860280996711710732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 891787499989942280) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 8707773006888699510796) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 117660831187030) (lf 8707854103567829532742) (lf 8486322024707295297670)) (node (lf 1663051) (lf 92365419806760) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 1004413778987139114) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723147) (lf 3490139) (lf 9002776810074652622884) (lf 5301723147)) (node (lf 91277957943850287122169870) (lf 864770298393133072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 981884780768084022) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 990900776048754758) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 878307490117713936) (lf 936842186350526506) (lf 3691192343)) (node (lf 101717107957927) (lf 1116988373152940056) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 981902372954128470) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880247) (lf 6789140484234552836104) (lf 16577880247) (lf 16577880247))) (node (node (lf 1564833) (lf 95668450983982) (lf 129749620686896) (lf 1564833)) (node (lf 1564859) (lf 9150341751067296202780) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 76972794044428) (lf 68725987057741) (lf 68725987057741)) (node (lf 909407) (lf 666609717644263436) (lf 909407) (lf 909407)))) (node (node (node (lf 1122313) (lf 3244337) (lf 738671709728833556) (lf 1122313)) (node (lf 57728185999397) (lf 1117024662070427760) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921869) (lf 8855419032465845207080) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 114362027737136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 801730900605157412) (lf 82209907356971112272592904)) (node (lf 62125695688721) (lf 9150512881256066826256) (lf 62125695688721) (lf 62125695688721)) (node (lf 131955422773392) (lf 1116998268757835840) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663525072) (lf 1099000918181838922) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1946378251) (lf 107212852920344) (lf 7674737340853250474026) (lf 1946378251)) (node (lf 31339772715033) (lf 927847081589604376) (lf 31339772715033) (lf 31339772715033)) (node (lf 794711) (lf 129755190755423) (lf 794711) (lf 794711)) (node (lf 136905708437688) (lf 6567806576947399835656) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214797329) (lf 927841589735833654) (lf 7674755359649806499890) (lf 2214797329)) (node (lf 680003) (lf 1116978477548535836) (lf 680003) (lf 680003)) (node (lf 1135028616763703452) (lf 909832138022010900) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 747674507178983436) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 990868890009862156) (lf 1138823)) (node (lf 2751766533) (lf 1080969474624847936) (lf 891813888269008952) (lf 2751766533)) (node (lf 56630687883271) (lf 7895990182247599030312) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925349) (lf 909817291058266148) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3506497) (lf 8707691946493453205524) (lf 11476770955)) (node (lf 7181131819) (lf 7600761199080276983824) (lf 7181131819) (lf 7181131819)) (node (lf 44535523139655) (lf 9298023799943902789678) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 882810542673657912) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 3375485) (lf 9002947946860493013028) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 954848888546885656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 1135023662652096588) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250681428) (lf 134153237332072) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10478164982626875817996) (lf 131954482479128) (lf 1098979471933243440) (lf 10478164982626875817996)) (node (lf 1531963) (lf 1135020364117164056) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 945830694914506760) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 8117369107938839773192) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 7453367388276404027404) (lf 2483134469)) (node (lf 100617059377319) (lf 981897979403911246) (lf 8707800059272789360708) (lf 100617059377319)) (node (lf 581641) (lf 864783492532666408) (lf 581641) (lf 581641)) (node (lf 7852597349) (lf 936853736994242598) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3490127) (lf 6789149506826970382372) (lf 86321394720907)) (node (lf 3288637453) (lf 7084333429808762830864) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092566125265038) (lf 1135002771931267118) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1004417079266902084) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190542357) (lf 119857706909763) (lf 1062940778772693030) (lf 46731190542357)) (node (lf 2007189) (lf 1116985074618007576) (lf 2007189) (lf 2007189)) (node (lf 121510330785989) (lf 981897974907617358) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 6272559592575707807752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 270363) (lf 783718705078321192) (lf 1062960569982206000) (lf 270363)) (node (lf 2072763) (lf 138546787385368) (lf 2072763) (lf 2072763)) (node (lf 53332555817037) (lf 860285394758287372) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 945830695518486536) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8707800028486463782924) (lf 2617319431)) (node (lf 22542605918217) (lf 119857706958938) (lf 8707854105766852788298) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 927833888658145320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 1062954526829281322) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3277149) (lf 891802890870849572) (lf 9731956875)) (node (lf 855780147877691534) (lf 864770299735310352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 864793389479493690) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991999184944) (lf 122608834904134) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 1098971775351783466) (lf 12282159239)) (node (lf 100617327796375) (lf 100060658843672) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1135024762163822678) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 7674584199774221926408) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564827) (lf 963865988708352046) (lf 7305739413381651562546) (lf 1564827)) (node (lf 11806208975238511067168) (lf 783712103512260636) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 51132995575837) (lf 1062972117002059788) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 6272631652368769122316) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2751602697) (lf 3326259) (lf 765693303735009300) (lf 2751602697)) (node (lf 57727649128457) (lf 756683904919994384) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625469003) (lf 1134999473396383784) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 120952655151152) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429036952849055752) (lf 3285391) (lf 828752498369429540) (lf 82209907429036952849055752)) (node (lf 4362477585) (lf 963849491537641488) (lf 4362477585) (lf 4362477585)) (node (lf 102158438002440724053245970) (lf 954868680561950784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 114356189388880) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959644171) (lf 107214597963800) (lf 936842187961401386) (lf 3959644171)) (node (lf 66524816023593) (lf 105559559241752) (lf 66524816023593) (lf 66524816023593)) (node (lf 712729) (lf 666607518017028104) (lf 712729) (lf 712729)) (node (lf 8389615707) (lf 7674611221371986198536) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830161) (lf 1080971125167358006) (lf 9002920932959310135346) (lf 6509830161)) (node (lf 1728707) (lf 954848889352650780) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 990873288258060308) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 6567806579146423091212) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 7231925394598193938444) (lf 1204363)) (node (lf 15369314469) (lf 1135012670153392192) (lf 8707800052675719594040) (lf 15369314469)) (node (lf 963883583311200390) (lf 9297942731852075089960) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925351) (lf 990896932388569124) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3227973) (lf 882786897804951572) (lf 11476885643)) (node (lf 129204361715851) (lf 9297861653864642740240) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929432590) (lf 1116988373153185838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 990896933730746424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3506557) (lf 1062939679261524004) (lf 10134659219)) (node (lf 1466533) (lf 1080949679992307736) (lf 1466533) (lf 1466533)) (node (lf 46734814781461) (lf 119853210615884) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 6051162634893771505672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361549) (lf 138551552344088) (lf 990899676335603760) (lf 10537361549)) (node (lf 11585104751532957909018) (lf 1117009263874179096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733439179) (lf 74773770788872) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 828737105206640648) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 8707745985290935238668) (lf 4630814725)) (node (lf 127005875314855) (lf 1080977173353726030) (lf 9003002007648207601732) (lf 127005875314855)) (node (lf 5436383241) (lf 8043645199630836695080) (lf 5436383241) (lf 5436383241)) (node (lf 7315693637) (lf 105014769352746) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174300680324) (lf 3277139) (lf 765702099828031524) (lf 79174300680324)) (node (lf 1351106279309082636) (lf 9150368766067990708240) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 53331750412365) (lf 7822257256844736544822) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 122608700686404) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 734172510832263184) (lf 936839988938145830) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 864786790262095896) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 963886874932985940) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7305577260705321746440) (lf 2023543) (lf 2023543))) (node (node (lf 221199) (lf 864783491928686632) (lf 1062963868517138480) (lf 221199)) (node (lf 16980123805) (lf 6420223628153316507676) (lf 16980123805) (lf 16980123805)) (node (lf 68725718605909) (lf 1004410478438940684) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 1062924286098735112) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 1062926485121990668) (lf 10134560903)) (node (lf 57727649128487) (lf 1117012567442522202) (lf 1062970465587101788) (lf 57727649128487)) (node (lf 129206509461643) (lf 954855486422417448) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911047) (lf 105015708942384) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3408225) (lf 90166933192740) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 927820693310636048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 981886979791339578) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279994892218925104) (lf 1004417079669555274) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31338296188949) (lf 981891930814890000) (lf 7305739408983605051434) (lf 31338296188949)) (node (lf 9076653869361651925158) (lf 1116992771199516696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1117012562409160794) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 9002749773083725561864) (lf 8121131065) (lf 8121131065))) (node (node (lf 1564815) (lf 107214061436974) (lf 7748515314347014651954) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 9150404801462079504412) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 105180088500219139439820828) (lf 860278798225293332) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056431) (lf 7305649320498383061004) (lf 2056431) (lf 2056431)))) (node (node (node (lf 92918464454789) (lf 3211577) (lf 909808493555744788) (lf 92918464454789)) (node (lf 101716168335497) (lf 864770297587499024) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 7084369475098456277038) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 129749620613168) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3482023) (lf 7453367401470543560740) (lf 88520417976457)) (node (lf 62126769446929) (lf 1080943082923098128) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211795902611) (lf 981890278326222912) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 990907379560972370) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550643867) (lf 107215269134360) (lf 1098971775352242218) (lf 12550643867)) (node (lf 11511308769138242289688) (lf 113254932774936) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510256153) (lf 860280996443275272) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 801715503818473480) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953329809) (lf 102265520750650) (lf 9002956961756329164850) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 9150548916650155622428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 1062954525352886292) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 7674611223571009454092) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 155659) (lf 17249018097) (lf 801717702841729036) (lf 155659)) (node (lf 352291) (lf 1080971125435793466) (lf 9003074055346641010738) (lf 352291)) (node (lf 1026937276495052932) (lf 1116978477548699676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106390194929471084095471648) (lf 860285396368900132) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 92368641532038) (lf 3506491) (lf 1098959680723877908) (lf 92368641532038)) (node (lf 828755251310133384) (lf 1080943082922508304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625468997) (lf 837765194645454894) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 882803389875388466) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 7674737337554715590692) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 9298275985030361579536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 133605361344659) (lf 9150666030031676768320) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 1098993770618060882) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698111115) (lf 116561319460888) (lf 1062947375842476080) (lf 14698111115)) (node (lf 136902151184567) (lf 131948912148504) (lf 136902151184567) (lf 136902151184567)) (node (lf 794649) (lf 1004410478170505224) (lf 794649) (lf 794649)) (node (lf 16846250203) (lf 990866690986606600) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7158066364012550996100) (lf 3408145) (lf 7305739392490930634764) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 10939531340) (lf 891820485338775620) (lf 30239321546759)) (node (lf 581701) (lf 9150404808059149271080) (lf 581701) (lf 581701)) (node (lf 1925315) (lf 1062939679261450276) (lf 1925315) (lf 1925315))) (node (node (lf 1946263563) (lf 3162443) (lf 8707800032884510294036) (lf 1946263563)) (node (lf 8633913991695749628042) (lf 756683907336044560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 9150539919346505515054) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554371817700) (lf 1098983324787834936) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161207443) (lf 3441023) (lf 6789167522324991524902) (lf 14161207443)) (node (lf 1515685) (lf 837761893560287256) (lf 1515685) (lf 1515685)) (node (lf 7852433477) (lf 138546787385420) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 7305541231908302716936) (lf 16443662549) (lf 16443662549))) (node (node (lf 121506840682637) (lf 89620667269148) (lf 936857579513495600) (lf 121506840682637)) (node (lf 16845856939) (lf 1117010363385823256) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956933029675210) (lf 860268902083624972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599021) (lf 8707745983091911983112) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 9002902897670079692812) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 116561319559252) (lf 8707800060372300988486) (lf 8486322024707362447522)) (node (lf 663561) (lf 927833887450169384) (lf 663561) (lf 663561)) (node (lf 16443613413) (lf 882810541734133802) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154255887) (lf 3391835) (lf 7674611236765148987428) (lf 3154255887)) (node (lf 25841409253391) (lf 7600896307069098344464) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 8855301946572114755638) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 909835982755938374) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 837759150552727568) (lf 828755793683021866) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 981880382318559256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 1135023662652194900) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130775) (lf 6272631650169745866760) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319067) (lf 819750800632234030) (lf 120953259130928) (lf 1319067)) (node (lf 516151) (lf 8043537106642709839900) (lf 516151) (lf 516151)) (node (lf 53332555767885) (lf 945860934504169484) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007727) (lf 666609713886167052) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 6789140490831622602772) (lf 11208417415)) (node (lf 26940786647049) (lf 136352529055840) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 9150548923247225389096) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720617126) (lf 111057050353712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 3539297) (lf 7453286336677250744356) (lf 1187857)) (node (lf 35737416622121) (lf 1134986279256686608) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027440272) (lf 927847081589702720) (lf 14027440272) (lf 14027440272)) (node (lf 132507124990160) (lf 1062960575552520266) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 84626873552489231146975240) (lf 1116982327450206224) (lf 7674728333653995716650) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 1080966172666970136) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272597) (lf 1135043453861691488) (lf 6510272597) (lf 6510272597)) (node (lf 140754200477940) (lf 747672311913824264) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 2214830097) (lf 837769597188259894) (lf 8117459203021131530290) (lf 2214830097)) (node (lf 565315) (lf 963856087936237596) (lf 565315) (lf 565315)) (node (lf 139103053717661) (lf 860288693830090772) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 8707601870102859120652) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 909804095509233676) (lf 1204357)) (node (lf 1400995) (lf 963877535526600768) (lf 882806689014251576) (lf 1400995)) (node (lf 5302181895) (lf 7084333443002902364200) (lf 5302181895) (lf 5302181895)) (node (lf 942187) (lf 891817740586237988) (lf 942187) (lf 942187))) (node (node (lf 5033517067) (lf 3408193) (lf 7674647256766074994708) (lf 5033517067)) (node (lf 3959808043) (lf 6420169578360718196752) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947084) (lf 864786792409727022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 990889780932476978) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155217544) (lf 3539321) (lf 8117504231320823922724) (lf 936836693155217544)) (node (lf 16308953267) (lf 837755296490422296) (lf 16308953267) (lf 16308953267)) (node (lf 8929206034056095482002) (lf 981901273039798348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1062970465587028060) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 10939531288) (lf 990893079265738800) (lf 51129237020685)) (node (lf 16711622825) (lf 113256140750872) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1004413776705437704) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7305712368694143107080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 8707691942095406694412) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 136352529055820) (lf 8707773037675025088580) (lf 88859811120685952419553314)) (node (lf 7047094343) (lf 8855274917277769089064) (lf 7047094343) (lf 7047094343)) (node (lf 8929278100447367282850) (lf 105014500917286) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167521805) (lf 3457357) (lf 9003074038853966594068) (lf 5167521805)) (node (lf 2885984269) (lf 8855193839290336739344) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125297862) (lf 9150566940944269787182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 909834883244310596) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 89620667195420) (lf 891803990382477350) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 963862685005709336) (lf 16443187349) (lf 16443187349)) (node (lf 51132995510293) (lf 963883576398102606) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 8707493781512778776584) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14832345237) (lf 1116982328255512604) (lf 936859778536783920) (lf 14832345237)) (node (lf 12953542813) (lf 1135026961187029016) (lf 12953542813) (lf 12953542813)) (node (lf 9224371956382669815962) (lf 765688908842614796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 8707754990291166740488) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 9002920912068589207564) (lf 13221798021)) (node (lf 1384489) (lf 1080981569252753494) (lf 1062958370959196230) (lf 1384489)) (node (lf 50033081294923) (lf 1080956277062467624) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547813) (lf 936842187357421610) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3539291) (lf 801730896981262372) (lf 3154239495)) (node (lf 96218744414351) (lf 7600923328666862616592) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1080963973644025910) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 1004423676470984774) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838921751) (lf 89619861962768) (lf 990885382684278826) (lf 5838921751)) (node (lf 101717107859607) (lf 1135002771930857496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7231862342004387381256) (lf 16577781975) (lf 16577781975))) (node (node (lf 1826977) (lf 927837191689322542) (lf 134148204068912) (lf 1826977)) (node (lf 1564855) (lf 9297915703657241051164) (lf 1564855) (lf 1564855)) (node (lf 53332555702301) (lf 122604942589964) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 8707529812508821061644) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13745036271623) (lf 3162419) (lf 8707601874500905631764) (lf 13745036271623)) (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688581) (lf 9298140890235679752232) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161833) (lf 114355585286192) (lf 7584161833) (lf 7584161833))) (node (node (lf 82209907429028706310520840) (lf 3342691) (lf 7231952429390097743908) (lf 82209907429028706310520840)) (node (lf 4362477609) (lf 9298086833846011674640) (lf 4362477609) (lf 4362477609)) (node (lf 16107839632) (lf 927847082797678656) (lf 16107839632) (lf 16107839632)) (node (lf 1990771) (lf 945870283775557712) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 92369915805720) (lf 891806191687614506) (lf 3959660571)) (node (lf 66524279136297) (lf 954868679756480536) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967255) (lf 860264503768612872) (lf 8120967255) (lf 8120967255)) (node (lf 140754200477880) (lf 6789167505832317108232) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4362346521) (lf 100066497658934) (lf 7748542335944778924082) (lf 4362346521)) (node (lf 1614019) (lf 1134992876326453276) (lf 1614019) (lf 1614019)) (node (lf 138553297944732) (lf 936853735786283028) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 747674510937079820) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 76972793659404) (lf 1204359)) (node (lf 6778331173) (lf 1080971125838446656) (lf 7674755362948341383224) (lf 6778331173)) (node (lf 98531217821735768159698950) (lf 783718700582027304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990885) (lf 936838888822538276) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3522881) (lf 7305793440084505690132) (lf 13624254603)) (node (lf 90068884532267569981440010) (lf 702640713149677584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929465414) (lf 927837185985052718) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 882806688410271800) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 3391869) (lf 945846088681275428) (lf 3422724115)) (node (lf 1515699) (lf 963856087935844376) (lf 1515699) (lf 1515699)) (node (lf 5704933397) (lf 981902372551442508) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 134148204068959) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10478164980977407000588) (lf 136350381572120) (lf 891820483057057840) (lf 10478164980977407000588)) (node (lf 32439015923739) (lf 963886874261880856) (lf 32439015923739) (lf 32439015923739)) (node (lf 104575551798932480008470554) (lf 990866691188293640) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 8707664918298619166728) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 7674728317161321299980) (lf 4630618117)) (node (lf 96218610196615) (lf 113260637192270) (lf 9002956971651933814852) (lf 96218610196615)) (node (lf 7047012361) (lf 7600923341861002149928) (lf 7047012361) (lf 7047012361)) (node (lf 7047258181) (lf 105014501376038) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3539279) (lf 7674593222366639472676) (lf 86321394720901)) (node (lf 7315267621) (lf 783705505100316688) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092016033906830) (lf 9150666020136072118318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 990899676537126980) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182728842672787832836) (lf 138549404860483) (lf 828753597881057318) (lf 10182728842672787832836)) (node (lf 16443023509) (lf 1134999473395925016) (lf 16443023509) (lf 16443023509)) (node (lf 134705007206611) (lf 1080977167783559246) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 666607514862911496) (lf 16980549861) (lf 16980549861))) (node (node (lf 270351) (lf 837761900606865448) (lf 945870276460675120) (lf 270351)) (node (lf 16980074653) (lf 1117024657037197336) (lf 16980074653) (lf 16980074653)) (node (lf 68725987057755) (lf 860288693293219852) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549869) (lf 990866691792273416) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9002947933666353479692) (lf 4764803079)) (node (lf 57727112241189) (lf 119859854442586) (lf 9003074068540780544074) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 8855364989270316662824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 1098983323848310826) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 3293533) (lf 909817289648767012) (lf 9731956871)) (node (lf 1071961176664260774) (lf 8855301925681393827856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 9150449853951027707962) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225344864161882050265136) (lf 1062958370959122502) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429642887) (lf 954870333050617872) (lf 6789203553321033809962) (lf 14429642887)) (node (lf 135801968418983) (lf 954863182198259736) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9150666042126304673878) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 8117306057544056471560) (lf 2039929) (lf 2039929))) (node (node (lf 1826971) (lf 981880387217866798) (lf 7305793456577180106802) (lf 1826971)) (node (lf 11806492703664705568816) (lf 8855220867485170778140) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 68725718556701) (lf 1098983321835044876) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 738667307924226060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2751668233) (lf 3408183) (lf 828743699055116308) (lf 2751668233)) (node (lf 57728185999369) (lf 783705503086870544) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458688525) (lf 9150666016837537234984) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 12818645040) (lf 7315742795) (lf 7315742795))) (node (node (lf 79724190736521) (lf 3375473) (lf 8707691955289546227748) (lf 79724190736521)) (node (lf 7583834161) (lf 9150548910053085855760) (lf 7583834161) (lf 7583834161)) (node (lf 102158438020455122562727954) (lf 8855392024062220468288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 122609505992784) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107389979) (lf 102265520603160) (lf 8707800044979138199594) (lf 6107389979)) (node (lf 66524816023577) (lf 1080969471201902616) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120885273) (lf 860277697908342792) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 765686710423339016) (lf 8389615675) (lf 8389615675))) (node (node (lf 6510092321) (lf 1116999922186387510) (lf 7748569357542543196210) (lf 6510092321)) (node (lf 1613893) (lf 9298113862040845713436) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 6789167508031340363788) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335435) (lf 3326211) (lf 7305712370893166362636) (lf 1335435)) (node (lf 1026913085091496068) (lf 113262784528460) (lf 8707854095871248138296) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 7084369471799921393704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990887) (lf 990882084351082532) (lf 1990887) (lf 1990887))) (node (node (lf 13624369291) (lf 3260741) (lf 9002893894868871446548) (lf 13624369291)) (node (lf 837765199679471754) (lf 6420223621556246741008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 927837187193028654) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399416036) (lf 990893079467360312) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403094675) (lf 3539325) (lf 1098968476817358884) (lf 10403094675)) (node (lf 1466517) (lf 1116978477548142616) (lf 1466517) (lf 1466517)) (node (lf 64327135158293) (lf 1117012562409111628) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 6272523563778688778248) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506572230797) (lf 756694358065217564) (lf 107759119401008) (lf 121506572230797)) (node (lf 11585104751532957843482) (lf 1135023662652096536) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003542139091) (lf 122604674154504) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675347548) (lf 8707691939896383438856) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 9002893890470824935436) (lf 9463472261)) (node (lf 127004935774343) (lf 1117005970372755534) (lf 1062957271447568452) (lf 127004935774343)) (node (lf 860229) (lf 864783493874843688) (lf 860229) (lf 860229)) (node (lf 7315693605) (lf 860285396771553322) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771571798154) (lf 3293523) (lf 6567806592340562624548) (lf 85771571798154)) (node (lf 1351139265060618252) (lf 7084369458605781860368) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843434573) (lf 9150422830154240180278) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1062957277017636932) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046451145187332) (lf 878287698908119056) (lf 8707800042780114944038) (lf 10182981046451145187332)) (node (lf 31339772796951) (lf 95662612267032) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 9150548947436481200212) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 666607518621007880) (lf 8121147447) (lf 8121147447))) (node (node (lf 188431) (lf 92369916264488) (lf 1098992666072973360) (lf 188431)) (node (lf 2072733) (lf 6862945485923151052828) (lf 2072733) (lf 2072733)) (node (lf 51133398294557) (lf 891817738975625228) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 1098953083654569992) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 1098955282677825548) (lf 11208302727)) (node (lf 31338833174537) (lf 1135026963804553306) (lf 1099008059235991656) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 8855392010868080934952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 107764957872176) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3440993) (lf 1062939679261065252) (lf 13892706443)) (node (lf 3288719401) (lf 981863889644388368) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 8855419042361449857082) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107217) (lf 945866985240674378) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 89619862126608) (lf 7674674290458467172394) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 864793387331960856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1135026961187078234) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 6272640657369000624136) (lf 8121032761) (lf 8121032761))) (node (node (lf 1826959) (lf 1080959579020197934) (lf 882803390479368242) (lf 1826959)) (node (lf 12953526433) (lf 9297996768450533867548) (lf 12953526433) (lf 12953526433)) (node (lf 105181121531399715726983196) (lf 860280997248581652) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023663) (lf 7453223273088327909388) (lf 2023663) (lf 2023663)))) (node (node (node (lf 756683911430455428) (lf 3277113) (lf 936830091722620948) (lf 756683911430455428)) (node (lf 101716168319113) (lf 79169937670160) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 7822239238048180518958) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 134153237332016) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 3506545) (lf 7674728330355460833316) (lf 114908697043081)) (node (lf 91882494649641645491159056) (lf 1116971880478933008) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 133605361361107) (lf 9150566950839874437184) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 115461539561554) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698127515) (lf 10939367448) (lf 828760191729549360) (lf 14698127515)) (node (lf 12953526455) (lf 116553870311448) (lf 12953526455) (lf 12953526455)) (node (lf 991317) (lf 105012487651336) (lf 991317) (lf 991317)) (node (lf 16980599003) (lf 828737101985349640) (lf 16980599003) (lf 16980599003))) (node (node (lf 105563922071696) (lf 927843788759089210) (lf 990889781536456754) (lf 105563922071696)) (node (lf 125908377182341) (lf 981870487116922908) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827035) (lf 1098983322371915796) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8117333081340843999244) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17249018049) (lf 828739301008605196) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1116994973108994106) (lf 7305793459875714990136) (lf 417827)) (node (lf 1026937276495052932) (lf 1134992876326617116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843877) (lf 882810541331480612) (lf 843877) (lf 843877))) (node (node (lf 92368641532036) (lf 3522875) (lf 7231925398996240449556) (lf 92368641532036)) (node (lf 101166412513416) (lf 1116971880478343184) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132458639373) (lf 9150422825756193669166) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 909832140035276850) (lf 16846250155) (lf 16846250155))) (node (node (lf 936828446616682632) (lf 3342709) (lf 891802893152731172) (lf 936828446616682632)) (node (lf 11289920815357025861650) (lf 756690501989793816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8043744303020015894674) (lf 113256140750924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698373275) (lf 117658683621400) (lf 882806686598234160) (lf 14698373275)) (node (lf 136901614297257) (lf 136347495530520) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967193) (lf 891817738707189768) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 74773770403848) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3457297) (lf 7453313345080875483148) (lf 1089541)) (node (lf 56628540153895) (lf 13087014988) (lf 8707755023276515573828) (lf 56628540153895)) (node (lf 7047012421) (lf 7084387486198430908456) (lf 7047012421) (lf 7047012421)) (node (lf 1925283) (lf 1098983323445657636) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3260747) (lf 9002956945263654748180) (lf 42333143932939)) (node (lf 3288686629) (lf 7600815242275805528080) (lf 3288686629) (lf 3288686629)) (node (lf 131405532717255) (lf 8043744282121173909550) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554573168868) (lf 891820491177246788) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 12013756563) (lf 3506559) (lf 8707628905994274553894) (lf 12013756563)) (node (lf 1515669) (lf 864783491727163416) (lf 1515669) (lf 1515669)) (node (lf 5704818709) (lf 1117024657037197388) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028069) (lf 7453115184498247565320) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832378013) (lf 107212853313564) (lf 990900775847247920) (lf 14832378013)) (node (lf 138001260044443) (lf 1135024762163740696) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 860277698176778252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 7453376393276635529224) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 7674755338759085572108) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1117009268907638868) (lf 945864780378947654) (lf 8486285992611741450374)) (node (lf 7047094281) (lf 963862685006004264) (lf 7047094281) (lf 7047094281)) (node (lf 15906676933) (lf 1004410480452206634) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301739535) (lf 3440987) (lf 765702103586127908) (lf 5301739535)) (node (lf 91276186993368266130636814) (lf 837748701971038224) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 9150449851752004452406) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1004413780866187334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954848892909928580) (lf 878304191582781456) (lf 882798990016774186) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 95663954444312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 9150666041026793046100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130743) (lf 738665108900970504) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319063) (lf 837765199141748782) (lf 1062970465587003440) (lf 1319063)) (node (lf 516143) (lf 756690505747988508) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 990868890211549196) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 6789068428839538032652) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355901063) (lf 3440943) (lf 7231862348601457147924) (lf 13355901063)) (node (lf 57727649128485) (lf 138549404860512) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140427) (lf 9298122875837170237480) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500754985) (lf 122609103093808) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 26939175837705) (lf 3162467) (lf 7674647265562168016932) (lf 26939175837705)) (node (lf 26941189333009) (lf 927820694518611984) (lf 26941189333009) (lf 26941189333009)) (node (lf 131955422773392) (lf 105559559340096) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731837136) (lf 1062960569982378058) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1269787) (lf 1116999919636250640) (lf 882798992432857130) (lf 1269787)) (node (lf 35737953558553) (lf 1116994970222805016) (lf 35737953558553) (lf 35737953558553)) (node (lf 712789) (lf 9298276037806919712880) (lf 712789) (lf 712789)) (node (lf 1153058410315284664) (lf 8707610875103090622472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346525) (lf 864791194952532022) (lf 8707755013380910923826) (lf 4362346525)) (node (lf 581699) (lf 981870486714155036) (lf 581699) (lf 581699)) (node (lf 138553297944788) (lf 882810540257738772) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445859000902036996286) (lf 9002749775282748817420) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 936825693676109836) (lf 1335429)) (node (lf 1466531) (lf 105564055797824) (lf 8707746009480191049784) (lf 1466531)) (node (lf 6912925767) (lf 783718699239850024) (lf 6912925767) (lf 6912925767)) (node (lf 106994141370981130044981282) (lf 891802892548751396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3440961) (lf 7748434233061047418900) (lf 9597722763)) (node (lf 7181033515) (lf 7084252365015470014480) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114897932) (lf 8855301942174068244526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501035) (lf 105015306682418) (lf 8389501035) (lf 8389501035))) (node (node (lf 1204243) (lf 3187075) (lf 936838889426518052) (lf 1204243)) (node (lf 16308986035) (lf 864776894657298456) (lf 16308986035) (lf 16308986035)) (node (lf 1744981) (lf 116554675683404) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 129749620686943) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10477894764999764770828) (lf 13087014936) (lf 101162049536048) (lf 10477894764999764770828)) (node (lf 136902151184553) (lf 1080977167783411736) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398278219) (lf 936823495659749384) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 7453286321284087955464) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 9002839847275296391180) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 138549404860492) (lf 9002920942854914785348) (lf 88859811084653856798556166)) (node (lf 5436399625) (lf 9150422822457658785832) (lf 5436399625) (lf 5436399625)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069))) (node (node (lf 1946263557) (lf 3408207) (lf 6272640672762163413028) (lf 1946263557)) (node (lf 7315218469) (lf 9150341744470226436112) (lf 7315218469) (lf 7315218469)) (node (lf 8191291231262545068174) (lf 1080959575597514798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 1004413780731969604) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 102265520676922) (lf 936839987327270950) (lf 1220629)) (node (lf 1351829) (lf 92365419511832) (lf 1351829) (lf 1351829)) (node (lf 64327672045589) (lf 8855401038958056620110) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 9002641686692668473352) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345229) (lf 1116999920441557020) (lf 990902974870536240) (lf 14832345229)) (node (lf 16980123835) (lf 131948912312344) (lf 16980123835) (lf 16980123835)) (node (lf 1810525) (lf 105012756086796) (lf 1810525) (lf 1810525)) (node (lf 17249050861) (lf 9002920909869565952008) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 8117504218126684389388) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 1117010366271782998) (lf 9003074066341757288518) (lf 26940786663461)) (node (lf 50032947060747) (lf 1116985074618302504) (lf 50032947060747) (lf 50032947060747)) (node (lf 15369543845) (lf 105014769811498) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723143) (lf 3178845) (lf 828752495148138532) (lf 5301723143)) (node (lf 131403384971431) (lf 7822284257551779889168) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 1116992771199860790) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 108864469794886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 107212048007184) (lf 93465468076074) (lf 12282159251)) (node (lf 135802102669479) (lf 837769590141796376) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 1080981565830070358) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 7305649318299359805448) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269911) (lf 954858789453594670) (lf 1099008059235991600) (lf 1269911)) (node (lf 1564847) (lf 7084333436405832597532) (lf 1564847) (lf 1564847)) (node (lf 68725987057693) (lf 1062926485121654796) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 9002677717688710758412) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 9002749779680795328532) (lf 22541666230281)) (node (lf 31339370061833) (lf 1135043458626453624) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710789) (lf 1080956277062631464) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121032745) (lf 115461539381296) (lf 8121032745) (lf 8121032745))) (node (node (lf 82209907429036952849072140) (lf 3211625) (lf 7305739405685070168100) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 954842292282884112) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 8855365002464456196160) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 945870277333106768) (lf 7986913395) (lf 7986913395))) (node (node (lf 6107144219) (lf 95668450738200) (lf 8707755008982864412714) (lf 6107144219)) (node (lf 66524279136281) (lf 963875879145439256) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272537) (lf 1004379691844468744) (lf 6510272537) (lf 6510272537)) (node (lf 140754200461496) (lf 7231889363602151653384) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6509830169) (lf 107214598307894) (lf 8117477217419641045042) (lf 6509830169)) (node (lf 1630403) (lf 927827291588378652) (lf 1630403) (lf 1630403)) (node (lf 1135028616763703452) (lf 936830092729516052) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 8707610877302113878028) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1062926485121531916) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1116998271643877440) (lf 8707773031077955321912) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 8855220874082240544808) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 945860936114782244) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3547567) (lf 7748515297854340235284) (lf 11476787339)) (node (lf 102816082649227) (lf 8855139796094808195088) (lf 102816082649227) (lf 102816082649227)) (node (lf 100948774286038799349235726) (lf 95663954690094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501005) (lf 909832140437930040) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570207763) (lf 3416479) (lf 990882084955062308) (lf 5570207763)) (node (lf 12416606357) (lf 981870486713761816) (lf 12416606357) (lf 12416606357)) (node (lf 64327672045651) (lf 117654187327564) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 1099008066416705644) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10478164982626875768844) (lf 136352529055768) (lf 909834881834975280) (lf 10478164982626875768844)) (node (lf 67623924949035) (lf 116554675683352) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 1004423672310235144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 9002812823478508863496) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 8117450174931155845132) (lf 2483200005)) (node (lf 127005338443943) (lf 113262784675918) (lf 990899677141106756) (lf 127005338443943)) (node (lf 663621) (lf 7822284270745919422504) (lf 663621) (lf 663621)) (node (lf 7047258149) (lf 1062954526560845862) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 3162451) (lf 747687705076613156) (lf 702640716170477700)) (node (lf 7315267597) (lf 783705506442493968) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 9298276001523035996206) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 107764958167108) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046451145187346) (lf 89619861536784) (lf 8707691956389057855526) (lf 10182981046451145187346)) (node (lf 1098979476094877844) (lf 819750793317302296) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510330785941) (lf 1117005965339394126) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 6567707497755597504520) (lf 16980549845) (lf 16980549845))) (node (node (lf 778273) (lf 864783491727163427) (lf 990906273405468720) (lf 778273)) (node (lf 1581213) (lf 1135039055815114776) (lf 1581213) (lf 1581213)) (node (lf 53332555816989) (lf 882810539720867852) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549853) (lf 8707854069482969071624) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 990868890815528972) (lf 4765048839)) (node (lf 31339370061863) (lf 1080983768276009050) (lf 9003074071839315427408) (lf 31339370061863)) (node (lf 99740291233316286277107722) (lf 9150512894450206359592) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274535) (lf 105015306240048) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 3318163) (lf 936838887815643172) (lf 11745239183)) (node (lf 1071961176664260750) (lf 9150449830861283524624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 1116994970222952506) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991998988336) (lf 1099000917913403462) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429905047) (lf 963859940119330832) (lf 7231925411090868355114) (lf 14429905047)) (node (lf 135801968320663) (lf 100062001020952) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9298276023513268551766) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131113) (lf 738665112659066888) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237135) (lf 95668451147822) (lf 7453367409167124955186) (lf 1237135)) (node (lf 11806492703664705568800) (lf 9150368772665060474908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718491165) (lf 860277698713649172) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 6789140486433576091660) (lf 2105535) (lf 2105535)))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 882786895388868628) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 819734300642705424) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 9298239969427482083368) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 6980100144) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059469) (lf 3408241) (lf 9002839860469435924516) (lf 114908697059469)) (node (lf 7583703057) (lf 981863890047156240) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 9150539929242110165056) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 1062963868517261392) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361555) (lf 107214866432024) (lf 8707854088174666743850) (lf 10537361555)) (node (lf 66524279021593) (lf 1116998268757737496) (lf 66524279021593) (lf 66524279021593)) (node (lf 794709) (lf 738665112055087112) (lf 794709) (lf 794709)) (node (lf 8255135803) (lf 8707628889501600137224) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813393) (lf 1135007172595253302) (lf 8117504239017405317170) (lf 10805813393)) (node (lf 5704884293) (lf 8043744272225569259548) (lf 5704884293) (lf 5704884293)) (node (lf 778331) (lf 81370840555540) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 7231889365801174908940) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597579) (lf 3211529) (lf 801717706465624076) (lf 1597579)) (node (lf 1368103) (lf 116553870311459) (lf 1062950674377801784) (lf 1368103)) (node (lf 1035945575395639430) (lf 7822239234749645635624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 105014367158308) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3293509) (lf 891794097059708948) (lf 13624500363)) (node (lf 1053944579064422562) (lf 6715371526736136437776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912858300559) (lf 8855364992568851546158) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399416036) (lf 105015709335608) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 3359103) (lf 9003074047650059616292) (lf 12013707411)) (node (lf 2007219) (lf 1134992876326060056) (lf 2007219) (lf 2007219)) (node (lf 6241820741) (lf 1135026961187029068) (lf 6241820741) (lf 6241820741)) (node (lf 16712114419) (lf 630578717843881992) (lf 16712114419) (lf 16712114419))) (node (node (lf 14832345243) (lf 783715955829489692) (lf 1062957271447273520) (lf 14832345243)) (node (lf 12550824107) (lf 981902372551442456) (lf 12550824107) (lf 12550824107)) (node (lf 138003542139083) (lf 1062924286098661384) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498824900700) (lf 7305793433487435923464) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 7674737324360576057356) (lf 10000343173)) (node (lf 100617059360903) (lf 1135020366734786638) (lf 1098986069003403332) (lf 100617059360903)) (node (lf 565257) (lf 8855301938875533361192) (lf 565257) (lf 565257)) (node (lf 7852564549) (lf 801734198536060970) (lf 7852564549) (lf 7852564549))) (node (node (lf 85771370446980) (lf 3342675) (lf 6789167521225479897124) (lf 85771370446980)) (node (lf 1351139264657915916) (lf 819734303461523472) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 44535523155985) (lf 864791189114060854) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 1062957271447494724) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 756694357259911184) (lf 945847188192903206) (lf 10537312403)) (node (lf 31339772698647) (lf 927837185984806936) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 981901273442500692) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 8707529810309797806088) (lf 7986667575) (lf 7986667575))) (node (node (lf 516111) (lf 1080956280485314600) (lf 115455700910128) (lf 516111)) (node (lf 138551351525532) (lf 7084306414808068325404) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725718605901) (lf 1004411577950584844) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 9003074032256896827400) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 9003074034455920082956) (lf 13355786375)) (node (lf 57728185999399) (lf 131952334995552) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 9298113868637915480104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 107758515421232) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 3473761) (lf 1098968476816900132) (lf 11745222791)) (node (lf 4362477615) (lf 79171280273424) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192721) (lf 1080966172667281466) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347153) (lf 990902975072010314) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677893641) (lf 107212048171024) (lf 828755796904312874) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 102259682131992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 9298276025712291807322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 747672308155727880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627507527822) (lf 1116988376039227438) (lf 9002893911361545863218) (lf 8191210140627507527822)) (node (lf 17248559289) (lf 864776896805077020) (lf 17248559289) (lf 17248559289)) (node (lf 139103053766869) (lf 105013292957716) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 7674584201973245181964) (lf 2023647) (lf 2023647)))) (node (node (node (lf 79174032212100) (lf 3359035) (lf 990873288056373268) (lf 79174032212100)) (node (lf 828755251310133384) (lf 954842291477086224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625501773) (lf 819750796135940142) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 134148203995184) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817677) (lf 3539313) (lf 882795693897973796) (lf 114909770817677)) (node (lf 1466419) (lf 1134986279256850448) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 1080969471202164800) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 115455701016658) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 13086851096) (lf 882803388063301680) (lf 12550627475)) (node (lf 12416639145) (lf 117653516156952) (lf 12416639145) (lf 12416639145)) (node (lf 696345) (lf 74773166424072) (lf 696345) (lf 696345)) (node (lf 16980598971) (lf 882780298319101960) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 102265520914490) (lf 9003001997752602951730) (lf 1335331)) (node (lf 125358554259650) (lf 9150566931048665137180) (lf 125358554259650) (lf 125358554259650)) (node (lf 1827031) (lf 860278799299035172) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 765688909446594572) (lf 17249050873) (lf 17249050873)))))))
set_option maxRecDepth 524288 in
private def p33357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb49325315841a4c52978c1f325e14b563fe92d4a5ef07ec97b52e587e24b92974c70925d14b761f892dca55f0f9495752bf80be4afa919c3f12465100e1f68402a54b0fb495252db8bfa4b6a94fc3cf253d4a76327929ca513178c94442d5879e0b5216dc3cf05b512d630084b4853b083414e42a1841a0a8214fc20d053d16962fe85a488030fb4200440787da101a1ffc3ed07fd117e1f8845e88bb0fc422e44af8c0212ba256c601095912ce30084b286b70f341ad435f879a0d7a1b0c3cd06c10ea61e583a88493082c124424584160912125c20b04950a8e10682a2a4ef025c93b450d87e61432283c3f30a0d090e1058242883f0fbc20f45638bfe158a2b0c5ff0ac1157e2ff855e86b30f341ac435d879a0d72189c20f06250a9610682a4883b0fbc20e441987de106220dc3ef083511861f8846088c70fc4231450b87e6142a2adc5ff0ab515762ff855c8b5b17f42d645a98bfa16a22d3c5fd0b4d16ae2fe85aa88430fbc21053378c924b9a983c20d260d4aae2ff92aaa56b0f3495a48bb809622ea99ac6b70dd14cce14690ba85af090c124865d05ad4cc616980df1217035c03e4877921621da997c06103bd4cb694d8304a6534ca438a532b8d6e1b8a994c89f12094c9e4188904a64b191c20353238d321a6c3165321830a23ba168c7e705a2077a210c0690cc6108298fc0df01b6009298ec0110c2e030298dc2ef05e22b5284bc5130a52149484b4c1d879e035c94f4b51841201049858611018106460b681909083225c420440580861012591c6b30d6218b21b6c36d16a22c9c1b48b2296a30dd41b78c1c86db0ddc1b6837316a14136237848920994be632792f8a46b427428a9234a61f1f443ec87ba998f331c987531987e60fb42a351c3a342421428d91c2a62f17242e98d22a62b0fc4344862ca6270104988c05d00f9331e663837106ce3092663cc4106d6331a987cb5b16660d945bb530da6124c2e02e8248a613198432e87e6860b081c182450987e60484284482191ae2082983c689013e0a8a16cc3cf05b14c1616a93018d7e1aec3165049963a02a45434fc782c6057c7e35037a0924c0481b846f20b14c06824930108da40ea981c20904ee0d74125530188e641268259049090a40ca97fd07502be3df297ec7d90f9e1db291cc47508e248e231dc63b07f5227e46b889e9063235c41852cf87ca121c0c692af259e4bee4508833911220ca97cc04d018148a63319228a5ef035c08443d98fde0f040fa83d8a5eb1ab434986d6a5e71fc41eb52f18bea1fe426f8604a5df1bd4294811502720c14436882ca5db057c2948138a5d71bd429481150e2e4a6c183486d921e21b2086c6930d2a3492083c10d0392041a974c12b0a190d161e28344a5ab0f0496a52e7808e0302972c09508bd4b7e2ff86a7004a05dc0ef48639242218a943c8db1077245c41d477b8ef61de4316421d83f6035c08540c18412087205ec0bd00160302123c20b048d48ce04a8460a453082c94343e18792201c1c283e0a08f411c91992df2451411e823847108de414a823d2510912411a971c3c907c14b860b78598a5bf11dc23790348963180407184b0a5bb025423152db8f0213f42d452d98bea07d496a860525af224c470c8e311c14b560fa83daa5a7011408d80248807012c20152d181ae07ec08152cf8a62045409d42178c6e085a40fc84b1222207a966c6b70dcd4b2e07e80b88bdf062c2f752c98402212410b476f8efe1f9a3b5c76f0fa21daa963c1af017d4b1640087baa587080410b52c18f721a8a95fc6170c22107295ec7930a5e1c5a95dc0b7033206840ef52b980b6016400492b70746077a95bc1a301f602da95ac75102ae0d72452c8a5121e2262959c01f0016100a958c0fd00fd4abe31f80390a620fea956c51d022e04ea955c75102ae157a954c13b254f2134417c8f3105d4a960248402a5471ad437352a18392071c16c87dd06bd4a7e35b82d891df1df42d446eb8dd60ad41598f2c8dd73c6c15b8f58810f024c05b4085810e0024042411d87e20472372c6e50fa61baa08ec689013e1182001c003000223ba08dc11d0236077a94ec64722354a6e436890f12014a661f68647080512c636084b0a52f0fb424e84030c26118294ac3cf05ad4a3e30086c1096923be37a8304915b180425848a3921e2292407c80f114520f641e88fb115922ee1f6928e90b7243c42d4817902e22ea409c81311dd4a4e1f6864f080521be3ab901890ab2154488886ea523244442a528f8c96150420342d3879e0b4a454c3ed0805206e40d88a890a7243c429528d91be209e47d88268d4f05440aa80248d471a9c30986a2a517054c0a78024a5131df40be85a8a50f01a412441bf837e06ec3ba839d0f364a1643f892112254a0e1e083d8a50301e403d8024a4ff02a4074527da4f63fc415c9150a4f70ad415982a7200149e67ea90dd056242ea93bc20b059a0a7293ad11f21be0adc7f3527385720ad480c52718d9e1b3490f4d19970e348c2b78d18a42f49c490b8489241149c623b8471241d49be93791850d9e4802937c6cd0d92460a935d26b24db133c26c84c31a0d49ae9348d2109b62b82934c4cd09a212e4573526780c201940ef52658092101a931d26124c600a40168fc0a4c7498479880331e3149860158031006e3c6a92fc1f507ad) (ReplayFast.packedGroup 6 0x12fc69b417b879605ec0ef541f8f9e1ba2a0ec7f90d261dcc2da879a9a7334e46b0541b8d82038c2595419855a380a9bcc28d26f1505e440888ca82b024ca09c681054150461508097012604229b1c1f526c5218614682bd10ba2184431889105961efc941540f89b234e669384bb1a715036a068afd1602134c571540da81a135426f8d26a81b358426b8d22a8170bbc0548fd4a81305b43bb85b7280f0e74a02d2bd032544362eb86910fda07a426993a7221a4c32077c0ab03ca13540775403818e079426480efa74e4a340775401883e12d29ffc0df047e0b629fec03d016d4fee27b855ea7bb1b049ee53f985a6075c1b053f78d0e0a8a9fac1b907394fce0f484d3274d4fc63b9879aa7df4fbc60285d71a454fbe2e785cb17d54fb601f807ea7d70b4c14b928aa7d34bcc03f431186224c7a9f3c8b111bd4f960ab8560a7c7031c0628ca0837f0a340df530d8fde4c329f0d31f05b14f7e3ec85a8a7bb038c16c53db89624c1c99e482b8fda079434980a9105522d642188b4a7b31f3c3e993d78b564f560e888aca79b0e0c97187d10fa64f329e9c84103254af641f8884923b05b43ba891d0325443646f87c52579413e82782b322194f4602280868b2f05bc2cb53cf83a216aa9e6c23305b2075c1af53cb89ee4aaa99ec0e326794c960249324a79300fc9798024a78f074408553c5808610029e1c65f083d4f0641d8192a6b707d49ad4f639f623d4c12a8f62a77f4a0c0c9883f112505e60bb817925014ef605a92dea77705dc0bc8024a773404c804846d20194ede238919ea76b1d243f353b3889a4ec635784988e071c0c3f353af80be01fa9d6d3ad090e11d48cb53ada33611c48d753ab818a1ab441553a98fe24a0a174c0c505d203ba9d3c5cf274b1fbc30253a382da4e863ba839ca73f1a0414f539d8c96101a9cdc2b31ff54e5e3f89396a73320243745397a5061e6c9cac90311194e4e0f882f3015a4d9a9c8c28d07394e3e03880f0a71b0124200538b85a60b6435d82a2a713214445053878eee11342cc52f18b9e4bc29a2c7890b594bc60f484df05ee02a4978934511be06ec41380eea70b16b42d584f70be14e0e063849b086a1b629c0cfdf1ff60a9c807537f808a02e29b3d28326ce03ba9bed3470dad24763cd8841908224729bdc2b91ff54de60ba877707394dde02e8246a6eb1fbc2e58697261b4c3430253738c8e0ffa9b8c17d0b554dbe331841ea6db0744082535f8f6a152a9a2c1e926bd248e3ba89230d5a0a3447a886310fe4d1416541bf8eea1e6c0df891310c60b2a36dc7dd0ac11b5636d87bf0da94dae0f393698ff64a0a9b3c82911254a262ff84f725114d9606b9294a6c71ff49415361831a42029afd2f1250e064a9aec0d7267d4d6e3fe928325af4b5c302535982da064a9abc03d26ab025405f535388f640229a8c193269f4a1c302534d907e064a9a5c77d0b554d263de9282a68f225447f4837907620da9a2c1bb07394d0e9798080a683181447088fca67f1adc94a533d8d824a528e1d09723854cee40b889ca63723cc40a530d8f364c1648188daa607098486d52f583f24b8a979c05900b6077a422c81910894bbe0e188ec905703bc36b882b11fd4bb635a84b2a5d7004c03e52e188961dcc47152d98d6a1ba2967d01523960ac48a752bd91f21b5a95dc6b705a9239644388e4a57321fc1cd52b792061e7a168c3cf05a14a8602292baa4ff4c0c123525f80264ae216bc20b05ad48e61e79304a46b082c9864cc7840e4baa494c20725dd249e84b9234924b00ac97649238fda4bd2490c6392579245e1e092d8922b079493f491185da4c6a487c47724710db61b68cc692130f04979463b87ca18ea47dc039259d1b9e40486e691c717dc97048d783964a8210bc201042d232e01e92b687b70f041ed42cb878e0b2a14ac205052918162fa8604868f0f141a34231840608c2116c203045908be101822e858f0f1c163445587d211521a4c3c506910b261e382c8860f081c18348978782497a1ebc3c107ad0f561e083d487a70f041e943fb87ca0fea279c3eb09e510561f3841489e30fac27845958bee16522ccc5f70b3112662fd84989087225c4214895912e2252443c897110d20ae44b882a8387238c0e1483f91c620fa459c8e31165222647188ca9053238c41440079112001a428c88910a121ce44488729033235c40c48d591ae2352460c8d7118122f646b88bc91f323ec47c48b191f622c2430c8fb10c1240e48b8914918b245c46248ab922e22aa440c9171101217e48b885e91d32484474481d92422072461c921118521fe490887e91e723cc48148d391e6234a43ec8f310f9234648488d090d72424435487b922221ea473c90f11cd2036487880c916f243c45b47cd92521f3248fc9230f9923b649387cc91d724943e648e9923e1f32307c8e90c1d239e473860e908f23b4307484591d6183a0e1c8450385210e42381c2903b210c0e14007903a001a40cc819000d205640a800690232044003480d901a001a99cc04b0a7e101a1ccc3c307310e6e1e1839a873b0f0c1ce45978bee165a24bc5fb092d12562fd8494893717ec24d445387d2114a22bc3e908ad11461f4845089eb0fac27a532587da4c92990c5fd26412d4613c8b50880b0fb420248ef8bfa23ba989c27926254c2e105930aa4cb)) (q (ReplayFast.packedGroup 6 0x2472982d3050f3d515627f809317b207ec06b945107560a8c30d94051aae184c9738681076e0e64a2a945928ae2c1aa2ec03d00ba514c9855459a43e464487a82670cd22f22a2acbcb28ae517aa02c38b19c7201c97143999aae50142c3839903de035c27f809328a22f6414580a328b20edc1d582a30c36184c34092e728aa5174671545f98122f2ca2ec2f1232243748e5837d04da4c2c7c4545b8b6a3472a2ccd570b0e0e6434986971a4d50162c3839903de07ec27f809317b20a2c051836325c6201c40483b707560a8c309868125ce5154a2b869319c7302467185cf274605b4a025457a8ae09c4131911aa8af437413591caa8ab1fbc6178bcb18ea173c349891ca85350a4a2a90f304ca463aa2ac27304da433aa14cf7d1f36099c7a54d5789fe024ca144cd98eea4c321ccccd9076e0e6266cc4ff01260ee40fd87e90ff21fd4971838b2852359a1ccc1fb01ae13fc0499451059e0a2c10680a307720f24a1683e106fa4ffc97187d10faa0eac151862525a6514c01e8049043a12dc1cc92b517bb161c2b78d56873307bc17f831f06a6077c0b383990c0a161c2bd85af0a9635221ccc8d911b621fc41d839919b22f742e68192a8a74a2c012830b06b951461d5938aa89b1a9c2b0542d97b213fc04980d707564e2ca04c2a30c36092400480bea5a7024c10692d2a457024c05f50938aea354a670cf9d02be424a5ecc38909fe024c1db8bd9017e011c1444bd983f60e2497187cf01ae13fc1d583c90faa024c15180fd27b64f3434083b71012201c3f480a307722f64670940f28412f661458583245651443ba8bd902da4e8c442887f107e244ca26879b03261a4c0f18bae97b32f6458c8c0317de0dbc34984c32435336e0f4940889ff0ee406b81fb07924bdc96884b7285a13fc1c493cd25c61fa43e787d30faa201c40483b707560b645a88ce119b6160ca28c5891765336e25b8cdb28a2162458c54518b0e2c6c33486930d46513a66dd45319b648ac0f4860511b6237c48188f928a21f14a2a85870cd22d92a2ad4490da2161c5b2522b8b122d8a66dc5af0b9e170c9158cdaa8a70a2c3ba93a310fe244ca2885cf289951463cd8799287e1d64a24544d8b5e170c915942b8b122ea2915d30700f601e410692530b560fcc092809b25013386145922b19c235846b28c050eea4e8c349887f122650aa915c58516ce2c745da8bb90eea07a42e7922aa8730cdc17f8348a86b21fc9d1540186de052c39e834689ff07ec06b92d1285a4bdc1dc83c9286a1f443e987d5100e202416c84ff28720edc1d59400a893512415c82b721b5512680a82b51fc550fea1f9007056a3f5aa1fc2b9056e433aa1dd02d056643d2a00d4490d464c1c02e943b0546186c1249401039e0d7418d810d287e5134334944fa236472c159905aa89b300c6378baf016219bc1bb902aa803077c0ab940109c550ee02e943a821b04346b186971a4150fe690943f1895512ea25921f0eb64972a25c7570eba4882a24c6a318e235846028d2305e204340589016a8730f7ca1a4ba19aa22ec42b88ba09aa315cc2c48d50a743160c2bb8b9a8b2f1dcc2cb53178b0a160c58e5253a60e08342d6809b03020a8c3128024a4571a4c9864b5f8b0a2d7a886c6930f3d41660ab856299af16d458f4bfb8ee64c325afc5830ad62e92586d037121e48ac24492528253161c68c4125825204940ef44ffa5a2035ca1a87d31012201c3e787d10fd207eca1692f707724c5c1db83ab07be4c1c06b82d900ba0a2c25b944b2862416427f85af161a2214470860503d207bc58e93cb0ada2c52586c4b7286241645fd8b5f161a4f2c66b4b0d836607a458693a1163d335e66b8b25166a35563ba937499af355466b8ba30ada2ed26aacbb90ada2e9a66bc60511be23e4348930d0f8a0bc436b4bfb896e50c482c93cb0b0e15bc66b8d5518ca2fec6ab82f1221913fe10685a50b560fcc27f81cf013600941ae803f063e152a82cc5ed20b2161ca1c4c018b9617342d98c00a863010c04150598d46510c5af9059243b50c434a8bb6a0b341648e3925b243a09c4a1b4b5fa8862c44a248b5ea8974c1c9149440a8932e240f4877528624c32a23c2b7223150e6351943917d634a42e78cd6a88b13dc2ad5443a886172c2e78b10a8872e242e68b1ea88312d42715317876e4c5aa1fc66b287b0bc48e554318d2e1a4c5c24cd79a4e335c5c38d290d261dd40f7930ca62f4b440fd80d7285a4c5c1d59306a62f4b449e294351012201c1dc9317077250d42f888090d4650c298bc5f10d4650e46938d11189e2fac69482f10d264c5c8e34bf58b9617342e28bf4a86b07ec06b92d1285a4b8c1d5837d286a0b6402e930b0c360a8ca1dc00b010550e681b93ad287250ec1788bcaa87702c481b543981623022a18c587286240dc9d6943705e202c458d543781622c1aa1ac0d7059e4e2ca19c00b0026020aa18c57916f933763ba877319b950b694a82d30fa61afc971838906fa4c2aa10c0d703f650b4a109295285f0e243e992e2a85b0ee46b283ab19c21dd41db8c0502da0a2c049839d285221fc6b089130d261fb4a15d3ef0f3550a640483ab284f0a8c340932aa8430f24a108afd03f6035c94a82d30fa64b8c1db942586fa0b5ca11c009002602faa10c3b701ca02f2575d42115fa12ec575542189aa) (q (ReplayFast.packedGroup 6 0x396a767c36906ea2cda409c7590e290a9621e800304aa0a9410b8037063a379a152cdb71096204c1528ebd1d9e000c32b82550ce25334a69c31f1d850a961528e45054e3972a68ce45299f0b0c72e42a587960f3c34082a4a99b1d6418a8e92a997006c18954c9856a0abc71d54c785c20bcc6474f05822e0f2c1e68e2d06261bfc7824e05822a045c7028e2d1c2d531630d86a4a9470f2c1e683cf1d4f0a7ca51829c9adb186c34e4003800635b475354c38c22186c350411f87960f3408f8312a95323cc38a4ecf8d963972753cea71d9e3ada152c09305493b3ea5484251d9d3a9ea54843d08623a9a6c3c689013e0a926b6c0031ada0f3c1e6861104960174a548d87086611247674d879b0e10c46cc54c1a96e345c0948b7ea97f52dc5bf94bd8b0e345aa5dcb87296752cc66454b982be35d2a5bc54d1a3215b42ba8b82a96b186c23054b386ce0dbc6754d6d800635b445454b1822a36f49938924a95f161c6a54dbd8c6636f2a56c02d042d52ae2b78d5aa54f19049614af38aea161c5794af595ea2a1c2b78afc9c1b1f5c1e687e107923832724c5fb01a2070a53bca7706d229ea706c3910e621d926bac115254d35b6a5483cb079a0f3c004800b00860134024824b0c360a946b68d751c920ab47064dc9909e20c40af81389aeb0f2c1e782a5086635d41568d7a9b7b1bd49324d6d9b9236f421a8d6ca9530f341e794a78cc601a41254ea59d4a1d743ad8f129d4b3a7c3ab8ea4a94b00dc0ae92a6a947186c009824aa94319fc96e549f8c8e100aa4ec07f2937004c05c5499893a0472a4bc38d05015256025853f0801524e0258400a923017c20f408d811a19e422b548f8c960ffaa46c84f10625212a45c7b9291306bc1df54878c9651b2a42c161027151be0d783cb07921edc1df52b180be4ac2932c7570a521c5271cc18b1c671e341df4dff8c9638ca6d4cc7b06de2cea001c0031bfe36a40018dff1c6e5204a374e358a7a0ffa719c53d24c938c638a8e2f8aea13ca716c3cb079a38a609587090625376e33f869c9b5338a41538e2c998b34141b78cc49af31384085400380060cbc6ed4003866235e471a83251c621f5c3f08e390ece18cc3ac83251c620f3c2948e2d063638bc37a947f0e2a2404436800306ce0b7c5a54d799af238d46d483251c621f943eb87e1079238b4a4280fd066238cc3748e390ece1b3c3ac8d04a90b38d41928e310fae1f841e783c9066238e43b3875915ae0b846484d799b5238dc71483251c620f2c1e783c91af205745ae828d167538de1e583cf28f536a61928e3107961f5c3f083cf079236a41988e39290a38d43b3875919aa32441468e29290238dc15b8e2ca90b36a41978ddb00620cc471c831b1c5e0c94718948528fe18e471b94811c520aa47165485866238e419785291bb5520e026864f080d52061e583cf273d51fe37a811528fe0c14438886d1062240409c83750e2951fe1b4836728fb04e49938714a8f7024c14e52a782724a9c10b5479806e04e4a3bd2a7258551d63eb87e10ed951ce37b811909e551c63eb87e10ed151be71b82b91b5151b602188a8a8d71bd438a54698fae1f843b25467879a0f3ca32c05d04854bb627092ec87870f0c3ba88e8a6cf1fec0f882fb26cd518e106820b05a91c1e40286e28e071c1c381545d8eea1e6aa2bc0ab03ca064aa2ac64b254951463908733260150f6340869ca76303449d854258fa21f74371459991c2222430281b30b31207e40f92c2a843061c3c485a8a813034c06a8024814f029c0b581929aaf05b43ba839a99c71fbc2da860497b31cfc0a68346910707ec43ac38f19c513fe14693a2873307ec1e480d709fe0e6494a82d30fa64b8c1db8389284921762e781928cd721dc44143998cd60e646ab83b9021919ae42e83991aae2f6463783b909fe07eca028d570732217406b809328a2087c5ec8d611ac62ebc3f5942106fa3334a00887510be0eac049828b01460a8c33582bd04ce0afa58fc5d7123919ae30d86130d0219aa42ec0d709fe024ca288bd910ba50243f68b1f284150d6440891ea8430e640fd940501ae13fc049945117b2083405192e30fa20edc1d594210546186c309862528ba4b9ca1a8bc71856078c48e85d7189550d61bb9428a81321741cc8bd909fe024c0fd9405077250246b28c7307560ddc17882a30d024642a04c4ff01260df4a1680d709fe024ca288bd90c36092400483b7017d21761cc83b910ba2eca58fc3b707560df4a04485d87320a2c27f80a3163e0edc1d582f1057a2c645b1943510b950b61d582a2963f0e645ec8b2e8cd74c2c973946087330e640c5945506fa50b21ccc1fb280a0e646ab84ff01260ee4a2b83b707562c7458f8b1b054619aca3186812879518e3488b10a8c3472c7dd82652235515e0fd940507322f641db8b06a8ab07eca0283991aae2f641dc945528ae2cd43498b30a8af515427f820d01262f640fd80d728a24b8c3e883ab0546186c312945d043a12dca028d570c264b9c1db839905160ee4a1494610d26515c58d546197722edc33582f11f0e517e13490daa8af07a49d3869311b250d45b2545589fe08340498bd903f6035ca2892e30fa20eac151861b0c4a517430992e70d025154a2b9428a8ab51540f481fb07564b8c3f4940507322f6427f80a307722cd459294598b9e) (ReplayFast.packedGroup 6 0x19e6435885687cb006c05f4291a522212a116c5891809089e2b9813882b708b41138da7023e0f9419b8643007619e4321803b0a1e1bfc427889f07f6056ca378df1052211b47028dea82b700ec37f884f10620f2c1e486f11d0220840c5815a9043143c0b0813c8dff190c41046f1822a00ec2878003109e20c409d81390dfe0cec37846ff831610fc21b8d811c4e3a62378c3cd0b1216143988cce8cf3143c0018db31b4a36d408a86f087cb369c113850f023e0f946d98da51baa1bd408a80030dfe378a1f2cda7044e0f94194854b07960f24a4543e587ca38dc7118e5287cb38dca6442919be212146fd422d844e143c6d3811f00063a0c6db8de7045a0cec749811500060ca476186f529b2378a116c00329b200dc08a800307ca08b2113cda7044e0a42303c86d109108b633c884925861824303830510aa08b233cc85310da19e21f2ce3729a10a466db8e371c8a047c7418de7022a377459b83e518fa37941948ec30c820f3c4e883cb190600dc0018de305260a441124de59c6e3914a6780029bc700dc3208de3258531f671b8e4500060f341e794cf18f92cde71b8e451bce000c1e683cf0a522cda6eece371c8a379c00183cd079e1bd459bcec306523a4c72e833b02c20b0c59b43e59bce000c1e68e9306763772113cda7023e000c1e683e51b6636941138db50676149c6eec16116a9089e29382271bab0ca46ea4227823e36cc08a86430076000c37a8de30dfe4b0a112c203044a089c42243e587ca147c1f285271be251bc2928dfc9977079c9df43e59c6e0f946ee8e371c7a0454321803b000632ec72083291caa1bd46f192c3049e38ea6f1c3cb0792213c426883111e604ec71c87169977000c1e683cf07920cec63e8cc105be38ea1f2c3e5087a3a3a1f2cde507ca378c1538e7c87cb0454321803b07ca000c10183cb079e1bd470b92c319760894113822119060a4414988449c2f1bd408a884f109a20c44798ded8272162438a4de5854e377a6f1ce171bda378c0018cbb06760ca46f24ded8c8600ec00183cb07920abc6f6811519760cec1948ea30f6a0efc0c581af02763a6c417846d113a0fea65dc3cb079a0f3c65d828d18f937b6321803b00060f2c1e48e910f6a0efc19481af1d023a2c128846d1bda4b0a70bce1b1d0e37ac08a8e17055e3b92713c0fd1b21385e321803b00060f2c1e487b5077e0ca40c58e171d2d386e1578e051c363a42711c2a71cf1386e00183cd079e39e41618c7d06520cec7514e1782760944a3b4e058f6a381237bc1190dee13d2708ce371c8938163228df58cfe1a926f6c84f113e0fea6ebc03d2561369e703843d1c3d19e611683238c160c120adc737077d047e0ad831b023e0c7c713411f82b60c6c6d3811f1c6e380218cc89f255d047e0ad8e2d0636385c37983191b4e381c28c8323023e375c1e583cd06260034087801b007219e46f68e232942163427a88bf106638126f6c15b1c5a0c6c70b86f30632369c70385190646047c6eb83cb079a0c4c006810f0036386c38b878d079224846fa46799c2e14643798e1b0e2a384433c8ded007220bc40b8e2f9c5e04e26f6c3e50006080c6f6860e9c3700e428c89051062381609d818b017d0c8e7168e170a321bcc31186150646388c7028edd0e2e240445b84f50b1a4b74708858f1c66386a76ec6230c2a1e343524323864638167028edc86470c8c76ec31d1bad0c8e3118e2d1c2e14643798323120a1c5c3c68edc86471bcc1914edd87960f243c98df5a912386a6f6c6571c3d0c8e28d88bd113e13d4957858d08de4b74708431982b60c6431f831b1c0d0c660ad831906460c6c71343238c6a0c8c70f43199c0e0c8c761415b82b6190c32094d2854b1454a42415ba9b60c74152815b06311bfe1278dae863338b40018df51dfa0c6437f824f1ce91bfe01d8dec863338b477e851b022e00ec00183cb079a3c4c37f831906263a7c006801504a24b0c42788310272057403f8d98904300ec41092c29b8b006c00680ba9b43004c05d4d91807a52726b8c00d003602e2410d4cd00051bb62d685ec82b70c740ad8da51bbe38dc1538ddc82b7000c6b8825101ca536c01d831d2586213c42688311042227c47994d51b42056c29386ed000600ec378c251291a4b0a376c10f1e09056e7168531255e1bb46c881170de64ab409c871502b61bc2376c53101fa371437687150eaa3b726e2c53107960f34189810f1df6371409c4edd81fa00f42988e2d041e0f2c1e683c906da01e477d8dc50272043c08b83131dda18a42328025012a3b726e2c53102b6371277dc5311c5a0f2c1e692ad02763bb4087847b08f20c4c7818efb0c461854719c7b90d4937161e583c903161bc471987188de31c3471682ff07960f341e4836f06ea32e4660816d0a9216bc0c9883910fe0e6c6ab86f10e2d3686001803b04a24b0c42788311c5a371408b851b290935c6a6d803b063a0a9471694dd1ae237146d28db51bda0c646ea4d71807638b46b894d729be36846f6843f1b21368618c843f1b41537e21f8d80a9af35c407e94d7086e3a62a6bc03b1c5a0c6477e8f131bdb535c9614d71887e35c407e84371bd95376001824f062a396aa6dc2a51d6d53661278e5ca9af1bcc28e81171092213c42688b7106223cc27981390aea1c52a6ac05302ba01daa66c24f04a2)))) (q (q (ReplayFast.packedGroup 6 0x37f42268e2f971a15b45c84dfd8bfa2ea45c587d50fbe1d946fe4e279716388e3ea87df0eca52da70dc48707f5385e5d48dfd8ada2eaa6fdd3270e2d378e19487ba962f3c2c6f183bd1bf617f46fe8b170b9a2e026fec5b70b662c426fdc5fd16322ea42e08b829be30d741af830d1bd708ec3164de39e16378c6f58bb30b7e2e0a6f5c5b50b662e226f1cf0b0bfa2ea45d685cb17011dbe3b78de31752173c5d64de38b6e170c5d94d2f8bfe17f46a586011a5a345c9728de2973f2e7c26c8d2e9bcf073437141dd9bce07360ee81cd0c8e51b495281029bcf1f8c3ea86e29bcb17f430092e51ade37342448f109a5f18042ff8d2f0982353a5cfc5ff0c0234b42618d4e971718042ff8b8b0bfa2e7c5bf8de71bca11346e68f111dc60ac408e8e509bcb18042ff8b8b0bfa2e7c6b78de49bcf18042ff8b8b0bfa2e7c9728de596fe378e2268ee29bbb024c6eac6810d460ebc1514dc98012184445448f191e623c2641cc831b99141e2ff85fd0a0d36fe42892c28a0f04842834db587e64ba26b7c5fd0c02335e33f845c990717fc3008441084e35bc6df8c7d80be106a57ac7ef0f3d2bce9d693b894433f1483d847120ed22f610582090501206e034936e8edf2c5c66b8b188def14e42024457900a1db2113c8010edd04e60e2936c814b04e422b8c83014a0134021804b1e62045c379850f001600241138f590dee22f440d84f509e616342a684631ea211542a784911b6921565798af4844f089c37bc905009a010c0258f310de63d5c114c63324c9089e026804300963cc408b86f30a1e009c41888bd255a13d40c5818d0b1a3d543dc85ec82731bdc013813908ae320c2878229014a1bcc2f780430016089c32089050e2e1e343528db31b91089e379850f106222f411346f7804e04e422b86411906143c11480a50de617bc021804b00160ae415686f70e2a240448288b71062089e11384f28def190428786f309de15142098871120a1c5c3c686f70d4a0c1c6e4839305451bde7ca8da51ed5104e41888bd1c5d103e02b822e8453010c02582b31e6904e6052800b0096010c08b81191e6e0ab46d98f32814b010c026804b014a045c09c40a58086013402580a502733cc415c8f3f055a1a0479940a59906115c30d86f30086013405281390dee22dc4808dbd1ead04e615c8043055a0acc7c480430d023da2052c0a51442190402680430826215433986f30a1e0fac45f884709e6103c004861b0a9a107c0218fad0d020ab47b840a5804e2884320850f009a010c20988550ce61bcc1f5883310a24ab409c92c3031a0ab415980a5000e08a430788f3102e38c2114c24d0c3617bc0218009045205846ea8c7d0d0237747db4c7d9ed631f47ae4ddd9b4a3e226eacf991eda36947ce4a21809a010c30d86f30a1e009c7a486f7117e20cc6ea46f78a1e010c02680090dee13ca42ac201040a3d643408f4488272154311861b00860134006800909de0ac420982011ea23d147a48477073e0c4c95586f71441104e31c86730de60fac6ee841311cd3776013850f0086013441682b91e92375618a813902c23d2a209c02710aa186c379850f0086013400483eb116e13cc2a6841f1baa203420982b91e9d3756045840f1f4d215642a80430cfe1a246e4c2b9113f0ab47bb4855809a010c344867f1eb20ac47a246f78a9a153c20f8f4e88af010c0268f5b08ae0ae47df44578086115c7d7804d1eb6320c287800b0cfe118c2c68855116e1bdc6e48f9690ab320c021804d1eb6012c7a081170bde009c416850f0276063442a44578086012c7a0804d1eb6320c28785ef004e227c7df845710ab21547dc44578116045c0c684750b1e04ec41688a3116e115c30684f4913f010c026889e9b930ae41568fbf1ef21a046d94db588363d3a6d9c39f054536963dc8a1e990717bc1ff4a1f8d021a924e8c3b30545249634086a090ab0ab471986811ef1211633f8460905f2df42c38d0e8bdf0124021804d0096192c32383fd082214542f746078c0e0c1a333c27321bd17be2f786670a2642b2347c26d2959199e15c851320dd17be2898fce8823215420884490bdd1156045867508a917be79f8f3105723c62208c6130c5e1844013800b0012045c4e886f3124a17bc7ac8f1b082222dc4808c8288230fac27984f50a9a163420f84631e9e3d4432a808b0cea11dc50f8411108917be379811707d608046d28f2d0cce13cc27a854d0b1a107c2318f251e4e195433a858f0c1e3ca4479882f0e2e4ab43c685ee8ccf080445f8817116e214448082170e2e1c54333868f0c1d36963798da5117e22dc4288901042e19bc38a4da585721bcc08b84f30a9a107c2a78fac924b18bc3798925120a4992492c1171249320e3799264924b20c44924c7d8696092259bc83312492746317802713a23cbc08b8fe704da372496149d1822e274488f8fbf04da52949108b37062a4812408d29110212cde136802729712746224889f85723d6a22ac47708a92156308802700122154855906b05723f2a42ac855083e153459b89d11f76227c92e4b37a0ba3cac44fc15f113d27464e8815f05723d5a4e8c89f0572447244fc1170de613cc435c8bf10af20cc09c485590aa410488382b9249921562198fbb1eae0ae479548218ea2416237fc6130c22127420e801308c11bc6019802d1e45) (ReplayFast.packedGroup 6 0x52ae3978768a94b0e8c04d938aa9430e8c151549d886a4422a46c09305a5522e0e481a3010e0b4aa44c1f901794fce9f9948583ae040a10ec21d021651de06c86c2a8df07ec97140e79f3a039c816545f8d8213a2a27c1af0179507e3e987dd0ec94fce30986110fca4dbc081898901ae1b0a9f3c43f1ea54f9617982ef187d4f4606b82d286330c6443853bf987e31d41ba8b30a773483c2208f9ca767341416f8cb4a75b0bd41718c90a75731d417a8c40a753035c0fb810aa74f4e9c87d84771fb14e9e244846f1fb94e1e04980baa707004c03f536f838a07440815255a4824954238905ea6db03f499cc03d01754cb6626869718ed4c9e02f841ca64b128495f52e98c261844974530583ee040a976c1151a294ba6167824700260a8226ec2cf053d03c626e80f090c30b7c43052dd8fb6507a175c2eb2755204e31988128e2318e4388451b8072146a5fdc5b517f535d601b8d74a5975124a27510d8fda443242ec1e910b948d6a339234a0df0b848374ecd8b6e3b32958c0372585385e01a8e16844f0f2c1134e1b806a386a724c3c71c914ab606893b2a55305d49c342e983e20ba2949c80925c53cc60a98f308def192c37b46f180761bc2948c1e7275149a60f493a6912f1ff444b526581b24bb292fc389077d48168b982c3227542b60e281d1021141ee16f82dd137141be16e893ea0b3003c0088b229f9f01249aa4fb9a852098c1388f569b7f166c23148a18076143c1fd807d114209346df4faf8126016402e925f1f574e2c14e4fa98ea24f927cbc5e11f2d3e9e39e83449f3f024c04792949f3318149f3849a9f2f13dc7bc4f958ff21a4498293f29ef305f42d44f6d8fba1f6c3858b229ed7019c20d4f5d839e071c0d84f518cb610727a4c7e50fba17fc0aa85611e83018c0ef4adba4d22b6c56f84c51a0d2b6e26d84c115b53cde79b84db09b213345704f379e6e2bec2678ade9e6f13742688d209e6308e41af4f2984de09d4a2f4497818e132424b4f119e2235142bf8bb29e2315dc2c28b9c9e1707dc06a81de885f3ca47858f11086a10ba785cf291e163e842168fa29e533ca47984f3384fa0212794cf111e5210ba798cf0b1f3d3ca67888447244510be21792309e2310ec7884f27884e10e48824f11888210a4921442f888e10bc9124f0b9e163ec42138fa89e1710e42118faa9313180406c81de930f261c4c4862c9e0b1d54a5f48b991a222e2527ca4f0ade298a781c1f503da2ec2780c1eb03de2bf2078c6ab018e224c4488829116623e49c180f09df71ba414186b304953bd635c862c9ddb1f6c45649178ffa245a772c6930fda1b5a2d0c09d0b42118a771c09305453b763e987db0f753b4e3ff87649d9b05bc75dc1e903253a8e0f393589d370da41b38bb0892711a42498d089a2b1bd41824bf78bfe17f42e685b71a292f962ff85fd17ca2fdc2d98bf89d2f16d45c44e9183524f42747c05d00fd3a2e01b92a925853a1e13e80829d03045437a932d1b79395625e8c529ca706a49bf4e51877a02f271ec2790082030271cc03d01264b2a152c117054938ce28e87148a37146c70b4e3198de130462a4df9a52a092a6f3c27b2615373631186150d49320e04982a091e3320c6dd46718e2a23c43384d5f8b66357a026c04d11511c463c987109b3b1bcc38a4d9789c63aca6a6c4e31db534c634082a2971717f429e8b8a9a5f1f8c3ea86011bcd22d65f585b71a45164e45a84988b23164c2c892ee9a3301740414b1783ba11246cb8e3708623b322a0c43d03b9141e3d985ec83bb38c458b850703ba15046fc815f290e367258bc507162e3aec68c88bb1bf134662838b171d76192c0ee815f080a36725c5c7b70bcd141e7188d190bfa18045c58ef51a5e37349728ee30a0e3c442398f0b1c7238f46ce80fd09c9141e3008d190bfa34bc6e692e51dc6191c992946d1b3a141c71e8f0a9a5f07746978ee308ee11d47888f0b1c46191c6fc946d02be3672697c5fd0c0238cc6b7845d1e22184c245946d1e1638f46ce4b8b9a3234bc6e6846b09062e2a697cd1903ba1f542ff87df0bfa18049728ee308d2119c7888f0b264a14cc71e87651a9a3c046ce844d1c6e3b4c2a78d2f0b0e34c26f3c4e51bce138a720c61328d9163e40b88148a0f07746a6815f0b1e37e42838f009c7b077429f815f1bf1346668c81dd0bfe38f268cc7d50bfe1f7c3b28d1897172e2c7714e3d8aea52f26a6c1dd0faa17fc3ef85fd0eca38f4a558d4c9c7b17fc2fe8575295d38e62fe81af0bd138de2ff860118f938c675d8b17962e10947694e2f8c225312713c6472549388e32393389c2f11c41fd45078a76141a6fec5ff0bfa180422f845d0036188c286485790ae22825c5cd6f1e212c5e2ff8601087e106c02f8d9c83bb2e2c0ee856b170507762fe8b1703ba1e342f38b8b1c4635bc7718dfd0e6217f4713844d1c2d389e3008e2e9bfb2e2c3ea87df0c0237f2711c1dd0d2e3c426f2c04d252507763008e271e2238c477a8e231bca3aec27181dd09c9388e58b8b8917161edc7114e338bfa180422f845d0016184c2034de59bca11bc7714e318fc61f5425b86e11c6238cc5c184bd175d38ce25d84c7170938c63008b8d16f6134c5c74e278bfa18046b78ee31c4e2eb45c9844d1711389e6b78ee3162e1ecc5c587d50fbe18047138dfd8eca)) (q (ReplayFast.packedGroup 6 0x244430894af1e9643cca818447086a43c487780ff299d43b63ee865121da0db4a3b9505063e0d6aa3bc911191e035c36094b90216540c46b545fa236543c7ac50eda1da3d2c22090f29f3b193418d864f191e1b042718f9c972b15c42be8b94a81b3b8c04993b9876202fa9d5d3ab05da0bc46825331a772487a7cec7dd0fa61d9c4888c8f01ae1b04308810b085e071c20e835d002601a41b6938b07663e7499893e9a20a0bb4a6b533185ea0bc43498c429f3b487c7ce844724354326a7990c88cf352949e883111dc50bf633c82fca5ef184c30892f728ee0422988c43128191296252832526224cc4992945ea6630c9498893309933531c2668ce905be3262988c4a5064a4fa407e94b901ea03ec988807b04f6184ca848c8329de548e22194feaa13185c3f287e3294a4f440ef80930d4e0e346a8cb5f1aa22eba9f4c4a52a464fa2880d5092201442686182ab2211548e99283252216517aa69c09129a54fa625293e92621548604a80baa9fb2c041798d04a7d30c9413d86130c224fa4a7e910b259610b421c940d00be01fc021951faa324402a8ec04300fd442e9c1803d29a6442a9f4c32529722b5436093e92596542c216932728194fa6a52910ba7061f943f1803d11964fa26a3d4e91a8d3f968808fe508e2442aa8dc2e305e219a460c54d5a81a4b2c21394d52a330adc7ec5507966231dc9968c6f18d64f960f78bfaa62312941929311264a4f9407e945fa81a10c4965540d9fb60adc88453e5a622517c55c4c5d966231742bd8c6e95732ae417b82e305e22a72488d3e512220bd417b8aa2a623184c2529311281a0e641ee86110d8603640849507007a020c02f83b71f9e12baa83c3252a0d545ea6292f2aa2b00f4a62551181ae0f7468c94bea81b4c442528c8f01ae1b041928613266203ec01e94bf00ba53c47a884430856441a998d2cb0886542a988c613094a0c94a5c93e529fa2ae4a8a93112596544432592750eae5032988c03d26224cc2a7ed4ef29fa542c04983ad27f954563ed87e30fa61f741c28765246a4cc432592cb2a165446a8882b708723f62a88c4392201542e88882b71fbd538e17a82e329c5542615590c0a9af34142c18cfea7cf4f9c22284371e994f9e9f390fc991f323c17a82e305e23032882cc6f0b0a2cc2252c4a5064a535c88254eda9d22ed46a3857b1ac1535e14186130c2253b4a6494d72a02320ca8954d78c220a0ca6b94eca9ef10d47ed54ed8506184c08394f129da320c22294f6a9af53241679500a97b061c1d45105894a0c943098611220a52f43618c8f07ba4fcca85821ca97b441425283250c261844a6b83dd25a252f4a8892e91dc6024ca6783ad2a123d3aa6bc613094a035c19291050d82540c9e894d7294a185c3f287e30fa61f74a83864b0eca54549f981df012601249458390aa2b03fca89d2cb08921baaa6bc7d30fba041c0858ee3038e0e7c1b094d707215446a7b827329ff53fc88d54bd843a4fcc30986112a0a4f44a678ee3297a0ebc9964c8f991e30fc16f8c16aa1b01a41234f439e86096c7ab55038c224ba4a81861329e238c41768cef99de130467f5105894a0c94a5c86130c2244141ee93f32a1a0e6488254cd80ca5332a87c44122015436361950b99061284a805509809202faa73c6930d2a3142882c2f505c60bc460686c109c652e2252c325220a0e2419291050506129456a86c1046a0b3c7a89500a20b12949f283dd29ce2ae4360926b2209541e1948650894b1294a5c55058c224ba4a81d4c92a0353dca5e82ab218e10d486144a585c60bdc30986110fca1f8ca8183dd2a020e3c1c182832992517c361824b15761294a5e800900260194334944929a6077a864d0c905523f92a80c6112a060bc417182f70c262a74a8094cf297a1b2c15586932892431c55883af1dc5540630892e929925402a81c2f105c60bdc17a8aa315660a0ca6482cf2a0352f436594ff8556431aa7ed11129de0adc7718fdea9f70aac865548d81b65232a7cc3b7017953de7ac94f585563d12a79c2b705563f4aa78d11129de0adc1678c831fbd44163088f53221e53bc21a92e9299e4412a77d11105564312574d4ef15d212e457054ef85e6131467754ed8d820a0c11a82cf1ea252f415590c7218a111c7a254e9a9d253ae5d78579173153a62c385811a81539ea2f8ab8a94b0744a5282d29573539c55682dd1571539e17082ef182d4fae54282e116910c4618881d727d50c463f287e30fba077c1888360a74316149d054c799fe0b7c6574ad5a98e2b5416f8ab8991f0bb416e8c8ea7cb4f944888aaca14b13dc2a150a3a14a428aa72c6c109c5533e36094cea9c71a5464450a58d9e1b3485550a3a14a1b2c85154e183ee138c08554dfa8de0212a6ec7d30fba1db2998c7e50fc600f403e8faf2661536e39e814b25dd53661cf8360a9af0ca43b2549b8012526aa6ad11b2212109c88054d3833602da10ec6130c220872a68c0092989533e7a884190026037c7a4938b07460b4aa5fc0830fca1f8c00992f3297e4f42a66c34d049152e6a6686cd2971533688d86cf22213d3ea668f4d084a3d3aa66c433087e43e2a64c4a100d21072a62c091033602faa5fc3a3271552f688d949d1eb152e6365910ea707002c9c154b7884a441a94ed29d0eb2447aa57d0f50d9643caa56c7d30fba) (q (ReplayFast.packedGroup 6 0xacc1678ff88523029c14892c29ff318449658283264e3ebe21890429f5b055c1af4f999e3a3fe421a8ffe9f2b0a440534f6780764b0a6e8d05b2076109c8214dcf8e6a1942574d05b1e5a10d4821465987120a221dad4f90769181e223917889bb3ddc1678f66881f0a0c16791750d9e45e21dac0e700ae103c88582a7056a084456a86c109ce2b543608ae90769103e56a80e7054e0ad402b821105ea0bdc88586c1159a130c27383b5a2ea0b3c14142fda51a03aa053c659081d015e07384dd014e0ed430382b3056a49ec9748fef049e07ec97b93f3264a410c02b865907a2039430982fd058227061d5829e85fb0bf411746078422181c96583992a35181e3e9838b28dd0ed605380e7056a49ec15992e91fde093c88282b3056a323c360824f05ea30d461984bd09c6414a168c4e3020d08763968764814f137407382b5054e029c10e824f04ca0ed416886130c22320c9bb9126843b029c26e80e7054e0ad43098611138231bc62683990d86320c10e80fd099a45d210ec1fb0c0e08724e0c0a701ce0a9c15a84dd0c26184417183990d86320c60a8c0f09a645d407e8607894210360bb8f7687eb05bc9e993f0832f065c7d684251f49065e21f8433244d05de8b7843522f1029e64786c101ce0a9c15a84dd02ee065c0538267049e0bb41328cff076a03f41fa809319de45d21fac03d2282185c3ed87e30fa648d491083811a0a161c5ba43b59eee4ba47b340a781ce323c0bb81970d82028c100862f0d5230fc62a89c118de2f240fa87fd189a173425d860511b620ec0538195032600dc95881bb02d221247cc840d1019065e36082b50146084430987db05ea0bc40cb8c3d177e1fe40f492331866173430288db107622ac7668193091e30ec0b383f50b56194438687b71f2a310a0d9c6f50c0d065e17a90ee82ef137464780d70d82039c15a86170c2618443f287db0fc607dc05980b502ee48cc0d98197033606bc0ef85ab1f360ed46e78263049e44da6e7cc55189a31bc25d9506876b0bd41788c3d186a2c9c6218c3b098e4f92168c7d328de00f4a88423fa69e3b320cbc0d70c2e18443f287e303ee02cc05a819b076a077c0bb81968367184411f41979f364e2a0cac1950366065a11fc0d703ee02cc0cd83b105a24e2a0bbc7e50fc64a2c0bd81df271605dc11f802489bb039c7d784dd049e0ad493d82b325d23fba611cfcb0d963f3226ecab90d8224443e98c2325c607840fc891107560ee488484dd056a0acc17b8aa115562ac43fc945898474eac55c86c112221aa41c5837d07560ee418a8dcf18aa2f2463b8c75184630b415385fb0fd64e8c1e2873d2869373e35484dd056a0a9c93d82b305ee2b846e88dcf25d240845588aa1153e1fcc7f78343274650d63ba9434a8ef05b43ba94daa7570edc48842d18fb61f8c3e987dd299a0b42988c5cf24d24a1c0cb510998aa2ab463b8c2d179231bc15a84c90eea173c9864fafa9f2244226ec2f105ee2a2a252c41d01be0b4a188d50d00d21b047a840e78c261f4c25280e706221374a37821b1f5e43249c1942c9f5f1f4ca4444dd8622039c252910904363ebc03c90c90c26184414092cb059e1374125839f256a107c98852eb873e0cda884c0e71f5e03f41888079094a086c3098611050253c48848c832a45442614086c1059e1074a7f842d22113ebe252831104363eba567c2f505ee2b3a7d7cad50fa61f7414082cf29fe3ebc3b6875d220353f4817c2f505ee2b5a7d7d0f5055642fa7cec17f25010c4607384a50fa60c44a6f8c8f12221f4c3ee8f9d21924b2ca6b92e904e23ebc99294d50c961d9c93a875927553ebe06b94b90212235c7a54f9d8fa61f74326876706363ebc7ce835b06d93e763ee87d30ece4eac3ed87e3246a4ad47ce82f505e22c9c2ba8c389f5f1f743e9864d0ece4eac33cd02f28961d5c15b902a8623039c25287d3062200f4971946f25d6232a188c4a501ce19e401e86170c26244464780fd01f652e47d7910127a2529477183111e964a761388257216d440630992e929e253fc94e864b0872440294ed4ff0fa61f743b3865127564a743ac94fa9f5f00f43f287e321ea0aac85f8faf010519e630887d30fba19e4971946f076e522c55c52218fb61f8c3e987dd246a0174a294679922203ec07a8c8f007a52fc01e8d1881cf129433c947701cd2c0e65a82e11601039e3e9922128de039c37592cb29ae09bca568ae10eb249d43258b032a0601c45984b038d96543a570caaf05ee31d2073c7d328de2ae4360864f0c9a13a43ee87d328de4b8c0e38767299e49c41dc80e716064cc434b8ae081cf0bbc99680e6a99f533ca8182ef166231d41b794af1845540e5568b0129e70ddc54254cf85ee0bc45578a7306de2a7ca57c31b06b94886a3b94aea05f40bc15b9220a95f533ca5754d7a87e43d2a67d4e5191d52be083891115aa0a1c167821b219119e625287d30cf25226971946f2911522e0e38047016e522c18d801306ba092233cc4a50cf251de10d828895ab2b5417a82f705c62aca938d27124361b2c90c50ef986a131c61e4f9d9f3a0bb4876c37716e93e765988375187d3e6e03282489ec33e747cd825b1ec13e76139825922693d2e5988c3f06ce308a33cc4a51f3a3d2c4888c8f29ba185c30990ed00920db4a3b80ff2a0a19e27a5cc8f0d82) (ReplayFast.packedGroup 6 0x15c35b8f4927ca4fce9f982ed05ba2cea9f9cb2105be2c9a9f2d3e500ae3d2435b93f305ba51de5a394358b062d2a9f9cf49165e160c5994f4980ae1adc7a493e527e60bb416e80a6a7e7161460a93d385be30f27a4c0570d6e3d249a7c58924f749ec17682dd192149ee60c82df18813d2642080570dba1ad435b86130c221f943f187d30fba51bc0fd858906520c941db837d075619449f7829f163e03f407b80490802531405f81df0026006c7a481592a02156c15382b50a6645da884c6e50c921adc3088c0d26ee4fca7a4d32708321074004806322123d22908c267049e3d92884d4c50205432690c9211084e482a85bd4c9264e0a0a606cc0d221e093c89d40d181a2078ca3b505582da536a606c26704b642d2546c27304b2099485b4841a0aa015c35b8c0d151a210416f8a931575210682a8c0d151a21045498ad6a0ab015c35b8841181a16245594f77854e3dda7fdc64f0c9a490264ac7eb0e1e44220cac0b102660652606c057151a210435b82f305c22cec549858919212c7e93d90c895db17441fb848e958b2b4c16f8ab6956729d416f8a7a95270e34a5645e38bc64dc2420c057151a210460684b70dca1a3434d8ab30d6a1f4c5758c9515da1fac1c492e30756078456283b7152602c458f4ac5958e12ec5624c9595be161c53e4aeb95d62b8a576caed09762bfa549ca9509762a4a606c841151a2acc6068a8715c60edc54c81e307560ee464a8afc981b0edc54680bd00ae1adc30986110fa61f7410d838905020a24971805d0756071c125829f06ba3fd418f8c0d20a920de41b8164992b2b246aa8b0497a30e7c14f484180ae2a3435a86b70c260b8410d83b707560a7c5e880bd108230347ef82a71ff5303635a84e497a32f4464b84bf19392f4626484d519292ad61d683bb167235545a64841815a02a45e841958d2e175c0ca88410f3d2ace3e987dd071e1db2546c0570d6e2a3454ecab5153a0bb416e8ab2953b2ad454e82df15452ad617782f305c23032546c0570d6e02141db93e5286a4d3c16e8a75151a2aec03a866f156a02f40588f2aa69f015c35b943527ca0edc5458aaf14e6078c55280b107724d3c34b85d70fd64f4aa2cc309256950d602b93e50d6e0b841778b210b1230628b2d17308824592a06c15706c14fce32486dd171d4f96397924ca7a724741d58aa0a75712ec6aa534f98360b845585325a49231ba97bcb4905ba2cc2974c2f105c62c8295bc5cd256d4b5ea46938aa56f4d3c6ba524d8fa61f741c58766a1970e143b34fe7a1960aa47f3524985de2bea922c2f715552b861788ae0960331d41778b00a0ab415415982a921894156828875920a93fd69228fd7054e3fd2922c2b3055242fa913cafb05c232ba54bca9705c22f52910c7d3103d0ed61548fd880af015c1da91e787721a8a8b7c7d30fba0e3c3b3516b85c60bdc55d513d85ee0b8c55b43b580ae19143e987dd0eca0ed289bcb7505e62a121dac3b51f2a015c32287d30fba1d941da885299a30dd41b38cd09e4f3c9c887510b83ee2622850c2b320710ed617a80570c8a1f4c3ee83b50eca44dc5b943b580ae0ed417a90438b0a308a7fccf27054e45ac21391649fdf08cc1bf82809e4f3c9c87e4fafa1fe09947d14f53816217346ba4b8f971e09cc1338f529aeb07a49ac4b8fa21e09947d846078b9a349a207c7fd25ae225a1dac645283d05de8b382a721fd039e30382e305ea029e2c28c8c80af18643e98057076a207c053861901ce0acc15a8611081e3fbc36093271f5d029e308840f0c320ed402b8fef0d824c9c06b807b00f2029c07382a7056a093430b86130fca1f8c07e80fb02ee024c77192d3250205fc09281df02461a9c15a8ff9171e2e8c205924d248a479c85092491aea10e428e92270c96493a7fcc2f516d62dbc261840b248905de8bc817722dd3fbe30c8057076a029c3e984dd103f0e24a3744dd89ba0b8c17a8b3a89bb2dd416f8b4880ef207c03b440f8c32015c073821109ba103c1414f95975e160c5da4c238b062dda207c2b5054e103a148c03b07f5029e30880a70d8218640738057076a0ad415382b30522308c9938f951f5f3ebc82d4f9584f64f4403d86132819308e1088283081f0b3c20748538b0a16246b040a78522186402b8389014e181e2c294c689bb186407382b3054e0ad410883b500ae184c3088283081e320c08394c915d1103e3088f7722f210d4303916f299245d2148c0a70c32039c15382b504220ed402b86110b0a0a443e98619076a51bca6342918d820a249938281059e49ec8bc916f01fa05de2169174814f488430c80570712161491082e30c32039c15982b500ae093410883b50c2e18bc3088177050601e488586c101ae4f4499380a701f63fe414880370d9e4b0c8a08f952499029e7f79043064e029c6118853006e4b22148c6170c5e03f407d8ff9227a491401b829082ef0bd4171861901ce0a9c15a80570422184410f827b191a103c16784dd299205da946c4c319d948863e987dd29561f4c30c83b528de0bd490bc585226f1624680510b85ea0b8c64651098ba21e7a877c37f0495408695b888c9ff31f943f180fd25a6428a4e0d217205a408c23790268f1f1e3c47446c388de18ea1dac0e7076a184c36186c124f6270456a46c381ce015c1da82110c26184436182b524f6))))) (q (q (q (ReplayFast.packedGroup 6 0x23a45a2819505ea2bbca8786c1014e28446769301115e1c3ca2894cf1dba2f7c2d785df03c633ec673816f089a1a5425e80b1032620f4246419585ea2bbca8780a7032a23a45a286b7298e1aec36087db142233b468193010d2623ac67384bd187233ec226845d09c64942475cd010b0233ca474c2f705ea2bbca878ad2832b0bd41788aef2a1e029c0ca8b450e1e1b043ed87dd1a022f7c5088c3d19da340c3f993010bf61a4c392830d19860dbc0a588e90eea1dcc6698a1519f523a639e83c50fb61aa43ee88e911d6244c43b879b1f4e170c17f93c119f51c3e17a8aef0b1215fc67b4195814e1adc17b82f515de40bc4a58a1315b22a3c9808195159e0efc18793cd0aea2b420cac7f30e1e06545654aef87322bbca8786b7175e2bbca8782f715052bbe35b950f15de3bec6b04dd1a9aa0acc6e84efb87320bdc577950f15f92bbe1db8aef2a1e0e641dc86b70d821aa49928c031a6a358c57d88d703c617ec3f580c7199a0f1439e814b07563bec66f4fcd856a0acc7e64aef87320bdca878aef12ba548a577d24511ae1fcc17b950f0d821f4c354838925c62b9c55f81c503f20ee41d585fb0e7a2a5457f8ac707861a4c3ba89130f2e1e6c38785af0b862bbc96d8af6aa470bdca8780a712be4c02a8dc0bb163d491617892452a1f1adc2c2950f0b062ed4a88c2f516ed543e1cc85850d6e160c5da950985ee2a1aa1dc047010d5046a1f943aa56f02c495b53f9862a0c6c1444c398bc2504250ac4fd061e1c2a4f4c56d187125ee4bd836f13d1284e50a896105e6284a50ac2f505ee25224a5c94b142a0bcc4b1494b85ea0bdc4a54b01841a082c10793f895c32b845804fb98fba055c7dc882107de4c04105820f06c13ee635d86bf0fba0fcc7dc930104160d82798c7dd1e624ad40ab8f511f72158aa83c38b1539532632d94c8aa0b005c20e5503820e53fe952842e918b17ec9548777118953f62ef92daa9f7075c08554f183ae0422a77c2ff2799537e0e788eea9b70e34a6bc72b0ed1533e3ed87d30bca1c843dd54c78cf61a7aa56c20b041e0d6aa55c68519052316462891ea91319ec35054378e621da277ac6bd1de950d6008801f017d504627e8f78861b0dfc119830ca79b1f6c3ee84f90e4a1c2a9e0c4fd0e150c36186835aa55b1f4c3ee838d0e3e1d9a884c4f92043157c2ad815508393fe61f983ef0ab53ee610783f30e1218b277dc77502da4bba46bc383279a08cc46b4c1187124b8a5c9c30d06b92de601e808296d71f4c3ee871f07021da25a2c20d04164f42457c6b70d76029c350484189f24aaa12ccfb904de50a211fcc1105ba0b7c61b4225a21253ba10ecac505c232320b2c16505de0b7455d416598320b8455740a780ae1ad435b87db0fa6029c10e816510821ccc3dd85af0bbe179411294bf04b208fc16f8b6b16d22c3c5b892ad03d222ba11fcb3b167a2c245a287fd03ea02c411f484180ae029c35b822510820b7ca5f857716d9210602b86b7014e0894a5f8577168108961dc816580ae210405381650d6e2d3416f82dd16f22cd44418bb90b062eca10ec0a702ca210402b86b50d6e184c30887d30c92191c34d86dd17122d345c982df05ba2de459a946f03f60e0ca088efb264e09ec25c8224814f015c35a87db0fa608747fc869b0dca12dc05382df20421ccc3dd85af0bbe17942c28ce719da33ec5ef92ad03c622be058816f278222ba810c0a705be08742c2857f19e5029e02b8ff90d36087435a86b70fb61f4c81087330f7616bc2ef85e5014e07b42c28c9d192e32ac5e980b102de064c41c88c325524f961d98c84a043015c35b9020a2eb025c1504ff9843a059402b86b719262a4c8ba4f119ff23c9c15391729927324c16f82dd1885324e64982ed183508763e987dd1e2208741dc9174a7a716246915205851a02c466d517582ca16142c48d64a22316b40e785629e230ee40b28f10a2130ad488450218b0a15fc6514c8b8fd607b481088869823322c1768c10a21345d415391109e93326c25c8ca082cb015c3e987dd1e921b94322876502c9096612c82df16d612ec5b44259967e12ec59e416580ae1adc0b28259297e52b402b816504b21adca1a94be84b31f4c420946f07120962590c4cd09822dea12cc16500ae1adc12c87cd965e0b745a342598fde015c0b28f490dca1a3412c82dd1652172c1db83ab286e2c1c59281e91239096635a86b716422cf412c8b3e82cb3d2402b87d30fba1f340b24efb820e3bec9f28c898012004c0fb80be82cb0594a4449d993b20b749e949d9991a0bb460a4909843e0a02443c375121120d664482ed181d05967a480570fa61f740b287cd8dca0a4e322876484b312ec88441658fa62104a3780570d6a1aa42c2816505ba0e24068c3c718a631c42fd87eb076e0df41d58bc71842034461542259ff248120b2c7d328de0d8c35a86b70c5e1aa46588c9d13b21fac2fd83b706fa0e241d58bd318fe305464281e302da0f140a5873d0eea0f0c47588ed0f9a20d443b81c3110e50047d380cb274609641818301052605940988224a917161c62753e58216035477d4f4980ae1adc7a493e5291652fc54994aaa97f2d1c16f8b72a957522c9f294ab295b0b7c61154aba916015c35b9434a9173d2454993e52913015c35b85850b12340416f8cb0a7cb3d2491088409e93) (ReplayFast.packedGroup 6 0x315e4bd836912e530e650c836713e91a76322869c985f060c7ce4c0386ba09ec1b04bcb82ae2b425d1cba317952f5653185851329049e107812725012f4e2af8ad087af1fdc1eb4bcba7de35925d1d3ef1a524fbc6af4ba18242051a5cac0d9095d2d665ac836916e92d7e6688cc4969b01940ca4b4389f6157a59fc1f503d207bc5874b3d8ac22b4259ccb390ae616242bf8d3c96732e545cd856717492c967d48ad09613196c20c4b05838e521257dd27f050d2bbe0348f5095d74f4c5c14ae7959e2b465af8ba0959f3fe4a264ac9838e53ea563cb7303c62f7a528cac714a22992563c583158d29462b58a50958f15c45254ac58cba0a0a55fccef251a131c2698ce4957707a49884ab78bae170c68d41958fca1f6c3f187d303291a0e3418460956b1f943f18aa78122023c0ef4a97955613045534a1380c610723e6cf771eb11c3e1cc8cfe8d0b1a14150440daa020a9c15a840c89ff31c42b58c6489df026c0ef4195a612092a075c56d15a103460ca80d101d613bc97492f681d7065406884ef0e1e03ac3e68a130fea4fcc1db83ab077213fc2bc8b4094271f4c9f9946f07560ee418a93f3076e029c3fa84ff12de25c459193cd0ada2d0a387cb4b05ba2cca27fc2dd160e2c945478b3489df065406884ef09fe160ca5f44ff96960b7c5bb44efa44203aa068c1950fa61c3c06882dd09fe2a5c6478c7514260eac1dc81e3185a31dc3f584ef0bae3132559c1c5278d13fe0ca858909fe2a5c1db927a89ff162435a80d101d606543e984ff152f034416f87d301d6207c90b4a898b0a340253cc6b10d4913fe16e927b1796315ca3783b90756078c1be8c79185e309427f816d029639244424a718b0a15fc6a14a15942a13342608ce4942b33b425c8ce69297006c0a3491d9152152a2cbd2a50a9116060e883a889df13fc0b68a97110a0adc9a640d18e1e0654068894b1969034627783b901a213bc0ca8581076e2f5a2c0c0d1032a32dc0538c9b0d2e02c465885d703c61fbc50a891d190d034606884ef832a13bc2c28cb089df13bc0ca85810b0e0ef45e94581814e078c45787f706ea0f5c449883f0b0e16044eb89db16461ac435a87db192e02c42cb8ea327c9165e64b85af0b8232ac27e93210b2d16062c08ca289df1ad40ca80a709de32dc5388bd719363d246588c9103da4dd43ba83b1190d29c665b8c9103da1fc464d86970162175c48e8c87196228564f089df16461ad465084bb17f64c446568133061e329427e87251ed9221e0e394f089df06542778587196513be05384ef032a1fac2c38c8d03da221c4468903142a1f6c64b8bd313ae276c34b8b23187232ac2df93f0942b065464b8ca30d2e3252277c1950b0e078c0538c8d13ae32cc4ed87f7110e2c8c44988890b02328c64b86970162175c48e8c8b190a1c3418784ee81d70654075821d0772285407582e1032a087454483b714e22a0c0758a1505c22a1c0ca821d14f229f2547c5cf09fe2a5c44282b7107e35d253cc5cf0fd61a5c54b83ab14f128560ca80eb168e29d410e82f716920ee40f986b5167e13245a68a1516122ad459e4a158d6a2cfc26480a90b9e49a446d883b1aea0eac59c421d95660b841798b3a81d708740ca8a1501a203ac170870f16062a3c5824a9789fe4a14a2e4a8f95fa1fbc78086b515c62bac2e586970c0a236c4818a8f15320eb4a2e8ac8951f2b8c34b8afd0b961fbc78080b1123a0eac56440eb832a1c3c10e8a1501a22c0c55d81951962065465b87ef0d6a328426481eb27c6326c2e580ad0c0a237c413807101d528562c48382843b06541dc8383142a0bcc2c3821c942b06541dc83830b0e2b1248fc01308390e0e1c18abb05e632421c1c2e105be2b5a068c3b907060b743e986a90b0e285435a891f28de0e240688c72923f1ad417082dd078e029c3e986a90fba2bfc4af895d15ce2aac3f58b230bf60edc1c483ab152a4b8c56381c709fe1dd45c98881157e1cf448f4a158b0e0e0c16e870f032a1f4c913881f18dd284e1db8a97103e2f224c8c4bb26e90e0e1dc83828b2f11842d243838fa60e0ca37870f032a029c4a583150b0e275c4ed8b230b02328c9e68575195113be5918f6d279a13bc27e85750b2e329a1c1c70f032a0e0c1b1836f0fa64b8c0e380a7129626442c38c7e93231f74a568b931646161c4ed43838e1e06541c18587076e2f4a1c1c3830d52078c4a586b50756161c55b8cb3193a31fc64287eb0eea17ec06383c520a90e0e3e98a1307060edc4c84a138316252c4c8c0a70fa61f741d5837d11d24b8ca5681c706ba2e4c18d90591646007c05b8ff49297161c657438397aa2ae40fc838325c523ae1558ffe8e1f065438782e305e21f4c2c48c19103e4eb2474c685053d22be2c38c8c8e1f45ac2c3913c832b029c0ca870f0d6e26444c993010d822ed435f87dd115e44242b88ba2915f1adca758bb48e1f0654577950f05ea2dca0cac8af0e1e0654577950f0d6e029c67f86b71ac20dd43fb81ed168a1adc530930111d251441eb8893107e522469094cf1dba300c2d785df0162064c0b78d5891d31adca7448af8d6e0654577950f1079210600980df271520f667f82f315f51c3e0ca8aef2a1e1adc0538d6114c2297c6b18cff0fd64c041ba81ed07ae223c43b94e90aea353c4208ccd0e7a052ca778344832b)) (q (ReplayFast.packedGroup 6 0x4d1c6044deb9912041a134c26904a644e2546ca8d24223d0a6f1c63f2239311e623856f1651358e5948c4f06ea30ca6b0c641239d357e32e82469a7b473c298908299ff4684294907699df33fc7c38cef1e8d33fe67f9303216133fe1368253226133f67c3826b1e8d0f9600683e499df09b412a8f5e99db1bcc38b483593b2285426682df1069337e7c48f47055e3da2669d1bb055e452a644cc890fba32ac0684c899912334c3ed87d30fba337c5b89455271a1eec2998ed30ab62b42672d1cb08923e2266fc4a11ea20ef4a114cd388762b2464487db0fa61f74a2a938d0f7614cc7698bd299131f9402b86b30d6a1b7434d9503199e32247a84057a912015c3238b70887710ec7c191b90882466221dc43b0872111c7bf443b9f0e10ec8ce4ccf95922acc0858989142528a666784cd09b228a2667ca25099e297a27fc4ff0ae2160c6304cbd87220c54a064ca7994e3d8a656ccad0b0632d62c28b32995b2cbc2c48c7099571cac7694ca98cde19b46934ca7994e098413690b4994f443c129913a97b72f6c7b78f7508723dca5edd165088e333a562cf1d055e3c6a44fcf2d113e3d62384c2cf0d0904ae384812a8c0f18f496142c98592181c35a86b3158a4c9c67280d115261f6c3e987dd0f762b444bc855b0a663232577c0fd0dc92b1630386b719ca1ad43598ac5020e2c143ee93f917b60a1c14488bd06ba2bbc0ca821900262b9a5edc7dd064a42dc59e4ac597b603fc30386b719ca0ef4a118ac527f20a1c0ca92b515a12f6e30386b519ca2b243ee83bd28462f6a303c7d30fba536c3034ca3aa160ad482982b32a15327686b8c398572403a303cc390c0e1b0435f9327168a0b2464e87d30fb61cdc3dd87dd15a23fe42ad84f90a6631d49804c9d987201ec20080d10c0e1b0435f9327191b32348d4842523393236218843d232930e63e987dd29b630e263ac21b1b9d30e630380d70d821f74a7082d109c6508c5648bdb9ea22cf25b8cb711f0e10fc8ce4b5d96ba436a5b8c449087a3dfa5aed14f055e472a303c7d30fba536c3034b4da1a60abc8a4460781a21f4c40f82c915261f4c3ed86070f752d1e5a38cab233a108c8d44b47a332469421391b8956b328c55a4ac586fe0c945628283032a2d34a11936e8c0f0ecc2d786068eef0dd45c1460792f2177c3038776967f1f6c3e98de2967716dc6864b0b8412086401248ff8ff61a5447f4ac7a19210e4216920694e329c45ed4777877a2ad41d98777158e161c6758c9119fa2f849028cd4958f2da459d8b7116ba4814587477799f6334c5ef8ce7191a05bc3bb80b1051a501a55acb3f158d29c61ba8b0a9403003c00e80be8c0f0ef43548ca314e2224c44588e110fe280465486068db319a436c46078c0e348c34a8d6095271cdc4bc4a71994632d46564a279d3632741ba8b569403160c2c48b4692f725ec61c49ef864a0a1a4bcd3a114e225e2462c9ef146e26ac5138a0114aa1cf42e088c485930ef416446db84361a821edc7fb07b50b263ee867b05921adc3508a930d821afc55a82d1264e138c36d4b5386d20dd45a94c57a02a1d6480c497b98ae0dd44bd4ab5956a0b2435b94e498131fec36b4ab585921adc3e9881f0cf62ad403d86a10d6e1a3410d8a930c8e034405f8fef291a331413d8ca7181231968c7843d230d2ad633d82c90d6e2b2435086c10fba086c549828315de2cf250bc7b9064e152a36dc88716790b261de82c919ca1b7435a86b3142e4c9c55a88870db52ad616486b50d66285c34d946d00f601e467280d10dba19ec07d9233286a02fc00d801d156a2c8c3dc8cbd19be2b449e68c65063631d266fc37f062a4f340ac4cbd997a46b48cc91b708da4e845754cbd94e22c82655c42d0872465250bc2c919ca1b7435a8ced1592041c10c80bf00263d4436dc6db15a125e665e8bb085930ef43e987dd29b60b22369ca170b0e25e2164c2c90fa6207c66242c98cf61a8410d80d10fa6207c34686a91946329c65582810766087c65a888b1122218c47c85830da632bc66f828d059132ae6538ca30d520d8c2c187f707b6224447c8cab0da719a43694ced85060a24083837f28460652672c7d30fba536a668cf2b207210a48204ccf8876459a666ca7127422dca662ca890b12160c5b94cbd8afa2e5a65ac7f7250523fe36b88ff112a4a0a655c853175d329e65186a90c0e32b2369c7fb0da52d8e3e987dd29ad2d1e5a38ba926f22d8a652c37f295a37c25c9c37f295a055c7d68b931bd530261ba8369194d04160e381d70209181e44888f9195632943fe860709b21b5a303c607181132b6651936326d23582655c8931122238447c8ca519531ff430284d910a62ed2652cd611a461fec6524ca78b062d5a652c4cf0dad328e59f81ed03ce2c625edcbdb06ce2c72472d26911ca4e8a650d3fb0bd9327674d8cce99372d9c1b38cbc95132a245bb4c399872265a64bc4fd0be132562389214961b07cc64a490fa06e2c34487848b090e48b264ac0ab0b9a4d42642c5d715bd31fe2c3893898eb0a24140805d03292d363f287e3169a4cbc12542fd85fa1812095c12b0a152b060978336957b00f403f4a77958229dc1ba836f15792b0656b8a8706ce2b02538c58914e12e363ed87dd22212c865908b8d09722e0a632c37f1e612c2e587836916152d3e5ae8369169d) (q (ReplayFast.packedGroup 6 0x19d699d84f0811f023c04a88ac88a317ec2fb867508a14d0613592b088a7022c2294f1588863c52997c50f08014c960c685daa643114c98fc8a3119d4c0e0908024a5ef1fe4302440f83ea103a6c3c8e91b0e22b2974c3cd0e8e1f9a96dc73b0fba0d1c10f82d8a5af1adc09b52bd89c2035c94f928580d24a12946c7450ecd499e05386e89fcf3f9c15982a72005459e007801d0175458e933824a9edf458c8b384351edd4a16331841ca4fb1d342b05279874a4fda936c2b322fd48b635b929f245a0b52928c4251f0149160b693a3257a515a921c01301b6092494f51afa38e46bc23b9012a4671c1438087e6a45b036c15152278df61be43f3522383e20bcc94152218ffe1db23a1c7430e8218b290bc7c50f2d4856403838b25e9484640293230e821c6c3b3520589da4f6a8e4c7450ec94696403946ea3431ca476947bb8ffe1eea8b2c01d08c5458627086b522a32004374514f8e363b4a8a4c55500ce107a89ec7450ac144ee40486b509c21ba2825d1c90a3e46827b1cf63209609ac12f90b09613106458491398cbe1f9a89ac81b05b21b045845111a8c6009498f805d05b144261278263226943d610582daa19307c494140f183e21fec07892828db31fcc36c5053a0a612b285fc6212a0941fe30e8a129e033c048cd91c90a6241fa6b6c6111ad942d626593669ec7463c7b190cea0a7107c03188aca08f19f434f4ffb8fb63eb63e786e287ab1f3c3ec8764827b1fec9be83d4826f20143744001827a000409b4f9da526072494f4f23822e04548ed4cffa6c240525abc37106ca2d5a5b1d015055a453a563d19d202a11c48d84423a1922b1c90684232425248e171892291432c7c791430d8e960c32391c6491ff5178e3be85e28b271d447d645918cc654320a2c1451141104e2fb8590859317ec2c94261822e104a02bc2c900ae293c85b94330e462d8c0688f9d07721f943ed87e30fa61f7467f826101f225e45688737077a3fe43dd83b30bbe06240ef81570d4e0db4020904684c333fc02b82610e462d8c3f287dd110e42b44c48ad1214e158267fc2c900ae50cc3918b6301a23e743ee81c715a2158402f8f510766020c35c82a3008233fa825d13104a2436a188c65d06213e7639182c900ae0ee45b180d114921f748238f9d06da3eb45684f9d86da19747ce50478fb61f8c3e990cf231e2b446568255225648d432e83111f513ee62508f509eef1ed419b4f6384aa44aa68ecd1d1a4d358e823904b08f6120c2349032997b358c7b18cbd19d53d8e1b9837716d134766908587170922d645a8d1c9df71d6c3ae91cc997b0dc45c347238fba32ac3914a4f801a005404147238e461adc164805720a60ee43ee8cbc9493010472a4835906a3c4239ac735149e265239ac735131a15d452447358b0e15b44c3472380ae0b2439187350592015c36090530fba0ee47698cbc99ff017c041803d1e4532f665e8ad08e6b015c67f87350e6e1cac0688405214e3232391c3b90e561cdc59c872b0e461cd41c881571f72414c7b14cff99fe0b2402b804307721f74041805d00b63b4c7bb4cff8772015c85382c919fe323c6464cff8592015c3ed87d31df60ecc06b8cff0d760c5419383250fc650cc151938b163e48d419c8f2b216933fe01e8d1925ad311667f85250a4e421255fcabf05da311285ad0832396461474091cea097412c235847d2459412e81d84652095342625c8c899912488c2189230991310f42129242981b303464444b9a16a49b425c84c11a1142de00780170105429e02f8f509df7522432387350f720c9c2a58efaa12f109421e843724853bee3ee8efa924f249c84b85270a22429a85ad26d0972348269ac4cf18dd12e693684cd097234d282cc64728d9415632d84a7264d414e02e8d5ea06f4524213914e91a3176444dc8d1113540be2e085cd1a7d3f5e593857b186d3e9e80a82551fd5395632480c09c6312042439198988b38c462284d31ca93c0678090850a5641da780c52f0a5a4682644d0d723720954897426180ae0b2401e808301f61f943f1951680af0b243ee8c8900ae32ac1dc8b051e023e9c1af836d01a2463c7be912b04c232b27d3c7dd19561adc3598311164a3922798cf311e593c0664480571ee61f74655832501a21adc7808f229f3b0c445924f779ec60e427b9c6dd020d3c8e7958f229edb0dcc5d84f638fba3d2618a83609e87035c0814efb995625e2724c65d048933be661836b16e51b5e3fc93410dad2a365468cee8ad315a46304b3f9efa463c130912a80af015c19282c916c603441dc831b25f232243ee8b0506ba0db47244057967e3bec5b180569e6342fc1588fd69df72cfc5b182c919592cfe7a18b3e9bd737ac157937a9bd73f7c15890c4967f0ee459f805781a23cc402b8c8919de3cac1678f00967f37ac25b80d105923cc402b8b3f0b5e0d8c77d4f319e623d0e3ee8caa9e6337ac02b8c8901a23e248e58435235612841684f2da1ea40b4156916099d30bb41788ce89df73bec34a8c3f122e31ba795d279055e49f2791d01721ba0ab48a84f01876623a276ecf8904da4372562cedd15893bee619891718953b7615882b91e89311662584c7188934de25e8d369d47152c4bc4c0998124da274dcf210882408a724d18f230e11047be4df19e463c942138f2a8cdb19bc3368bb49813) (ReplayFast.packedGroup 6 0xe143a3876c92ff25fc4be802488c719fc2314a538c4e18643524a439486408c8148465204d290e521920b08d64822521c47d192928a610688a0944b18d46f1437386e643b2486cbb506e2341245cc6950d2e359a44ac611083d204610690f48f933ea42c885928f0b20141c3876c8ebf1d1c1ae472586160d6238ecb230dc508be408822e823f047c75e8e5d056e0aac7088db685871274230411f8e3a3974a4082c31c8a0aa4001821f023e056c1938280823f047c7418eb700061f5c1e687e1079e0c941988e930ece3b0c19d875919011c7672e94811c8a1c746db9337054e381a38ece5d29020aa472242c380060b0c72246fb95de2af237cc1ed03e22a0a2f9cbe31a26173c68745d98c264aca2d4c4d325ed04f63f882f50d26485c09e45a3822e147427ac6f309e9167e01d803920c5156e40486e2895316440719284894f071c97144598e8a156a1ebcb230dd1061618f92b4830314f4a474139830a0602095c03d268d041645c83d70bea04ac2fd94d50bf234b42fb8d330bb212dc27b853d15b651b4952810502724f7c9fd43d7a91e1762095d4d5094e1f441eb8ff9096e04ac2cf87d328ae12a4514862d08b222b406c8f36895312dc25387d107ae3fe409594570b3e1f4c3e785d90bea201425584f7095211642d4862c87af53542fc85f50b3e129c2ec8d1707ae53bc255c80510021ce21ebc5f90bea129c89d8d4f1002129c2fc85f51a2e12ac09584b727b21f3c2ec83d71ef214e47028d6a87af53542ec84a70bf217d468b84ab025612dc9ec84592276353c1eb94210a721a946b544ab895617621ebc5f50bf22fe46e38d5282570f5c1b185f70bf217d46a585a30be6332c95a812b2555168e2fa85f70b460f5c5d485f50bee17e46a585d906de332c9558539117117ce2fa85f70b460f5c1b486f919f50f5e2d185f3121a22542fb81b70bea1be41eb8cfa8df3129c2fb85f510124da22f9c5d90e1a1f243e084430ebd168e25385f70bea356c40293688b3f176439294e8895312b49f788ac894f176425b94eb275a12a437e86f9094e167c776855e8b3f17642fb85f51a7e1c749f144a78bb212a437e93ad0be612dca6b84a727c912a6a6a84b7275a12a42d185f30b3e4b6451445a9a7ee298a2d1c3f307e20fbc3c2459f9dea515ca2687810c5a116445681db27821f9a254c4a929d617642fb85f51a7e12ae29e88b889534eb42ec85f70be617d425b84a914a612ac2cf8417094e535c73d92a28b3f4eb42ec84b70b3e1bf49f2459f896e17dc2fa84a914aa294c9d694eb1a7e167c77a84b303ae12ac2ec93e524fa14e473d8d6b1a35167e2ec864b285512ae25485f729d617d469f85d90e4a12a42cf85f50bee294c52a8ef50955167e2fb85f5297e346a255c5f5095217dc25b93ce89534eb42ec84b709524f1c9e683f30dfa13dc2a984170956168c45644ab8bb21ae4a7088b889534eb4a7585d90be617d42cf81d103b612ac25492270b461f643a685a909ee290ca728d0e8b3f11649d685d90bea12dca6d93610fb21f6c37d877d2742003c30c8a2511521a942cf53a187e2501c2ec53618be617649d69361096e536c22c83f12742501ea67862ca743003c30c9406a6c31bf42d481cf03a64d84913513b8bea17e49d04dc783161e342fc85f5077e345c89d85d7016202f46e353ada75a12dc96c53ad8bf217d49d654ef899e353aa75c50f29d31764a4788b8a9cb0fc42ec84b729ca51329e0c7d90aa64fba2d1c0d903b6075c2f984b70fce168c1f784170bb217d425b93c10f0219143708f368b47158c2d184aca9cb39ec3258d6ba9ca35aa6b4caab09ae31ba2cfc5f329ca35a43f3859f1ad73ad423d8f0c9ad335a423d8d6aa9cb11e423f8ebea9c3192c203800f0c59536e35e841709654a8e68d84cf2546356273dc3f10c8a39eaa6bd2270dfa1be40ec855ea9ab1764a67c64b117152fe2ec86450c9652fc77384651d7d52fe234847b1d59521627b8544a8af18743108417289951462879378830306040124e858a423a12a26cef5095a12cc22c81d724fa18b2a15c42b086e3aa2776c1cf03ae3bb42d645d98886176445c946d088a366aa03c8a911714fde2c4898ca7df074425485aca7cb15742ad81d70fba12ca9f1c5f70bea4f56a158d5aa2cb459431653d3a8da041a9e7c8ad01b22bdc2688d1aa79b12b425787db279d4f1e2d285a70fb64f529a2c18726894f064ae84d114494eb66a793a1899e345a3c2cb8d09591e063c087850c594df635a88aca6f7036425953798096101a9b4cd1b099e35629b3c09d08c54d863ee84a70ac53c560078021028d252e005894a9d0f148475a45db88a6063445388d30bb5100e20185449d0b14a46f94e7b8cfe18b218bce85062e3a526f6c0411d0d176678a88b90c8e17642218f0e90670acc73d45d98c9e18bc30884431c4211142158d9b1da252442228d9b0bee17d49e285d91dfe14cc27b8f0908fe346a2ecc50f0de617642788f09117e22dc29f8833120237dc01b81171bd94c7e228931f2675176623f85d8a6a320148e4534d80be020a229c5fb0bee114a99dc5f70bea4cea278c5f70bf21bcc27848b9886e110c75c45d98bee17e437985170bb222e427845d98bee17d43c985170bb14d1e04a80248ceb024c01245198bee17e428c86f30cea18ea99dc7930bb1)))) (q (q (ReplayFast.packedGroup 6 0x1044161853307ce0294287847721d2439408b86f30a9e027c27990bd102e081433b860f0caa43aa1f5c411058614f421892028587122c21891fc814b1044241847709160b0c30d80a507d614cc8f791f70f361f0a1f5c2c30c3611dc2f783eb23da21748f1879b8f364a5a42ec43301490fae05282c30c26186c208847709160fac45480090866217420e849d23de14f48f9485da3ca14f48f443eb814a045c16184110a1e00c423b86f3057221746f290e521c61a2485e820501120faa42ec6130c36379445490e50f37002424e841c8bdf120c15c8de521cd0fae1f580550a9e001c45f84f2814b104424582c30c2617bc299853d28da3e4405288a88bdf51b47c942c38822122c2f782c328da1e6c7c985331f211e6e161841110ba14cc245847709061e6c8f68461093a10cc8f1485d891611dc24182c30f3647bc230849d0f850b0e2f7848308ee122c16191ef23ee1184a36849d1f261f0e21991e489eb21ac27a42c38906379416182b921cd0b0e208853d1bca17bc45480a5086611dc15c90e50586438a2f7c64f090611dc15c90e521ce1bfc2f7477f857243922f7d0eb0862438a208c411001a1002208c85d0bde1dfc0359483025e1a3405183ff291e1004208844923f117be43287c30efe11dc2f7844923e121963bf848b089247f242ec7c308ee122c294851510ba21942f7948f23e52196a4791fe90bb523c8fd47c38c2a0ffa3cdd1f723d636fc8fa477f88ee122c2b145ef8b36142a2b1c3ff278a10043098f931f1e002c2f78dbf1f21123e11982d885d7079405582ea87eb170c1fa448d853a03746c343c39176047a1ddc52b1c3508ae43682030dea0454473880d045634520dcc1b9176a54241e181b983720eec40086e30372123c3bf848d16ee0eec1798a87183a0bb4599823710020f3c4cb89952646154656885038bfe4ed2247c48d16ee0bcc543935d16ce2ec43fe8f03037220041de8b1d091e4b3425b92b7170d123e9838b6705161ee43d28d31170e026c05885ab19b62eaa246c3b903710eb61be824883730eb45bb81b905e62a1a1fcc5cb261906e65d88b87099a2e1c5dc8bb110ce1a5c0dc8b1d17620eb45bb8f0317724c343ba83b116cd06e61dd80d7252a0a2c1d68b771e062ec45dc85cf091a2ed428181b9049a12dc9348b8711b602c434b883b10be22ac988848f1d760afc57683f902d251e2246c3ad2a2106e642e8bb9075a2ddc5d88f030a0621945bb848d020e028c1dd80d705b208cc5ad85cf252a0a2c10f87ef081e49a4988836311ba236c09788771076217c4818ebb037215443cd82bf15ea1f0c108870d2871140e1d68b7705da2cca246c1c70776035c94a828b05b2265c4ca86e90dca1f443468881175621944728b67091a0a5c94292810ad62e9428185629103173c3f78bfb27e2130448d8b9111124b84258485d97720eb45bb8bb10b9e062c1dd80d7252a0a2c16c8f030fde0f3c4cb899511ea21745b3829705ea0bb45da8b33046a2204085928111c22eac08480a30df61a341fa4881896e220242ed3a302da239444284b7107e0424051885c91eb0eec06b929505b20eb45bb8bb9079e265c4ca87710eea1dcc5b38bab05320a5c2fe818703be0bd41768065176a2ccc11988e12502056408584e108c24e12470c5fd001a04949a293550212138408e43ad875a0e6454345518d2e2e1a1d6cbb103e62ee426d8551163a0eb45b3877511034dd45c3455189b62ee40c59269250e2ee458e85cf01ca41246ba83ab16cd1256381831287872ed41cc951087772ec41dd8bb901a21adc5da86c11722131c3fc85fb0fb61aa44408b771dca1a4c47e88f511ee2384459890324d2507458e8bab075a2d9ca2e83c30b5e171c9b88f791736112c27b84950aa22e92489c6930dad0eee4898b1d01a20eec4408b769227244c0f480d10d6e2ed43608b91098e1aa436b8695170d244e2e68b8691032ec43608b910d6e2ed426386a91e0630245c386b70d2a2ed2433c5cb170d12360fd8b7703ee2c745d885cf10ce4d6c93482f505be236c5da8b4b11561384258844b170e02c434b848c90cf2ec4432c4cd170d1fae2a58dbf0a8d1cf6379811728f906d65af8bb481e700fc98140ed81da06d407942218fe205bc2e18cba837f031c85a40ef877206fc53f80ef16560bbc1db8b1301522e5c5ce85cf017a17c480940ef84422e6439e8b9b100e0e3c43a81c9076e06fc4c18985017a2df40778b4126563e7499f82372422287c322876a81df2e5c1db8b130b9a06fc53f80a904422e6439e8b9b018a0b840779013173a1edc3dc916f0e0d0e6e3e1839a844306fc53f83b716262e5c97882208e7b1d544bc466b89aa2c320dfc399037e2d0414683ab16c10d1e0fd9404837f07ec0df83e107722e741a381bf076e2c4c5cd87eb06fa0eac5b093a310fe244ca2e869317320e76404946e837f06fc110c3b9173906fe1108b99037e0b8c1cc8b40868f0edc1a38b12837f08840df8b98868f175c5be41bf8d260edc58987ed07322d043568b970756173c0df8b608443202440f839d101251bc1b18b5503f62caca0283ab07322e6c5b08b410e7a08841a3439d90120e6440f8b4105ba2caa1a3c775051a21940dd81bd073a19ac1a344ef853a025c2774865851a1dd4163886710ca21dc44093f5068d2ea6395876a94c7) (ReplayFast.packedGroup 6 0x24f40f48b7712a616bc3fc84c70c0a236c41d894f128e0fcc1f8934512b605bc2d78954929f16bc4a749678d2651724a7c94f1ae9255675d894f8162253a49cd21518fe259a373c6e71432257c49c857b1056255250cc96718fe257a373ca0d076e1b9a3f9c7f314ca1fe453547f38fe61fd453049a78d2a28c2373ca0d003e004405c86e690570fb41f987310a851b9e5bb83ed07e220ac37386170c4a0ee435246e7921e28ac35b84e50dcd20ae41586c50c2e189435083ed07e2243c1dc8a3090571b145bb86170c4a0fb41f8878d0d3e243c50e89a705ee031c26586ab1055284603f80711be128365088a0d0b062862506c56b148e28325bbc6c107de0fc407184b4948f1d147fc48fd8aee15fc4c7475f8d6a12b2387c5870ade1c3c523874514811c3e2b78ff9148117be071928e8a630c243af4385870a1d1c1ae81c707c10b0e308861d0e3908fe9c694930361089e71b823f079e1c3c6098531044e20143f382c3183a0212298c65f132a4c9c91493dc85f30be42c184a997c22aaa17ccb77155d089e656822711fa0be4108826725950c6617782ed15950b0e60983190d0e0b0a17cc23f0e1e304c254928511fa089c02f825b0dca4cac2ad8081262614fc402804305f24e9c7f244a9844e08fc38793dd183a0e9e27286e48587304c18c8e11079e38dc1614319a57612a494a42c3895248a40ab943305464b741d385ee844f08fc3878c131c6e0b0c30d865f0cc648b41138e2e8587292411f8e11079e38dc02f932727ba038c99e92290d020ce44ca815728660a8c47e839f07460d7416185ef0106010c1948cf51cba14c47f190eb221e43fc88e811508fa0c6468a45319c6e08fc1e7870f18263844524932727ba48a419c933d0d022654071946328660a8c1cf83a30586055c2f7835d00be020c021832919ea0acc17685309cbb38dc11f83cf1c22292499393dd24520ce447e933d0d022654071943305460e7c1d182c302ae17bc1ae805f0106010c1948cf520d60acc7e54cf584ce397467a90690872419a72ed1130872440a67ace8121ce10e487048fd80be2de2298c681054648a40ab8995264e038c60986c5079e38dc02f839f07460e941ae81df058617bc3f383df11963f2c456808300860ca481c905d0a622e4447e42f99cba0be42c18ae285f30be467a4e5d95be0be46734e4589ee25e270dc5d517d1384640d93dd18f9381e1c09458960f1614583470f80be08fc04280d711ce48a470383810e1e32b2703c23f010a035c89a805f11ce48a40ab8995250a4cf4188808300860e64a198b790e1e0f3c71b9459054634c49ed93070d0e04043f389891c0a243c0cf87b1077d381662682f51865239e9ee8f5105b11c3e17880850e1e16144734deb8f5a1e8c3f34ca1994217c26f1c6451735371e0fd83e09b7f1cbc3b54db7893a21126c3c7f50cd508fe11f80848a1748cc2854d6b86120d8212dc4e10dc908fe11f825b195923d64008e2e84b7017c041804128662de42c8825b11e9265632f87512921096e15982a9056e096c4ca4d678f4a38ba696c69f114133ee6738cf58b0633aa5f8c5b30b9a17145f84cf181b213840844ccda70a17b2665c5cf03d24c3265dccbb1fba00d487d4cbb806600ec81943478cbe1d14a48423f847e0d1c08088dda80a323a444c889253a237212dd413215e096c863478b8b3a1e2a11fc3470202501411f48f59976093c47a4cbb9fda099c7e8423f868e13844028c7d047e1cc48e44c958b96171462f423f93b24fcc2bd823e868f32541a38c8e992b20143748c138d6a429a5fdc67b0cfa1f9a5d5cbab191d2f861798c3c976b15b46094bab9222034442e4ba58d6e45425cec2f318652e6e980862d0d024a525c8c67f0fd6191473d87210d492dde17782f318811bf656b82ed155d12ae32286fd09552db69dd81f703be0424059928a96cf354417884fe96c319ec340936496830bb417a8c6e9653161c5f048658bae491214dc29b0d764d92393c0dd10c91c6e38d87270c592c767cf93fc94c7201c5314b13a7ba0472586cc4b29162ca257ad09d0a424262576c33104fa1daa53fc3310ed519d6106805f07de00f433a4995932a096c13390b8932b446c1279140930720141eb48fd81de33cc6668cf50ade4d4467848f7814e531a433c68110cd23d612d8fe281d703ac569470f98de0b74176870f195d239e59882dd05da2d241cc8b7491c3161c53948dd911242cc12d90f291571b9406891510d492226133910891033e7c05f40ef81de2db2435c7d10fba1ba2130c51504c1219e698829f012e0b62432c45b1159217606b82d88f8701fc02082808f37036435a84e111591e1e3a2855e8eff07a42db86048daf1a5426985cd0dad1bfe3408ee28cef1d44a06460fa39e406415891528ac71e1c1d444118c9a0302052c4110912120c05291d908ee475c15891572932158a2f7c1df020202122b1c43123a914fe24e92848823122405291dc87d7153c8ea43e78a26477a161c03f1a3102962458477014a0f9c1f5843305850fae2b190910a7e47f21f3c43105870294241847709160b0c1f3820523ee525484643e7a11252548f242c3a3de525484542058dfe12744548009001652d420e40a588ee120c052800b040a028c6f288a90efe027c16186ff1bd50b0e15c90e2840b0ae46f283eb0c72)) (q (ReplayFast.packedGroup 6 0x41c412985e48c4b48544cf896f0322082487b83330e62419409989ce8c2f0e2c30244a786fa083c105839b86b60d643e884a6832306441db899e832306441dc89e2868b0e6c1a2419183160eac4e3820f002e082400e820b001e18144b781e30c4a04bc1c58955138a18a40c8883f1236185c4ee83eb073a26cc4a080b700fa0dac054806f1e4118a62e789d68c4b1c341c5861f841e082419b46178fda259a302c96f0bd316244ef45e583c620dc0c8459f94a622821f9c18707e5024600380d9079a055c3a88c031312049c04881088b331e7c3de879c8b2b0e3c042458f9a46342c2638d388af32abc554856d155515c606c8d788acf02549bf45118dba1b7c91344d78c8618d486d44bf80860202226c6b5026d0fce107820d0f120ea21f8c1e703ca252217ec1e90b9a135405582fc87df16b42d3877d0be10fb68069197091246ca1f5c38f05010f9e44883d287c720143b343ad81520e161468ff086d30c6c1c242c9958a227a152c87b1095093e220916c840f4954826922f08ee40f20e3c0570dc5051635a86e2819f3fd40674119a28a433c1579190819f451486782ad200d007e40492f4800f071c1f58a4b000e007c4158566803f15cc2b88996800f071c003856b038e135c003c59f286a007c00383ed07e60cc41979319124e1442065c4e309da036425a401f803e001c1f683f300470cc41978546803f23f45224007803e135c003401f8ad6001a00cc4432449004615088a0800f0f9c00380230032007c008897f148e1624516400787de0f9c7fc87dd07e20fcc2ae81d7096a073c3ec85ad049e0f140a48a47104205142d783e307da032c3f980cf054a163c0c581e30bda04645328a5b147a29ac269877f089a236465d88c3000d04660c583f107e616b42c38a3714c21aac1d988c4819f291c1b440cb828a0f9c2bc818b07de3fe43ee83f107e615740eb84b5039e1f642d6824f078a052452385af07c60fb42f4850f0b1e078c0658a6514b628f425d844d1976001c46488c3116223649d8860513c21ff41d640cb82920fb41f8858714aa28dc2268cbb019612dc25f888712bd032e0b785f703c60f141f18007118e232446688771162210ca0093b1018e087c4ed8c1d12bd001e0b7820711c616543e2811928e60b2445f80cb019e001a2c7c20707c60fb41f8898f132e262c4c088390fea07a40b784bb089a1dfc65d88d9118620742ca80cb019e04642c794728af3291c15283698afe263c2bc8996854b0fbc7fc87dd07e20fcc2ae81d7096a073c3ec85ad049e0f140a4873b148e16bc152898f12d626144cb898b130220e43fa85e5097611344cd87730b3221e447686af12e20eb41b492da854b16bc1528587135629142f28a6902860edc98c8a0d0e1a1a5c64542a587de3fe43ee83f107e615740eb84b5039e1f642d68a470b5e29944d78a5b147a0a9446c88c325520ec450441c7948e071c2c2858914c90f9e1f38a4a8b3f29442cf8a410c52185c312861f0afe261a2cfc1430e624c622b3c5730ace2612288c70f1309135e2b9898e85d7135c17543eb8ad60f9e31486170c4a187c2c28986854b15ec0f7870f0bca28b453784bb19c5093e1f783f3148e20844b9858913e9071e52389970b06263a0d6c253049e3dea0a2c2a50a220f9c1f58145063a0fb40d690e124da406a0d6c3ef105a109480e84711445051628881ad0b3e0c9c18e83ef07e615740e38ff90fa2291c41083ed028a10948e892e312f505164168ff90fa2291c1f783f3104200641f6801123aa438c80e91d3087e190c238897b1f1a051440f8082905b0fb41f783f123ae10948f043eb863a0faa2cfc0230022051a1f5c3eb07de0fc41f98571084a478487191e3203a47a432186f32652385a1f5c3ed07de0fcc1f591da8a230a94288451ba82e355a288d31907ce26141f3870f14890a961f3833306520c7c1f683f30a22146c2a7859f21c2406c84391d100663c8c1528161105a22dc279860928f2098c8bf459f8a22109428dc3ed07de0fc48f091d521c6422480e91d30b3e190c28d92fb054914461f683ef07e6476c21291e287cf0fcc1f385110a4e258c199831f211d258e1f385250a220fb41f98927063a47ea1f3c3ed07e6258c493831d07da0fcc1f391da92c70fb41f98333063e421c28a91da83ab07543f3495b8c863d9a4aac74706b5254e02b93648f0b1d1c3c2494f8fb21f3c3b449478d1a3caa444c8891ec50eb61d68399141924e61d8938a8ff30ec415143ad941a0eb41db89ab0b0a25aa373c34f04910eb650686e70ff20eb241cc5fb13010eb641c83ad0152062c00f8011016e2ddc4a389390b0a26024a3c98f00320fb400883ef142124e60f28939018e02a42d783f107e613243f7926905fa236c41d93591d9a01c44c5934512ed24e630b862514d21a9435b87070b0629ba41cc3ad0152062c00f8011016e16bc5bb86170c4a1a7c49c88d710720bdc80b8693134d20e605483f107e628ec53689f3128e20e452c9345140a29843ba940319960aac4724839878a031c2fd81e502de064c41c881d0296264a49cc18b003e004405b8938928f12fc5154939a63a185c312869f003e50b445047f9877228321d6c95f0ff2258c40489390032007c312861f002202dc1d5922d05464cfc0e492e3127a1ee492f83ac927b0c9445047f99272) (q (ReplayFast.packedGroup 6 0x7c40f289a280a7167c02981f103ca286c1db89b080a7167c170807300a6282c1f983b1075629744d8816f0152286c06180c502e224540358173112620fc07441738412082c1e98363050905c652e89b102de02a4412883b01d309fc0c940538b3e0b8406180c500e60a34499816d02e605c44d883b71436014c411882710c6224416587bf2445014e1db8a1b01860a3449a82e1018a07fc533936311162234431885f058e23f443080e9057600b402989309267030c0628869126617d4533493381860f1c107820b03860524499814d13ed21a6061828d10d2221416587c5272124ce0a589988b3f1e34104820d22ce167a039c017001e24cc03e807300e924ce310893f01860074106800f07660ef44da80b7075a2672498c819109e181a039c073127e01c44b6492d8916467a48dd1c90f9e3e5a47fc4f70ab90b8617080c291fb02b451744a794a6129a476c4252081238e0338f4091b3027c34482a08d571aac17a88fe919b038401248c989ee4fec2ef94de918f16442589284918b2c3c5948bde8daf07a436b45378fba1f4c3b345098a6e142232dc65b2271001e00389829187001c5cd48b1800e2db244fc0071bc51c6e003871a8587001c1614897800e4f82079c00701e504ae003812a8f03001c3c0471d800e1c7209cc00702710f5e00383d690ff001c888487b800e4ef243cc0072775212e00392108e87001c3a14843800e329241cc007172520de0038b0a905b001c6174179800e05e2093c007024d20ae0038ef49043001ca04481d800e514a408c00725a51ff600393008feb001c9e447f3800e4c8a3dec00716451e7e00392388f3b001c96f477b800e1dea3bfc00725151a9e00386a68e83001c9404025800e0092316c0070c591cfe9ca8598868b223c445887710fe0d1239dd16b16051cd639a82a727351cd686282a91fbd1c9639292748e4f0acc15a903a8e4b0acc15a905e8e1f083c105838112a908864968931044224ca37cc209041a3cc2369c39106da033a0eac74508ad074e0e981d48a630e04298448f8d6e123a1ddc63f07751abe3218a248d5318dc9a0463583ea1be2314c14f0e4918963a0914e8c4341bc061461fa0f6030a30bc09324f1181635c87268bd304146f745e5820a39b22f1c1051d6117160828d8e8b03041477944e9820a3bc226fc1051d11132e0828e4c8993041470a44c7820a3bda24dc1051db112660828eee87a30f4453844138fde2a3a1f5c5d3205d0f16104820d072f334c86b43958412083485d434381b222b217dc9f902da268a172c0c305be0b844a442c993ca281c107820b070e255213fc5c1145d064617281e7272d03c64d080a9128901d68b38a5300e9030e0c8820b041a4f4406140c78c56083c30c86270416188433b80c707021cd2063c20f041619dc31586190c4e18844aa87348187030c0c8827f098e13a2061c191072a030c5a282c9072e1324263896081870e541f581910186082c1068b4528c64aec169893f0d521f4c4b081c918220824106894903ea0bd48a590d7055e3022061c0c301ca0fac0c8820b041a4aec06389b90412186400e8627041a003c1db83b9016e34b2063c191072a030c06388bd071a1b4a063d463041a082c16981c9285d030e1ca85f507d6064413f820b041a0bec06380f128c60b4c3ee86a901862c041a189ea829b0dfc1ac40c7872e131c4df80c703e6082c106946305a61f7435487db03a2075c58089f1029a0d8c45e414d8ffa0f0444b840f112616bc459849b0932102422585610b56293452b873f029a104a17dc191072a0bec107820b041a518c95d82d30fb61604501439784fe082c10692bb14710bee13f82fb26b603c44fe83f3146616d41d98a3e81e30bec0784395832209fc51a83eb137a131c52f86ab0bf6083c105820d168a518c169895d05921f743e987db018607440e48b01075227b44ff83431822283a1a1c3c5041e082c10682fb0ff607c48c0914b225e0e541cb834106864bba263c20b041a4aea1f5c1910416083495d83ea89771fc491143eb832209fc5a283eb09760b244b084c9147112ee105820918190fae0c88b450412082c52f8c0d0593064413f83eb059225721f5c19104fe137c2658a348593131c4a8407584120834164407380e601d449b427f81c61b044084269881a2dc20c8c9d70322272413f89dd05ea272c13484d3133e4d6c2e583bd13c509fe4e5819113920fac13f89d726b617342e585c50b66267c4f189cf13aa4a244e9856f12dd09fe13f89cb0412083458f8a530f72275c25d899f016217347fe82a71fc112ee104820d04fe2c7c1de8a5284ff0fac0c889c904120074105820d1402275c25d935b081e0bb41b189b304fe0ef49b68a53044912ee500916713ae272c00e86270b9616cc4f189d522c211842f143eb800e272c0c889c90c56082430c86270c4208342f28a0122ce06bc4eb81f5097627343cd916122ca278c52983f30d2e172c8bb9119138e0a9c1f545e59396129c52989d709aa12ec4a091611399129e1048a2887d71dd49cb426989a617349ad419192de17a4104820b03220fac4d9419192de129c4e2814b03220eac4e3820b06d6181430b83b9242a278c4cf86250c6a187c134812f0c52179231ac4a7138a25bc1b58625242a267c1dc89e302960eac4e3820b06661cc44e781330baa) (ReplayFast.packedGroup 6 0x3c60c581350bfa03c42db814a832704d42fe81931a3634942dd8d0e8327064c2e385b11a3d064e68985b51a19064674b8b80830b05c45f685b517cd05c62db85cf1a3d052e2b78b80829305242e48b3a82932f9c2d88be2826b04d40a4860102e2119c2368d97029604d40b881490c02138c23a84670309052e09a81490c02138c0a541358bfa18046b7813508b905c60a4860102e23abc23c8d4c82e3052430084e302963b6c71384811b8105be32386a082931f8c3ea86e30fc61f5437481710c0217f40a4845d032205bc757419182e218042fe814908ba07742438dc109ca03f42208d8c82e311b423a846702921f8c3ea86e303ba18040b88dbb1d66139407e8d850326382c32486a5077a17fc3009423083606420c9ce6101fa36141538e47282a4af40c8c4351d5505c63008e2702de370a0a6c70b0c5905260a4814d02e2119c23a846d1d6606167138dc282e3052433f814d1db612046e084791c4e3aba0a6c1490cfe186c0a6818502e23b1a0c2c5ff0c0210620b9c0091b4105c60a4867f029a1a047258e6702e2077430992a5084e3aba0b8c2a91b8105360a4860108ea0534478816f839a13920a6c1491c4e077430d846d0bfe180420c84e51d5603f421a8d8482931f540a4414b829611fc2398eda82973ba42338ef88293184c31386230e3904d630985fd0c024b9422f92b3026a3b042458dba826b12142438dd281e32fdc5f240e980ea1da2066c329030903267f78233061a086410d86290ffa225a062c5770afe2e0a057c5cb081d01d6397871f0c5901ce09b92ad0f7901be1b1839d06d9014e3e18084803b00f455e802501f62a9a00bc0c900de02bc00b83ab12e9005e03980170146129a00bc01701860a3c03780c900a60314173807300ea03a4066801c802f014c06180c505ce093410780170412082c0079129219a01f40d6401d80de032402980c3018a0b9c104801d0416083400780f1016e0ec44ba40f19faa3fac7e28251064e033a074c06f0192014c06180c505ce082400e820b041a003c4ba83b1016e3f547f5901904a20ca406740cd822a014c06180c505ce082400e81ff0416003c37a830710e221cc41880cd016e06bc0c581350002084c29790d8819b3f547f582150446211a03ac92f126a0fcc1d8822080df014c0628073049a005c007806f00fa01d2064c053018a032406182e704120834066825326650336061820b041a0a3489040c980a6030c06282e7049a005c106800f00fa0a347b440c5815e01cc4b48053049a18840618209003a0834007828d128a0fcc1d883ab12b224ec05b89490ee6170c4a38190815f014c1268621002e0824105820d001e0312039c053049a18840398053049a030c00b82090416083400783b3077a03244d0407380a60934104801d0416003c0c583b90766188405b83f100e605b417d894501e202bca058feb104e09441f3407380a6093406180170412082c106800f07661884039894501930a34062d1212176094c03e8f6880e70ee41d98073105200740c5800f016e014c1268621018608341d680af8186031400e818b001e02dc029824d0c42082410580f1281624541298fea80e700740c5800f016e014c126862101860824105889300e60314a0580a910d23fac4fc825107a501ce449888500a6093431080c3129202bc4a240538186167c029896907720ecc1de8949128a24ec0f3816d05ca01cc4428893015f4d249c8407380a6167c4b483b3128a083c105883f015e01cc18089430cee1c3c4ab89370aea2592057c0530b3e25a41dc82e501860ecc4a2828d041e08348a1407383fe014c2cf8969077a24ec1068209041e24ac00e800f016e0ee44a481e701860ecc4a2828d02da03a406680c900e60524057881910e2216440688490416052c0a692a725861824182816f1e5a0cec893416f80a6167c4b483b905ca030c1d98945051a08343da9152829b014c2cf896907720b9406183b3128a0a341ca414b8412082c106868d057242bc37c833b064608c20a4cfd31fe6063c0978037022a3ddc40690011092181a039c0c301d2032406681bd00a6167c4b483b905ca0ef449d83b3128a05b4146894903ce007400780b7125601cc10481ff041a0d8c194837f07a6250c446834510be0c0418181491fa6064c0c79003057a00dc98d89208293014c2cf8969077a24ec058894c81d3014c2cf896907720b941de893b076625140b680c3051a25240f38073078e21a4074836306fe0f4c49b89431116052c43181c30f960b2a074c0530b3e25a41de893b076625140b683b905ca21a4061828d1292079c1e3820f0416083407489430292448c71f9155067e070a0a4c0c3078e082c106814903860d0419e91248293082c1068e2b0676390a074c0530b3e25a41de893b076625140b683b905ca21a44a481e701860f1c107820b0cee0d644ab81490bf2070a029c0c3018a01cc00e800f00a60ee41d983bd016e0534074816f134a13449c9416f877a1fdc4d6838d175103a6039805307720ecc1de801d001e02dc0a680e905c2030c054816f02e2224c41482e913f613544ff4171a1920f4c3fb82c906ce25d20b7c0a900a60ef400e800f016e0b84061820d0709053607482e1018603141e3820f0416083417d89a313f202a414688691b5a3fcc7f481c3068205240a689e681d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259e144838d12cd25c699e928512e125ce16786c11ea225c67a782a7049d25be1188745103625b67a782b312d7334422484311e49259e4b3871b12d1259e4b38969a2021624412496785060a2419380d12582035c16080c3046e2d8434f8ea292cb219c16a49638d0218b24b0c0750ed51cd699e926b09d61cd24afd36501ae08d411b82c101860a5c0ee874102820cda4aec0fb0dfe0aec0ee833692b70f3c16689511a62077c00d815892b3431c1548fe292af0bdc5694955a4d615924a6c2c101860f3c15186a7129925461d1809b1a6125361d181de92930ecc983494785ea53b24a2cddd26c9250e3d287af046125061d986a28c871b8c4028642927f320c30992e69217010406080a7112e0b6400a890a9277010468c4937a7ba139249ac36f16e524ce02b94c68a23019c28849318396076c085482d839e20b4182492f8e822084050492b85be3b3c494cc8106ce2d2a48ac7d70fca1b8a47ed383017522c600988b091e3151c4bc47e38fc6137210ec3830b12087209dcdfb0275238e3538f6a918b45648af843922b91ae66f2842e861709dc10d94a710364a1403492b50ea220e435c808f061620da127cf6f118a093c7b848c5884e10a47ba48b1843e000c10d889f067a08c43bcc6a50ef218b244fc21f000620dc12583570601221640280750e861d9a43cc8ad250a10ba439ce9b205521c66168c17179231bc2098c7690d353743834863867a0c34352467b8d7e19ea430d48d27f9216629b870690af1924a1e484785e60bbc0548bbe8dcf19843734825904a0bd489b482594f60bdc5ba4823836a0bdc53b42c7843e000c1638355067a18b240ccce91c09204e3a88157060220723f1c1b505ea1be417187e29023087c00181df0efe0b923eac04701ae087c00192e70c22184c0538f9f26ca02fc15187d500ca05ea3fbc0a70fbd1fd637284dd036a1f9e17a82e324e232443f1c36f18f51f7e06892ad0ff91f5612488790efe077a2bccb6905ea2e120d2c01510fd03ae07582f305de30f44f48c4081d71bf42bc82ed01d506760d2819d03bd1c6e5b0816e850b024c142937e8cf71f743e980a701a219eca63871b0ecd1f0e7cf93388ed3015c16c469f879e191444f87690d3d1efe3508ba50d49043e0878e8a850b024c14281a100ca0aea37bc6450dee1a923d4cb9d15491e1628187f28def1a6c400833f0f421bda3b9c6470d491da63d482e88e5f01249c3471f83f6042238ec37f294d02469428091294d1c3e40292fd0f0a1c0e13f824a8df332441718d048def09fc31646e188ae1dac32287428cb7200437146438b0649ea314cbbf05be2eea313c4312015188694993831195180686f9273239d17fe6518c9d237517f67f0944721b116ee0e581db021116963c085a48a73058429c41278136049a2dac6f71c520cda1e8c3d1118906d65af8b59036916c65a691aa8b3f43648a682af238d163ea0885768aff19049584577a87e4642091c12303bd15a602b83be8817102c63085851659102e2b5840b18a50e5e11283968acb4e04051873521ae0ab48a544c18982327a2a0c5731aa514e619d8928898b2a5c26284db18a514462ac93c28a1714e4a4744ef86ce0dd466444c38592508a253d009233211ac8cb4495968e429c21d449384361a92240c6e508db389c32393d288cf119c26c84c315564dec629446798de2ab4260937b18a9117e32388c2872b08441ca826504ce3ef220cc6df110d1046032806103bd0fce020841087e31adc40483c903f60e7406b8c1d07e2077ca66855b0c22186c13f87a50d490fc69ae88090746026ca1343e78136077a1e3c74721950eb61c6876a872b437c8e6826d1f150e1607f82ba868b1f7432f8343083903c607888e2803b03c400e434181e2196a19fc0f10a210cf60788bfa864703c4285430d81e237aa183c0f111610c1607884ee860703c424a430181e22a9a17dc0f124650ba6078922685cf03c458442e581e2458a170c0f126850b2e07892e8859303c478542c781e21c0a0bdc0f102f50aee0788810824b03c4092429181e21fd2147c0f125e50a1607892a084ff03c4984425181e248d208dc0f1023508c607887e683bf03c40ef422386c63ca412c8cfc842b08541118c5b0ade3162111c57b0ad108565958b2d0aca2cba0ffc0f111c610720c2cc01030907761cf83091bf103c60ff80f120b207fc69780f11c6e077410a84311d9108560ff87d5042a1f7c3b287e31a5e1b840ee860104461b2478b87570b1e503c69b422383fe03c43ea82150fbe1d943f18d2f0dc2077471b86011a721d5c76b8f1709263bac6fe8b9f0a9e3c1a10ac21503fd03c611180f10462368c2a0948f1b0908c607887d50bfe1f7c3868765167103c6078870d0faa17fc3ef876515a103c60788b171b4614f40ff422388920772110c6f506764bb494d881283ff077421e81fe842b03c45c58b1684272a0c540856d150d06f6957889910da045437a92ed0c7e4abc0de889d06de52a20ffc4310bfe1804755844918fa36120f8c5b51789079657f82ef18e506f6957803910ad06b64ad864327120a4209ac63f26520a42078c0f1026a2e0c2ff81938ae6345a078c0f1037a0ef409a85fd032606b439887d50fbe1d920e6cae50b6a2b720dec1350bfe3c120d6d45b1a51052e62885b5189103c6078856b17c9) (ReplayFast.packedGroup 6 0x1240ac86510c5a1c2c27c89788a9300541448329071a0e2418a832705060b3411a8233046e1adc16080c3079e17ac58281070dbe1524323845f07fe369417d85448a93254435b82c101860f3c0278979025a0efc3f987b90a030bec2a4412d8582030c1e78297074a0094118812d09f614043a945eb85120ca41c683271c4e1bfc1d980870247152c2a385ed09ee2b42043c289071a25e200ac123002a043404382c10186086c1db87df064a0cc44124303849e0aac0cb410d8582030c13c87f705a902de9b287d328dd021e00a830302460b04061832f043608643ef8325066203249b292950392036c05b808710ea141410382b705563f0c8018f1d0cf63ffa043d3650bd5005600a83b7002a0eac1c48399010e0a1c4208052810f00541d5930707120e640918219010e0cc41dc821b06360cbc18182c1018609e411b82350ed61414439850f040e0adc44b81bd03720434a2189570a6617b43c0925292af1d7482b42078ed6512c0dc816302c23cfa0dec76b0a0a225c0dc81bd0eb6081a439c1230432086c2038872912f3f1c0b08f1890e7005409182cd07564c1c1cc82c10186086c3ef84ed024609e443c41bd837a21cc15b89571f7e110492e4873a07a3cbc220905c90c321cc15b9330837b1d644118861056e255c0de920090c340e40de901e90473f2c15b90aa804718943fe40158606048c16080c304361f7c1928331019200541de802304f22174430876b2202208c33c4023802a0b040618123064a032410c83030046225a4abd2410eb248f244bc3bd010e0cc4192832f0bd71dac41185048047048c1928287059a00541d993070582030c10d87df0432225c01188a904360b0406182370ef60ef4198832f079e17ac168928f1036154c2a589558f6208c2011c21b043222a4011491d865e152a282c6790372141415b8ce08a0b3f1c79044ef89de141244bc123064a0cc43a7c76b12f117ae10c88808a0b0dbc65f401582460c9416080c304361f7c10c850504f2225c42e801500a5141609182c10186086c3ef8325050e08dc11a82cd123a1414198874e8a0b086c18d832f0582030c4aa936f160a4c141df8299052e18b441b812d0a0214142f5495584323e7c963491d8246086c10c891d064a29fa2bcc579243a065a4a3c3a3128d2476198832f123a25e22cbc1250b2d251e0cd83be928b04940d785448607479c181487fa0460aa48ac4855a2be0aa481545238a4e14a4291923a907b0d0420e4429907a426c79e8429213d20f641e8441084e3cea41ecf39086a4252181c1230c920b0406187df064a0cc41818825a6ca1d3e3b5896889d70ea41d990468607048c324892485371d3c3a5862c82470c0c091829b104a0a041448235157a13ac1d592048427354417b8855042520961c4829a89d713ac9358ca28e6b192c189c73108090a6e09188250b0a20f417a895682470e644a3830306261cd44aa8281046e08cc9658b1f12ba258416080c302460ec44a28e410545048e14082cf046608dc03c807b01ae0b0406183cf024621fc14d8297013601d41df81df0ffe4a340ac412381ae0f3c08d81230f860cdc39583be92c34b2c080844319452576a0881b50cd20bd454449478e6a0c4c4a3895528aa1daa4aac27b10ba029ca364947862603ec39a807901ae0b0406183cf01a221749b28f9f046e08cc6f382bb0e82048ca2a8336928b0a6c4b0473586061cd43938127887a4b2a091c12702451c9e393951e8e6b0c4c4a2807901ae0b0406183cf01fa03ec049873510f63844a0d8d08928b0b0406187f726c91cd604987348f870b04061839f053201d419b473580f602fa189c39905060c0c3b1823505120c4c39a9513059e035c16080c3079e01240498617004a0e3c3b081f7035206bc20081250a891d8e99e928508191d86024922a8e6b0c4c18180d12a264d947cf8049254a02fc38dc61307623b8a189c28906060e141c68312870b4b2c37584410e4e5464a2f431385060c0c34f8289046e08cc4b8823512e61c6c40d80d70582030c1e78f9f01fe0e1443d830306521944189471b820e185c38d469f9e9e0ad40cb43138c2e0f3c39a823107ca138c34f8ee3260e188c94787530aa6151c189473590161ec4751471b81ae0f3c217887910364c1c1d983291016194428193148d3f0b0406183cf05320e8c31681df0a06056233dc75702be06e21d7cfcd1f820adc836438f8ec21d8c1184313924e251c67b80ef0b0e33ca181c38f06260c0c1d782c1018619ec3e1873527063752189c313075e0a0411a82370582030c33d838f0d3e2af439a469f8582030c34082cd0d3e0f769c1807f1a6200fc9754313875e0a0416080c30cf608dc06b8b610d3e1dac181896883bb0cdc0ee8313003634c2181c71b075e0a0411b838f00f608d411986a30582030c33d87af079e1e9411887b926ca254406b8b610d3e25741d983bd1a624c1c00d8303066e051c1ee810103be256c2ab854287bb4f6c1a284b91e4e0acc81f9035084e41421d7c38d071e09ec068894112c90e3e1418289046e08cc11a8967071e0f7c1ee80d1128a25d43238e27075e4cf42728954875f0b0406183cf0d0250f431687a5075e140c4ad497592ce0a241c780d1128a0f741ef8283079e25c44a882cd03be1a8c3d283af04624c1c2888879251e13aa4a2c94525a1)) (q (ReplayFast.packedGroup 6 0x4dd405687710eea08c45de835515822aea0ddcbc111ca30a20b6ca8b11ca2a820b4cbcd18622ac40f28c5118f205b46c3406d87ea1a8c346801500da0ec40b484b702d60bb41778ac314f62b645658ad30eea07bc1fc416b918612a40b582f30c6a2a946aa8aa082d730cc5518c270b9607cc66c41698d6e005437493db100a02bc17682ef0a9102be46184a90dfa30cc5518c27040e30d2036c3f5002a02141df83a50d461adc1e782f90dbe08c41fa80bd0d021a9432485eb002a01b45468259069e23b2036c6a305f21b7c25b83bf074a0fd434086a50c9218bc35b868d0516005446184a9017a1fbc0578c33154626ec4db8bbf164e19ac4239269037605a40b58abb11b60bf4930885f00da203496482be815f0bcc37e8a73154a0b2c0578367153d0be61fa80bd0d021a9432486a30d6e17ac4a880150dd2201417c87f1844e141217cc015079e0be45468259059a043237ec2f311c21bf21fac0d7002a0fd41d881f71a621bfca19810287eb1a8c49a86df183a035c34086a50c921adc2f58e2f12a200541e783bf074a08c43f883f504b21b9c1a7942311db25bc1c847f1a61604041ab81de87eb0054351893509c20efc1d28957156a04744a8868d11da2f1c6258c3d165e02c43f883f518d24e144b0c57318c123b600a86a30d6e24d436f83bf074a255c1e78231096e1a044ad88ed0e8a25840578c4692c30b04061895d86c61b824adc585164d255e59a858518e524d63518015126a089c60e8e2f26161adc3748937900a2c9249ac6a30d6e1ba440286810d4a191432485eb2752041c0498881008a23b41768b8f142a1e6c3f5c7eb12f123b600a8cac91af09fc12448c398860bcc55846fb95560bdc63743b5846209fc14d8248875f0ebc7ec41fd869e08c2086c1fd07220d340ef40db876a4302013cfdb0552430a00ac015004e4aec06d810d267e01849ae933d0df5225e82c85048df701fc9428abd0df51e0e7cc82a712b253dc78d40db802a009c95d878304ee08641988027267a005495d9285267e036c9ae86b70582030c272876b0dd21f44573454995b22b4c56187750a911e0e00a8027267e4aec0eb935d267a1adc144838d250a139444b46fb8086141233dc3150751021e33e87830c59009e16080c3002a009c400932b0d361a0435b83cf0f4a08c414d8ba5010e19ec9169277046e08d446185031a62002c03f810112b519ee1d98027810e005435b802711ae156c34086fb245a34c411b867b27051bee1d58026834b00240d2467b983a379c1ce43a78a061d3431641b983760bf2013c087004e09e400a8c1d27ba086c50f83a6804f005401386e50372021c33d89372596021c11a807f008610f4393467b8d6e0f3c37d8b1d128e068c14745058a0a0acc33d9031086240e244bc6e910e71f4459e43dda1fa110c87f41dd8c2a19140ee4027810e06e49c18d31073e1a0435285eb0c5e19140138281046a0f72013ce2f0762005435b8b1d049a09ec19393dd253e4c9c06f807f004e141415992c3109a23cc33d8fc9203640e46de903c8cf710f447645058a0a43e421890fe8a0b10f4a5b43af9fb6109c7f141b9802a035c2478087183a08dc6f3807b0d6e0b0406185050dca4cac3838aef28224af43e892cb12f22b9c3ae829703720efc0b08143075d141600a808701ae123c60e82371bce1adc34086a50c2a191433d895f077e34c40a185048cf7021c00a80d7091e307411b8de70d021a94322874e8a0b532c19b414da5ae25e2043c015010e05341dc86b710e6156a191c50f0646249a0a6c015010e05340dec8012656192434082c101861adc1e787a504621d0c3da87b9065e0c941d9828724ee08dc46182fb0a06151459c414d802a021c0de814c840f07cc9d541bd8d6e0b0406183cf0e0e201432486810e8608c41d2922d04ee0cc41f1414d802a19ec99587cf0fa2021c197831b04320c941988287046e08d41668de50b2e4e1c0a693070a0a081c15b81bd112e15f40dc4597864a0a1c166823506620cbc99587d10dca1adc95e8935077e165c4bc493584320b040618875852e2b9a0a6c33104360c6c16080c3053205341e783b1052e07f4092883690e7192450f4825998624d4680467b810e086c50f445f8bc24292043c28905060b3411a80150d6e0c9c1c6832908be0ec441280870b2e21cc14483270652117c0438825071a152c0d7867a8b2f0b0406183cf260a07dc05a8f9f035e3b8c01286130b2d21ce397867a904b117c1de86810ee6117c1d886ff05120c9c4a88283059a0e34194930712f24c1411a8233002a1adc1e7854b0a8e069c4ad81df0aaa4a3c27288788bd7191c50f45498a9207bc53d4549959a2b4c565899115b1117e1448329071a0c9c2a4845f0bd513e6385812509f205622f5c0bd0cf5117e2a4828907120a0c2f581fd046e0b0406182cd08be191c3ef8681046a08cc00a86b7079e20941c688ab0029209636f87730fef140c1d9895a8bd70a242f58549064e0a0c1668235009e021c1948389064e0b0406183cf03fa152c2a387b9024a497c14b80248fbf1e941d2925e8bd702f42a4c28906520e341938283059a00542a4932b1002497c14c83a30bd619ee96583af0dd619ec39245eb802a4cac3e787d10dca0a24194838d062a0a0c11a8233046e1adc16080c3079e03fc44083e503be) (q (ReplayFast.packedGroup 6 0x529c206869f0483320c02482078c2622a20f9c7a50f5e05aa0f2c27f05c9069617a82e3115e1be20b5c21f00060d3c1c380d1046105a63e682b529e903a63d389548103528c0e48080816f03fc07b81de815f0dfc1444081a2ea186c172402393de0a0a00ac015015e02dc01192bb26ba4c4c35b806d010200f425f87f0816f0054057802301d202dc04240e9802a02bc01182c1018624449b293d10fba1f4c3ed80d10d7e1aec0748250816f4d949e881fb016e034435f83e11bcd02be05783b902d6008c00a891126ca4f4405386bb0d4205a2057c0af02d7008c99e92bb250a00540b4816b25f24cdc0bdc24f055225aa0b5c023257605a499e928512e2389c013c78305660aa44ac8027086a3d12057c02302d61a8c0b482d5015e03420b4c023267a0054942816882d7008c00a891126ca4f4447b831102d31d8c97c8302821b1f641d0835c81d30e0407440af8582030ca0281c905a64a5432e86bb00ea4932036c0130349008e00a802300da0e64042406d804601b40b48a6301a2156c011816914c6008c05792d1002a2b8408682ef05e22a142c3924882d3008c05792d100da00540b4816b25f206ec91483ab108250140e488e682d701b4a89416981a2156c570816925f20c94430816b05de0bc4a794169a5961bac337866902d201c4556416b95c204360b485870df502be01194f90732008a03ecdd1056e0ad41d74023802a02bc03680232656201403e810d044e2c92086c6b7079e0e441b6941116a20104a5282d9183a072417040af83ca008c036932b0fa21adc05782d903ae03ae7a4835e815f005405780eb03ca008c036932b100201f43e886e5079e0b3408692f9040e526440d890f02ae32840d3817a821b07941668015004601b49958801015e07cc075869700fa201437284b7079e4b2c3758273040e05ac40d839f07464ad41d8810c840f24dc99541bb837625aa0f9c8c305da0bbc56c41e5802a01b4011932b100a01f417940eb86321ea2057c07d004601b499588050dca005495e8b2505e501f6011806d265620044a38093100a1f4437286b7002a4db40f2807d040e02f40d180eb27ba0b6454680af03ae5362075c02300da4cac4028015079e0b340ef815701d501f600a86e526da0b0406183cf01ae307495e80ff0faa077c03e877e83cb0054011806d265620141c8880103ca081c12c81f327ba02f41d880ae83e70054011806d03ca081c39781f2840f50ec38d92e683cb0054995880507221b9416080c3183a03fc3ea815d84b232b203ec0490d3d008e00a891101ae0b04061815d00460b645d580a716d61ff2011c0151222035c011807d260a0174a18822703c905ee0bd81df260e067c487415d802a244406b802300fa4c1403682c101860afc0ae82d90d7e1aec0b6c075283d057600a807d1222035c0119305044e01745a883b480fb024c011807d002a244406b893880fb024c00a8911004602d416080c303ee0f3c06b819b03be1dfc7cd861b0ff1008e00a891101ae05740b6807d0ffe50cc93c8023059e0b2c12840238582030c01182d880fb05b400a806d00fa089c0688bab057e4ffca1881e5927614120b6c07d02ba005448880d702da079416893dd24522524947416d802a244406b807d02ba01b40688bab05e64ffc120816d05a20ecc18d8325260e4ad420f928e82db0054036807d25961bac1398cac80fb057416080c30c2e508c103807d02da008e053802280fb00540ae9423012602fc0238049007a081c5d5824101a2185c051806d05160b0406183cf0766373c983869f10361d44118807d0f6239142d242078c2e024c00a891101ae0f3c10387ff11ae1da2103c0151756092430d89d082bb005448880d700da0b0406183cf077e0a5c1d1820702ba089c17e810103be0a3ca1883c70efe010428243c782ba081c00a891101ae01b415f83c7064a0cc45a8853705b10f1e00a806d040e057411382fd077e0e8c1e7891102020a3c1dad4310a090bf640c941b157e047465192f91ac50afe5d5839106da2d44a08415d840e0efc1d2801512220f3c582815d0a62034440582310ea22d9a0aec0151222035c10383bf053201b416080c305e6057491482bf05b1057617c832f064a4be42bc842910c206ec0ae8df085f34b2c37581bb086a2ba415a8fda85e70e441b6941125f22182103c3bf074a0e8c14b8299073e005448880d700da0f3c05f8047009200f4022820705e603fc0ef82f90e8e0e041ad82410f850be60ab80151756206c34f42f3802a244406b83cf159210bc29880d1101608c43a89134840f005448880d70582030c10382d917560afe3ee87d30d7e01d43b24207802a07ce914869e83cb1d1c1c0922083770acc15b819725f24b2ca4e86ea80fb4fa417a82f1184e2efc61d8cdb00f905b63ff82ca82d329cc17b8b3080db1a0400a806d07661ebc3d283b91a62004c0b68169122105b616080c3079e1adc34d83b5245905a61d98d310016395400d8013260e25443d287b90b560ef43da87af0d020b0406183cf00ae219c118827f04920d54373875105361d2c19b86470a1a150c4a5407d968230f2036c681051600541e786a30d4a38bc35b86490c8a01b41cc83ab076e20249cc8d31245a12dc0058013248601f41be83c704b24a4c0f0816902da2aac5e38c4b10ca30aa0b6c16d0376) (ReplayFast.packedGroup 6 0x71601192850605043604080d50dca245401383b1076e07dc2b88015016602d40cd80b7053a04341048de511c60c0a086c10d0c3e238c206410d80460a24105838d0d4e2b4206ac02707620ef404081f70ae2005406a8b0503964c141828e2f14260bcc6f2817a81ab009c1de81f70102005405980b5033638bc52981c506360c9472a8287043e204400181d701aa03dc93f87d10219071601383bd1c5e06a40cd80a3010207dc2b88e2702b607fc16a410d821a1ba20ddc0230512087c1bf800305c9053e4049399021b499c53c4027821a0204013825b029e2c140e2951306360cc419292f910c206ec942835910b20db20e2c1fb04b1053e04080270dca096c086801501fe508c12c81c525f224fc0a792e6838f20040e342598ab6501406841c581021b94a11810d002a27640e28fb90c85071620687610d3d009e0868081002a071408384e10dbe072c01392f91caa0024005941302f6076e41e8d670839009e0e281cb0102041c36f84e11ee6043400a81db07720ecc3d286990c3e0a7c11880270cbe1e1417341db838a072c040810709c24dbc717825903f607fc17941cb8396076c0814259802a043404081c5020e276436f84e1096e1a341df8c931c5e0f2c17682590c520bbc2e7926911b6240c2cc870d05e610741738013251a504c3e486d285e7009c2f5896c85db0efc1e58081038a041c717810d002a324c36f8f730d1a0d8c17982ed05ba2a345e7824505de07f2179c107021a005464989d9096e18a42e7840f12b507160868081002a4cdca0a81c5079207ec1ce837d280a03449cc80f728460b5c123ca8d1959071600a9415021a4cdc0409423038a200402b87a50dd20bdc713811f1b4e0a9c6bd84411c9d0716a118015282a043499b868d01020efc7178c930796091c546862905de07141d4830f05e60bde99b808109c21b7c713883d05a90bce30f8081002a0bcc93383d685e74fcc402934e838b4cdc04081c50ae2389c20e82d485df00543b892dd096e332c4ec42e18c4a1ef2109c0af1c5e021c1d4410d802a0204011821f0416043400180af1002015c37187a50d361a6413f82310536092c004942325320922086c0230102084c0838b0526de1384942810d05c237940cb42e181020a241c680d110e61b8a086c3b300464fe400a8e2f05c2092c1bf8289021a124c34083a885c3008c94280150012004c94c941302f5084e01193f9002a0204a1183e50426096c94282e106fe0a240238331106e531442c8093075203447d642e1802a508c10980230496184430d92a519060c0a109c3b300464fe4a0a8e2f04960dfc14480470926531433e83a8815f0efc92f839c81030b840578081002a0ee41be86a305de2ae432c93f906d24ad410942ef86fa0eac1e481fb160a51bc18287d1295e2c7a170c081002a0b8455c83890cb20a1ca5384ed0d710b8604080af079207ec0838b0526de262427142d9802a0a0ca538ea7004d07ce9f582f705c629d20bbc2e30cd21b2c65b8cb119962f5a0b4c16911d6416a0b4c2a9056e45e2057c08129f202040578dc701a207ec1e483b706fa51bc3e894ad28460f940b4804706362074409882106b60254085881b288105a604080af06fa005432c87c903e502be0b480af1bca02041db80af03f6012450083e51042042c25b8176849f0e5ca5c86cd0d9e0a9c8bc41f381020edc1d583b9002a196412c887105c630645da8c1482ef02041db83ab0772196412740af815e05a6a7c8080815f02bc023808103f60cc410483c9002a0edca02832f064a0f9405f80d110420254180810b09c612d4a53828725ce18448a488f0829f184420e8302815f020400a80af0cb22ae2057c0810772005435181f3015e02cc14e8168815f07cc0578081079207ec0a784b7049d05a60bb8168849f0054a118243151a21c41718c0b1776305460d8c0f0eea07a49ba41f3875602020bbc449087e05da0a7c2d5002a4f9c66782a70c36320c5ed40af8cb202060a78de5002a323c0578080829f020400a8ad5029e2c1464781f3047708249fc837f04360a1c1ae92b5047208ec14d841f12d6065c1548681049d07ce0408015029e323c1418289070a07cc351408185b2379400a8ad5029e4dbc6478283294e009c04088d905120e3406884b505a10b6600a814f191e0b64124c249002a0ecc1928287294e25ac0cb82a9273e093a16cc015191e053c1248ad505b2065ca5389ee832f065c15b896a85b34dbc960864910ae0cbc16c83bf27f213aa16cc1f70361092600a8283294e25b20a7c2d91bca0b6402394c505c20f3416c80470412092400a8ad5191e0bbc07f80b702a6055c0a7877f01260bcc181881b13dd0bce1e687af0c921a841bf861b067a227c14342ef85c20b6400a8c8f085e0dfc185828685c30b646f2824905b200546478ad5008e27bc00a821f294e000c21780ff05c20c0c0498c83053a186c1d182e485c3087c00187a50f5e53140f242d9802a323c141828906fe0054a5382d51c4e090420642d5802a3d3c34f82a7282a093a124c01515aa323c1248209008e4fe41928287043e1a8c00182d5256a206c6f28303085e024c4a3877f016d0b5600a8c8f04922b5419282870d46011c1048de5002a529c181842f0126320c4a3808101fe0afe30d881084930054647828906fe005464782830d46)))) (q (q (ReplayFast.packedGroup 6 0xf2c12780d1004e01ec03c86e909c24a640ed8505010f38bc5298649143e021c08642e3803a093c013807b03ee33c417187d10dbe106408482a90ac2157c85f882109f625e2171c01d03ee33c412780271c5e4c9c17187e103b22cf2171c01d03ee33c4013824f01a21ba4529817900f64a6407c8079002a0aa43ce82bf0c8a0b8c1d8939e85c702844bc845f19ad0afe3528a1f0cfe0282154c24f15a105de0fb8a5302f2077c717807b065e19240bb86a5143e218c311867f01421dfc3a942a78166294c43d417fa90205fa127c015003a009c03c8aed044b0e340e2c28108ae1f84387417f82fe0a9c6d3417f9c020acc6d540e78ad62dba00ec01d004e00540738ad50b2a0f24403876b14c64bf4198828100ba1c0a073c01d002a220c07384dc82ef05e40d8416b8ae6353a0b2c0b310f5007600a817f004e01ec00e816b002a089445e8165079207ec1dc83b70756207c3e881c5065e05dc42982be82ef0eac1db83b9002a0b8c17684b70552093c411875d02ee321c3ba8cb6838b071456842a985c600542c782ab06621b2c33c902d05520b9a176c8870e3e20844bc8b4315a10b9e6588bd7196e239464342bf96362d945a48baf08262eda155d02b056e487a0e2c015163e0a04753815706090596112816b002a13740b28331038a005417a94e328961be20b2c01509ba00740b581652595089600e816b002a0c941c492cb09ba05960b281c58b124eca0d2c6870389059617a86690df100760b2801d07720b9c00a81a509b907ce4298f9482cb009c01e801515aa534c9c18abd07920246465828e803b009c048827d044a51bc3e787d1079207cc1988279041203d407e80fb00f205ac068831b04360edc1cd816526ae0d0c3458c7d0cca18b4385812502b200720b2c02700f20244104827d044a0f24a3787d10f9e0edc07a80fd01f6034412c834302ca0aac092801d039e3332155c55f039e1bb212cc03d012a04ac35381250abd05960b5802700f20244104827d066208941e4821b065e096407a80fd01f60594092801d0aaa379468441658a8a10140b24259804e03f400a82e324e2428c127c16128ed08960f98091004e09e413e816b044a164c5684225802a137401380fd0fea1f9c6f282ed118a0aac90d41f3804e024403c801501260a740f988368123009c07e80fb02d6005412c88bd05020afc5688091004e03f4127822501a24dec4298b20857f087c00180f501f600f44168c8301260afa12cc389004e03f40b58259049e0894176c01519310b9e00a885309b90b7e3c494bc84b30054013820d01260a743a081f387620f920b5c01502d605fe39d858903e505ae013905902fe1a8c3d787a50f6a1ee40b5825905ab0cbc7514259804e01e4140821f000603441188027002a0a0413f824b132a14120cbc19704b2109c82e82a922f509668b482a92079065e82282a922e1060e43f8855084e4094154915a82ff0054351802700f237b40b583b3273e41640bdc17b032d05ae0bf816b28de200c351417f804e00540b586a301fa1ebc3d28e2700f601e406883bd26aa0d0c0bf87e3079a20f4684417f884620f474c8e9f0872047a0b5c6a30f721ed471383271d4505964938d46821b0c6c1d4818302fe20da06dc301017d02061e681cf03ae221c183941504b1009e04080db004e005c0868165100a0b0c37180a7064a053e3588884821b020406d86e5004e00540b288050dc61ac40a7816b081a04347dc416b802a020406d86e529561a1417c80131f71053e04080db100a1b8c35887db004e005c16186e5002a0a0c0a794c900260a8420641658102036c013815d802a03442ad821c829f0a0c144816b0495043600480130542546a06dc0db002a009c08683b91539036e0b2833102ca19140ae8081002a009c0868a9d10120f2400b814f1c5e287c35286dd067e39ec33e833d071e1d1497184e5039207e425a80bd083e065c004843d1152036a0bdc43d01b5059600a8027021a0574a83876a82bb04340b28329066205720b2c10d004e00540408a9d10120f2416a92e303f238bc05e8165065e19246f28e55143e1a94004817b067a107c2a988f082cb020400a8027021a2a7440482d525c607e405e816507564e7c7f381970eb2033a16cc95122ea07140ef835104610b5608680d1002a009c54e83251c5e05941db83ab06fa02f41228867032e1d5c7f342499bca22a414180090e0508ee1a0841f0e921fca06dc0db054e0acc7fb41c5874a0a7a0cbc959054e0acc7ff410d821a009c00b80810046087c0018197064a19240e288010f4a1a6413f888501a208c414d8de5049107160cb82190c92008c10f8003021a020400a81c50dbe4a642498a1f067a05ec288823b294d071600a8027032e0864324832500464fe40868017010201cc06886e90fa2124c50f8de5038a05ea12cc3a9077d071603494a7103a4ad43028420832f0434144837f032e0ecc16c4197802a0a24011837f294e0bcc086c0271ca204341988325032e14dc06841978102009c728810d008e008c00b80151c4e065c185842e832f1b7c05e8dc51c5e02ec0d188b0821b005401380bd1c5e068c0cd81ba81ab340c16f8cb2804f020401381f70ae200541db83b101aa1b9448a810d160a4dbc1648305163e0c6c1928de5038a065c43092851f720d64371880506d9) (ReplayFast.packedGroup 6 0x389c0a0c01516e104b6a0a80d701261a0403d80fb129a2b42048c1290d0225440a08091020e2c147b986df029a035c60e8237046608d498283250fbe0c9c18a81dd0ee6497c027812d12f1077636f9481041a15443f9414d820e1b7ca409413034a004c1bf870300450246094814104f6307403c809111b24e7c1d9814c837b00e4830415d888646720a6c79b002a1204717841d168d0246340941300360694a40820d0dbe1b7408090590462024416c81590e921d342ab862d0c8a0c9c4784141802a050414481479bca2dc20a0c1290d02083403c815d01ae307435b848f046e09e40a38ba5021207dc05782970f7e1d040ee81410299051e094815d0d6e1a0460e820d29021bdc08086df04f208dc06b848f00f206f450f81dd0236051c0a18978828f307413c86b700f602bc4af8146837b1adca40820d0f4a1fdc3f9415d80f204a49cf815d05020ecc043415d8d022f440d2948102ba221c0de824b11ea1c0a0dec86b06b905760d294810dbe1b74080870304620d5c0484129825230740de86e502ba08d406b80ff257a509413b8093046e083415a80b515cd0ad624786b70ab60c5419483cf0dc620044a381df284a185c106925f11020a6402486510c5a13e44bc41bd8252057457786b7073a1b8c14488010b2d05760948c1d02ba09ec3729425160a4af459e415d873a04a40ae8289037a165a0aec12901ae307411b848f041a01ec13c86e504b6509495e811d10ea0e742c786e5056e12dc0e3942504b64b2c4bc80af0286163c00a8ad10eba40842da82b48253057409441bb95f60a22094c1290dca0b84641947b15de03fc30d83a3064a06ea170c6e5096e245409488d90f3600540e38329064a1804965875705c20ec40d9829f160a016c30d8613083a51b464642e195a20d8c46c81a5002a497c1d1938505aa17b45d191ae85bb18f46b042d595d6061416a40a5a00a02948c242d595d6245c2c28b688253083437281290126320ca3d8aef01fe03dc30d83a305120a1c02388108253509437288d90f360b540948b05050e4a1459e41299bca12dc46c801504f20cc41978128856f52ec15b8b5316d104a66328efb056a52ec5c38d230b2604a215acaf3144216bc0b082b517610b563728915041a0a2496582810b1e040441688d90f364a140d280150eba2b4459294bb1d4e071c1d8938517460f442f680b120250ade27794b282d303ec0b442b5a6b6308a155c16102c63cd2154c82f1a2106ce0fb81b2854f34c41d98a1e8137026ca504259965e15ac596424f85d214020e2c67b077d06ce1d88304832f13ec2ae4183992e17b20bfd515156505a607a811b0e810576404881e81ab148c85440a7875215a203ec093277251ea013d459015d007608a81b2802b009c00e8085003a0054013807d014e2bbc64783c901a703ec01e80d316f1029e00e8027149201f47138015282a03d407e80fb01ca00f41138b79014e323c1e48f11051e066c9aa84af01aa034423382f105ba130465740d5804e01f400e80fb002a2374053c07d004e00f400e8b7901fa03ec1139265014e0f24069d4c5051d029e00e8027149201f47138015282a089c41a407d804e00740428027003a50cc00a80d3014e2c7c1508613044e51b403e40a7804e0074a1980d3044e005419283f300824be40608613014e0a840b480d5191e46940c18271195903560698169004e00741138015073a1b8c402825924f5034e00e80271492089c44b4091a8262544a4080d303bd0076013801d01aa05740bf8915012105fe06a802702ba389c0bf80a327060244729815a82ff0054013801d01aa05740bf827d066218841c18ea5012105fe57681c4812300f4a69938301222af20aec0d5002e00740ae880102fe1b8c05382e101a105fe00e815d1002035400b80270f6a1a6c3d2869928da065c0bf821d01a205ec282421d8e861d920cbc027003a057434d946d0f4a1ed406a8017002a09f457680d107720ecc1c1939f1d4a05ec0cb875b030505ee02f8801047608c20aec0d5003a009c00a817b02ba1c1ca0f94dd06562c7c9c1868482bb03540ae801c82f703540138015043a4e0c82c941302f507161c6828100ba071210ec0d5003a009c13e827915da1924068821d2526093c9cc421d804e2bb406a8015043909660c18759032d093e02981c900be1a94272867f0969035600e8027002a01e412780d101aa2bbc07d80fd01ea505471392dd0dd24e643e887d7100209645688b25054e158415480af039e19ec211425980f203d407d8a531c5e524499382590f35035600e824f01a2009c03d807901aa200437186e90f4a138494c82ab02fe20f428242ab849e034400e80d510021b8c013807b25321ee43da82d481ab007412780d1004e005406a825b0dc61f441558b1f259625e4568843d08621c9ca3686110c26192c95f9021053e1c94a2285330eae0ec45d185fd056a492a155c01d01aa093c068855b004e005413e82791bca2b442c982a9055610f490782b720450aa649590431049035600e824f002a0b8c17387d110121b7c20c82a90abe0bb44bc93fb01aa0bbc21e843720a20acc88742ef85de110c1798533222e0acc82b42f3a1420f72177c2ef0a66413a06ac76f0b0a162406a8d5b0b863012177c3dd056640d2176c027003a0b8c0578079010d0b9e00e82e3015e)) (q (ReplayFast.packedGroup 6 0x50cc5bc80bf051e06a40ad42af81d61b4a03bc01520124344156914680eb01d4372402d805a01da092c11b024a151a134c3bf06120ea2124d173055e443a11ed43315cd084e68c821284670efc18a82de842750cc3bf80ea82333db45b9407580ea0464402802304264b9c3268232842701d407f80fd023220142708015122a4cac37186b3295605e45ae84350b623ee4a6881fe80eb084c19282130412046440282c3284a1b8c3b386b100e908cea0f86e28427084c4504207840e0a82109c2130232201400a94250eca2dc4112c731291d084e08c8805041a0b0c2709327002a509464687350ec9079600a8daf1cf20ae470141c7a50a3ea20bdcad1164a4a1433b4177848a37241214159853e176414e41198046046497c8159028104a697c8b70823305dc0ac84e1004600540e3891502522d740bc8119076e156ca118fb9086a16c20bcc01519bd0466568811902ae02dca62819b00920efc0bd928504d104a60bc942502b2138401181e517962c9495e92851ad604a20f2c36d072206eea148cac8367155c2a3417b95a204640ab87511ad504661b68391023105de450815909c2008ca1281c702ee05e61d5817882ef22840bd8b0511420efc1cf8b3d250a0d841c8817682f72c140e5930501ae06ca0bbc58f06b20db20acc4e10046056497c804101824afc0134159820205641e580fd11420e8c1478023286203f445084e1004650cc01392bd264e186c150415981fa228401180f902f205dca128159167905e601183f111d2156a0acc8a102f205642c74179a8660e441a68faa82ef138495e812882b32c941b6414f802a04de6f2843a82530a7c14e861b123d043632792a4815f110c86d408789022d1a040d48105c501ce717932700cb4164013c0151919008e013820900460194372864900e50196040802700460e341048805050e087c00180870c921b74053823105961d0c5b08064814f1e9433e86a480cb0a1c10f8003100a0ad4004801300ca08f4a09884b02ee53149b740878412201438382c310b219340a74081804e2bb401140278046029c0118081004e005407e8e27089a125409b4027900a2bbc3728ffb26560a2414180ff070e009a040c023014e01e4040935d044a008a040c081004620143408087020e221c99a813700f22f443ee86b31806092ca4b40878046021c053c38d05110246402869b0439021e04086dd12a25204011880500f2040407c81df010e0e1c13d8c1d034a504c118801b0e8a0562043c08100461a0410686e08103008c1c68868804f087c001870329a20792011c02701224d7404080a70412011ca62802312622b2437284c30c920c949fc8129092638bc31181bb0fa20f5a011c027014e011c048935d0102531410480f701fe02bc32486df0dba008c9fc80871c5e084c0598810815f029c1928ffb038e509448a80a70122009c04080ff09c2011ca628209050e4a1420880af01662b9a057c10d015d029e040802701224d741448283014e2acc56486e50252087c00184c31c5e43ba043c21f0006021c4bc40a781020a0c013809126ba2b44053821f0006082c059819b016a1a9c05b40a785060a2400a942306fe092c30892a516e10206013809100f203f404083310dca4b74713832f021a04a405781af1d450206048802701020e2403d8027298a024404080fd0dca4b7407a80fb00f2029c37487d71002294c0e280b310f62b42053c0fd0dca1ad400a8e270929020607e80f501f601ec03c88bd073a0a0410f800325ba1b949ae94c503be029c4008e2f04960d4c04040a7843e000c96e86e526ba1ba415a830706a6029a08cc015023105de717935d050e092c9fc82c90425009e0bb8325004e041c2708233050e4a140bb832f1bca05e471786490412072c9b7809126ba4fe410981f7164a0b920bcc7b502f505de1198027020e1b7c27081cb1ee64dbc582809126ba0a0c144897906c6021c9428979096e00541768ad10012004c164841111fe4a6442281fb0bda2bcc16a408784161ed43dc87a50d321a6c118827f05361fcc12482fb0a85009e0138233010e04a418d90ad0b761924104807b0122124c71782130c4619fc0fb83d70f3624bc0ff87d100362b9a094c80100ae1ba2043c02704660cc4324820900f601e404884e10dbe1b7408080f905b238bc0439327015e05e415f81290fc22b9a094c4930cfe0824094817685b34164197817b8f723a8a013c2d9002a009c0fd939919e2120424a40278122009c16c92dd215a05ec35a8cf10dd207dc40081c482f7009c04882d9046612041704027850202449ae823305c60b6496e88bd004e00540bd42ed95a20b9e592927d049505ee24082e6804f01ec03c92650d6a036440d94a702f60c1c01342e7a50a2d1a16cc23309c2024416c905905c30c9c19482e085c7005471d94191b5d0b8603d8ad112f2151c2a584fb09ee1ee466b85ed14a605e449742d984661b7c270807901224d741409285164a0ad610f80030496359c3814277894e11f4232900c84670244450823304b737940a0423381222284362824d002a01e4192827906620e7412d9425259e04b40ee82330eb218cc6f2831b065e0d6c15b80a50dea311433842338ca6195c32a841d2259077600a860e825b00548a291910562401a094c07b00f205e4050879c812304a4048812d029b) (q (ReplayFast.packedGroup 6 0x120c234900c8527403c8d68477237509de23591b28233416404140c7818e48342129212818f10c421e92068107005464680832866031c08c823d07da05b624e94b5264d046604194331b6e031c17a92c115e5020ea198085018e0bd41728277108a19fc0b6811901064dec02b869d0a6d020e063827705ca0bd402f808300820dc208cc0c702da0a4c04288870b7650cc13b82e5108a42b44c481fb216e0bd408c864906e105b60429433018e09dc17288450cfe42dc18682b526f61af40b642b5818e09dc172830d010a16ec17a834705690c3604288870b7650cc063827705ca2114856898903f60e445928085110e16eca1980c704ee0b9442290ad131207ec1c882f5132a0ad682a89430d45046613b867f0b76376c1b682b502320a6c269830d201e38c48db43718d460dc404f837286e31a8c13b884506e2504c1b9c0770aca11f423c87b920250dc61d993da847b08f49db9016847b11bc11e430d80ae0c3211ec477201104d699e93070bdd031e0638135047a0c4e6df83130ed50ad69df8373121908f615a8de5018f04d41b880c7234a0212063c13506e2031c042943328de0e643e883ab053a42dc11e804111410dc600a83708327076c0c98b8286e304d41b8876b0e62031606282bf857e16146874371997a319209ac01502690d864858c8e826b021485b8a4f026a010c4108d1901064be4a1980c706c10dae3ed805703890d8602d88a103ca3eac1d181bb06c10da615c91aa86c317fc22192ca826b0d843aa80c7064a0ca418a8327188a04d421e82f286cf208438f436591b222821b0c325056b031c17a8cad19524b2a077c4fd0b49024604882b519820dac077435f86be412a0a6c7ff02990d7e29285212335031e00a80c6844f02044a140c7818e41641138c8d068e32aa09ad0db233a47348c186f50269031e06383b9044d0d7677d918f0eae464a16bc61d0a19089e17a86a2818f41645248085018e0bd411382d711122c3216bd46700ba519498580d70c22249416b4227997a031c63282271f525302079c0571285031e1c8808506520bd43518057079a031ca608fa925561d4402f80a3061a50cc4bc80f30a950d4e74080a485532bcc1544285a9460a1219fc7250c010cae00a859e863300542d84311897a1aaa064c37f01910c3e00a8b5c80eb19fc03a430b801e24ca0b8c5cd02e10c2600a86d6860f00541e243038ea220e2180c2fd0f3d0af600a82bc85fb2d1400b42f9802a0f62117c69b0d32003c00b862c8047087c0114203840608ba16ac2d515cd0bde28e873c85a3003c16842f5801e0212147c21d051e2fca13bc277094e46b4238900e85e743448cf82b920110bc600a906121060ae47e240d58a3e0352177c52315e9035629280d485c312148db411982320b82176c5ad0b560ba629985f085cb0b9480b9353201d0b961729199091246ea172c48308fa467a171c06f1959046608c837106ee3402170cc3d18e20dd459742df84ce486216ccde505110b565ea85890b062632164ca2710490b0e1478c070ba22fca032c06503bd02460488b2a857f03145be42b586e20d945aa42af9ec22cfa11ec08300be08f2149d18b230e11f4803428f8ba6175c6a2427f8afa348a132cb730ae633e2128cb190ae62fe2111c6a70abd07be0f78b68843b2fd42f985c70b922fb2109c265222d076e2b5858516fd072e34d88010fe61dec28141c7838e164a0ddc10101f2077a0cbc3a7046105363a1821d0f4208c209cc0b3016a009203ac6470d4a22a43be800b08c5008e001827e801f00540118075001e4be45248b708143073c050877e81f716cc2e68bc480e7172c07d406582724d9a007c00f00e60532003c80510d6001c3228766801f01d40078e2f00ca2014011801500e63dcc0cb86470bd6029c352935d059619fc122879b2532072c54680090462076c3a2840b235211247c041b3965e30f41b38c20832f01cc0a04091986e0d9c60f407380ea003c032880500e63734529886b0526001a039c07509c201cc007c091001e05360a68074801f024403a87a500ca3dcc34d8699100a00540e582310e86003c94c8b70812301d434c87b500ca008c85b80908313052468d8d0f0b7a2fa20a4cbf1029105fe63485c1178d01be111942880cb01d40328647014e01bc03a8647115200241e6846d09c21b7c41e8b2480cb019400a843b00ca05fc111942900de2a341a584e102f505fe0118cac81d70ba439c406f80ca01bc03a80eb00460e647178245048d03ee2eb8bc681d70ee4037c06500460e44011806f03750066644909708560062051c043269902360a88196810f1ad424a406580ca03f40bf80fb00461204051406580ea019436e80151826021a032c065090201d437488011c5e294c9cc888710d6008ca19808d0c2619140c4821301d600fc59287eb118d062603a80230da64c2c60e9412811b38bc3528a1f16c24ddc157406589c2023495f806500e9023603a84e1004650cc42290b7149e040407c90590dbe020400a80a7046209443528a1f1c5e2d845688979264e4ddc3a8850f00de1b4c06783ab076e0c9c19481b303be06242c6801500ee135c1478b0d206e02347d38fd4811b005401a83fb1132228c156808d21a90a3e5638427201611c48d142518d321ee414d8af304a20ee4586815b87222222051c03d0146) (ReplayFast.packedGroup 6 0x130468e408d9202241c45188512586437486a84551fa9013e5688979011a082c00782d109c60b3c09a83b305320a5c1d2880b004a065c1fe804e834b096c1418405071a0dfc9b7800f09020ec41d9880b11420d940d287030046004c15087090c4608c43a98015270a17b40b885fd08c2135e15c901289033a9c450447d88fa120226ac7451da5134e00784b889a31b2c7da44298c7218c48e644238aa6197c380875286830d0420f43838852108a15ac383056911867db924b086a496a04ec09d08c10b4e00a82d28857193ca3642138856084a266c6370c6618c488f42dd85ba437431890da875303ec1d444c3a0ae445c15c925a88d711ac219844923510c263568308857b4b0c30382bc88fb11f445a44c18d8e1e3a25fc5c30b9e31a2041c0830c5911e623c919e885310a47d744bd96c6436a111c01b09f6088a210c737142d09ae11985ec8307108425a40a384d6060c051426ba372435c135918a837306e4335421384263ed2257c5cf0b9a2b92254ca951522172c54d41858046092a039c073095e2f320b8c171030a2fa460385bf17f9020e04185f0839b073457b84bd15bd073625481cc897b16fc57f44af8b9a31ca254c5cb0b662be2216cb5719dd0bce00a82f2881b130c0b9412ba93604aa0b8c1710859032617e80c883cb19f4206408181020792253c37f0021129610689628647005c00789be858f1f44191423b8fa208ea003c0070dc9083e10782c6893f24a464843f59626236204cc3f50132118a247c5b31759120660285c11ab50d861b0828e88fb17342d98bfe85370a6c421442d956e10b2235cf8108623e1a0bfd2290bde05fa180c4b10b220c02233c0dd105622b2232c86f2029117e94284b1031111364a18d6c8817102c35791030c6643fa101c08b040510de1c68010885f2bac2c18585170d106e21e9008823f047c21e8e748257005c6b8812a87bf0f7c40542d1a67a0b42071c0e3294d0b4e169843f24a10b4e7bf84332329038e99e82d281bf44d406f80e308350b4e16992850c221292216cd250b8235721f8c395223a199c7ad41cf839e0fc2215c27304ce3d52214c27304ce3d32213d3dd10ba139a211d0d1233a09b47bf442181c2092a202c71d0b21062640d92ab294d05260a4840503110c0625784ad01c2357a169d33d250a0c0483f82d2883343648e2826d1f0910462088419087a11247d04419882248c421f8fb084a309442c2856b162905fe2c882431c92018425a40dd81ba233207dc0fb02fd104e08f843f087a36621ecc5a107b11046222843708863e8a206c7a30e0a1e2a205c6af0c8218dc91f436186c217542e98c5086c32f342e88bc0831305241b08188880b06242dc85d317f90fe60be85a6851f0a3c2f943f58cfe4d9a032c67f093e01921f9c00f028b051437243f18f0216b20a2c14509c90fb600a900687d72a941ad84db18950f9e56f80a917d10f8610e8e1b1a490f7634b871683ff03c40ef81ff01ba009204bc09707cd0dbe1b78cb887b71cdc96243d9893e077a1e5c015210641cc1588fc4878f0a1c048435b89a2133455540a186b60d6414d81d70cfe028204cc09903bd0f1667387771a4507c62e781f084cb1ee49af40e784ca161407343b5974e2ecc2b68bb8875f1c84399862c8753312c6198bc1189216dc48b43a78f661a8a1cfc6471c690dee00a839e854b0dec15292c2874305e4224830e873f4b2c2248346873b144425a42e3801e2b6a16dc00f09c90aae3a2943682531b0407182da81230054094809105c5085615592fe81231dac19880910ed61cc422b874500de085212cc2590b0a2582048c015025202421cdc3ab073251ea1a3cf891e8e0ae478f42f987362e12048c06f012105d68498d64827b1c643048712812332b409e839d02ea1dac38687310e5608541a387450d261db4403809116562c9c2e3873f05f10246398857b019a02420bacc5d16621cc42b7894f0a6e51c46318745244208c463b88071e9630fc70393cb256a0be46168cdd18d60bfc445817525710e7609e876b0e6208543a2876d100e03340d9413d8ed61c34398872b042a31743a2876d100e0e741a3813d1fad0e7662e8015165e316c6398c3d0d2607b41ed888d120616642e88c4a87371a4c5c4413d802a4b544468903027a180c886438fa4523e6c89e438581ae45d2177d4e72659035606a82ee86c30fac5f942bd8c8249720cfc0b10579034e0d3819f03bd0046008803d010a42dc68c800f01a60f241c2836101a600445bc805f010a03f47358e63085a39d21c2c01501a6380c0088b7900be021407e8e6b00061f9400780e51cea09542334383899a34d2069c08501a600421bbc1a91e290dce0d1819b03bd0dc61dc8367801e1a8a1a3cc5f0af62cd2186cca9189a19a462742f585ea4024496919a85eb0bd42428487202d0bd68e3848920250b7e1cf88a0847b08f41f642b5989a136462542939e02166c8e142639ad213542698aac830709c4131910e82bb31f4a4886bd0685056e0ad815d2331056e21b8119887a46e2051c2df21e1020e0c185468023028c08c8083286251b4a198de5044a184ca0f806d0021028e04281190106028ca18946d0c26016c6f288a103ca026c0dd40a38146379404140a3810a020c02180a3216e293c68c8b25195a0d9c0ad427785260ad413b9016856b))))) (q (q (q (ReplayFast.packedGroup 6 0x1042191c03f12490c661c48010861b191c6fa42fd85fa0c3400a844508863e1a186c6bd095a105c17e8663194e0a0c12c42fd802a1844a36815a80a7014c14342fb866e4bac71442f981fa0bb602193ae846b0934008422f802a42120cac03d2a41060e20b845882f738bc6e686a5094a19fc071933d0305016e55e8d9100b2016c0ce40238046379434d946d001e0a2406b8de528da0a0c14488a9001220043748ba50d6a06541c3834b02f5008e3dc8023041f003c11a40238f4a1cdc48e8022810f2bcc15b4023810e1b7434d86991002003c00b8281043e008c001822f075e0bec15340878d321a6c1078801010d083e00780170e861ca41f141e1a56a083c2c9415382a60d620c8c1910b96123a0ecc1d903c20cbc6d341e184220764001821f064e078420941d985da011420081d90fc214ec5e942eda8d20cd417c82ed065a3a7c6c0844107850bb6176832d28ea07d217cc01105db0cb4484800285b700540b542d1957a01740f0414b829631cc2df8c4a829716cc0a542cf80360a22166c15f05ed0b1e1a786e701860e44a1192d081871f643e8802301850ab63798e3285531614588411f802a047a127c24f00310a9e2018542854719f43bc42a184f60042125d44f0f720d9a0ddc27d003502a644d83fa81370934008806e80cb075c1ce403f80ca00fc276406580ca191c0a04065807e191c32292c100ca0c9c21b8ea280cb00fc351864900220a0410f80030c8a1dac01f807900f603e408086190c2a184c30883b301e6138c032824b0ea6254c09a809b0ab206ea032c21f00060d5c03280a8853311f445a4285877a1a8a054c7dd132a12d201fc00f0c920a1413580a9007e03b60088e8f050102a6323864501da0a1414c80a883c30a0400840a9801e152ca27876b096e152c2d7800f002a09b40f08ae301522fac1db8ceb26b6348a0f0c015001e02b40588a99076e2b5c9ad8afc81db1924142826b00d619143b5869b0dbe003c32384b7054200546228af11a92344405680ed104e237c44884bb19ee4bd49718d43051e07849d242a1850a191414cc01506b90a1600780d684db106c80a426b85120242132d18d20ea401c8c3917d11f6464a127d3270821091e16d84e282771bd408a813a83eb0f241e6836c83df146c94841ed83de339c0f68b8283df07d40f741f183e22f1c6398c6109ee12fa0f8c1f10b9e16dc63384f718d907c65e18bcd09ee07c2122c085012109061668284846f037c2f740878dd222ac043423581ae072e00a815a81af072c0b980d71c4e2af420941cb81ae000c10f81cb20b2191c6f283ff050638320e5c0d703960f241e78a9d023d072e06b808104fa104a06bc32901ad054636e81ca81af035c82c8151010a0e34210897882a313b419380d720b202141c684a70dbe1b7402783b112f20544013420b807a23f20fec05f27d9035e19480d683cb4aac56840b7816e3e1a0e2d1831ef609b486641a5a0c242041368f3482df005462241518a8e048c21182308247152c0f2854681af050427683250dba1b7c32380a70462035c94c80090dce2a34656935104b1035e27686df02820c941bf80d70505036e1568f6881af191c053929909ca00240058703054e4cf2061c34f048902d6582810301ae0c12059c0db003607dc1db8325077a0ec41c880b3260a2c1406b8305127902ce25b80b501ee02cc1b9834d0efe2a3406189b51386248c191411d9a7a467a06dc14102460ecc06d81590246006c1dc83910672015c18a8325023a005400782f125960cfc1a9830c81b7006c09183b900ae0c9449e8015072212dc1b1804901fe53147e780db06a20d340748a8d26960ea419541238036048c0a881fb07320e6c1d58b050609054600783df064a0e441df83a3074a00540a888d904820bb40b885ed02d7436426b91c682a3003c27193dd0d8207f2091c01b064a048c1be839902ee091a091c23304d605c4195411d8092220205bc15f210102361ea87ba80370c9c00d408382d62eba027c12312f1009644a88a88037009412d801b15922acc083840d020e0a0c1bf824b080a1844a7f4025809e096c1418235046e006c9d4810705fa035c1c483e5004a012408e800f020e02349d48ab305fa1a8c1df81c50ca20a64041404f8036041c00780b704b60a0c11a823700364ea408382fd01ae0e241c683e5004a0124328804f023b0ecc02b93db26ca047443c404f820e02349d48ab305fa003c1df81c510160a64167862d032e093c59c401b86fe013c00d800f04b60a0c0a880092532050200dc04f001e1a8c0d2936f16c205bc960838d076603cc02b9365260e0a8c9a5801b001e1a8c163801504ca0aa20d2c04f001e02de05b86a282a306541258661089902de1d980570dfe4d9203ec07d0b12029645c8d290d26349a03ec00f243a003c17c404f8712096c141804f00fa01a4202820b02820124a62802501be054405b407d84b6005402780a516e2012403e830f02f210d418c40a584b600541c6804f0506082c11a8b7101fe03dc02494c5016e00940a880a516710096a628139004a2204049836a814b25141f2408d8fb6185c9b2404f84b6498c141824d06c6003c1c68315034a3d0c11a823703c20054965833f05e20b742948757198a0f041e9888b009e107429f8491011a08a46de813d0dde029472c91850f22) (ReplayFast.packedGroup 6 0x2294361409f8782022e1a6832d06fa131c1b98499074a13a43c983850bc6022c2f4853b057213243279378811714bc045849b0f260ac4265809f0d1206340188639027636cc26f43a5869a0cb41be84c7074a0e1c2f143a586e6126429983a486e70dcc2f182b91bca13221d2d483057213221b9c03507a50d3619683cd07aa00d42448519079e0cb41e683a507aa00d431c848907f6227446983c307be0cb41e683a507aa18e42448373069a17dc2fa859b1a350f7e21e8f0887bb14eca4943d586a20f541e683dd1bca0ae470943dd86a20f341028de50572383c2188e2087b317dc2fa845927a90f561d2832d079a0d442fd8455114e205c27883d50572379470c8533278a38842248d7687ab11dc2fd8455114e234c99d88f30c720ae470e831b064a3a3474e875b28d50e96196850f074a0f542928e8529263ad21eac3cd065a14941ea949505720cbc70443d58a1e14942948de929060ae46ec43d3891214621e7c0151ce10e96290832c8117022c2fd85f708ea4c841d243cd86fa0f3475f83cf1b3e0f4c3278e2506fa20ca1e9c37d079a51b475f43cf86fa112478743cd86fa0f2621e8f0e8787122c99d43c1887a372a1ddc4311d710ebe36f87ad0d450ea636e9488874b17dc2fa847526490e8e00a8db0873b005473b43958bee17d46c58d9508ea176a1c3c43d0b010e162fb85f50776121c29588d086fb005473b843d0892397c82c8d7e86e711c422988a51c2d0db62128eca84c31904130435391aa17721a8c0151cbd0d3600a8e64867b005419e4341802a179219ecd7f088239da19dc46f08a10cd607e8194865b005473f43218bea339a18fc01106c60242093c12705e5034606886e8860b00549ad42e3820e003c35180f781ee042a167cfb709a23e12079c7dd01e61a8a166cb990b0a350215ec01512250abe8cf843d23950ab610b82bc85230e34910427985061014144400380060d4a13ac003221509c600182ce80b7000c02d40978006025a0ddc0030375054600181508037000c00d426f80060d0205ac003016902ce00180b28133000c04c425f80060f620ffc00303fd0496001812481a7000c06941658006059212ec00306e5095e001894281e7000c07941978006065a0a6c003029903ae00180ea81d3000c07440f1800603c212ac0030679094e00183048493000c148411b8006046a118c0030461077e00181de83d707ac9c7422f85c612e2116c03f0d49088e2e7840e83eb18e4a3f4179849a00440fa8a8d044609c40bc4223844607d45468f6504ae05e2111c1f5151a09bc0bc41f5951a07d40bc827504ba44c20faca8d1ebe3e1c12f8179864a0aba07bc17901eb379400a80f501ee10ea0bcc179070a186c00a80f501b2284c235417981ea03dc1cb8179088e0c3a0ecc32d09d9047e42688f30559020698b822d1631000e00a81f51cb60c9470180031cfa047c3258e75089235f482c92a51cf20ae46d740039cea380c0408ddf0c8200dc0018255042e213413088f31cde36f47168e568103076404041f59cea07d472b831f03ea395c1118ddf1c5a39bc08f8e7d0c661d64156890710a21aa46f28e0284470764190808083eb0d8ca3a822f0446000c1b1821f066a0a040fa422f8446000c19d825f06c6087c1e68e7d28e21d64612832f0501088e001833b1bbe0d8c3eb83cd0fc21db43ae816116b50136391804d24810806023922a822f045c27a419da102067421e9076833b067432390830c9e4184218844920f23cd415c82f91f890676221907c81cb09e4008406380c6120c01682b91bca443c102910680c7018c1be4067882a182c490406384225122016c68d059a0844965822308de0e1c1118469073a00b402482cd0422092404992c6805b0e74166863d005a37fca4a938d045e14cc92c8dff00c63ef40af8515022e018ca3c8dff0729018e6ff8f1306a500b61ce82cd074600b49e2946d0a661844033836d00c61534a48406781fa3bf402d402d87460e74016806300ce0d347d9406788664e34299924680c70b341b6854f002a46a2016c3a30a520b3401b8049073a18f4100822307d24a949c686110a660e9440d841f00a2004c0318067005a0d4408b844f102a23cc34b8cec805b3bf47d9913f033a057c12980b901ca00b21d2c39d271a14cc1d182cd0a9a0db400a91be86db14a431e81170de613cc45b869712020db21d1c39d292a0054840439d844611cc1ce435986b24f121cec01523890b36111846f08e60b3491b8de5222d0b36111846f059a0e1a1ccc18b01790e1e00a919c859b088c23482cd1bca443a166c22308ee0df41668de51eae387c1a9c0fd00b50b36a4a8223059a379483542cd88ee0df41c3862f0c9e37fc88e938d0a66445437981170a520b34568854d06a50b369c68533222a37fc88e802b0eaa0b321c3c477254a0df66f28fe286db144c676436b8f5617c21acc0fd028636421abc58902790d4e2798b37117d0d4631c86f30a3a168c45b890107b90d36299938c84c32134479884f006e1bcc13082ac844700548d8416983b205a2006c00d044503be30e80ee8577076415d40658fba0192127c00f049d08ee3f0823a82cb07dc0b24227844e2282077c61501dd071e1bf81c6865b1ad4123432b848e1b92127c32b29860c8c4a090590d020a7c98384b1049d0cae19189250c8e)) (q (ReplayFast.packedGroup 6 0x5c00a80dd08d632349c18043159e4164a1240dd802a003c06e81091c4e0bb4090d015022f112478f410996e2017c55e826c81bb005400780dd16e2017c55e8126820b10f417940dd85da0dec39783a0817702ec0078325048902ee084832b0d6a005410c821b064a25e4568800f002e10bc6f28105284a3fec00680dd022e0c0c0909521017605cc25a8f9f294e014a090c23d093a009a08bc017022e08f49c3868a822f127422d8ace821325e4568802309261ac400a8105048e1b7c324800f064a124c717867f03c205ec04e83c700a6016425a41059bca056a04ec00f013a014a075c1cd1ef212a42578c8515fd035600a834681874f6c24640a9818605e202ec281051201740c240038006070a053c0a7037a4342053c03b006e41da04fc09f237611e48e3409f813e466423f919a813f11ec170409d80be0a1a04ac3232679020608480d909a5002e33f800f002e1a6c37480150d6a1ef422e8683013a53f400584070929019e32a912c805709741df4003873a10f404a8067000600aca2a8ea88057019c04085e30056375c6c1402b810200aa022c121008a2e841bb8199034204e4410815503bd025621283bb0103000c32592a500cf019c2fb85f5013e04fc2fb85f5013e34fc2fb85f5013e019c1d18d1b090e020404a80a6810302042fb85f50bf6027c699849d0bf2352c033800306da14d41ec4095813e025400185f70bea346c283813a814f17dc2fa85fb013e0654699409f8bea029c00a809f0b5e02541d180030e1a04143e587c70f8202a42ef8d250f32246447c87311a461b64690800f07cd02a60018081012a027c2fc85f5014e345c05485fb1a0e128408b80d51a1e17c41b583ef0efa03ac0e941178a6a16742a9836b046102a62fa80a7013e02540408003015214d42ce8d0f0be20dac08b805703b1045e2fa85f91a2e08c4075c74504fd02a606a85fb0bea029c68385f91a2e2e3425a81d7227a02a206ac5f5014e17ec68385f91a2e027c040859b093a1164054c5f515d5029e05380b10745029e04f80950102019c00185fb0bf217d45f48bf917de26a458c83f717e614d42c48c050e5a11643c38183093a073a04fc09500ce0e8c2fa809f02562fa204fc3a3002a027c0c68e72813f005406a8de0812b02a406a81050bee06dc0e087c10bea027c7ae80a7012a346c00a817d04ea06c45c18adf03f20c849418893105207aa053c09f000617dc2fa86450f6a1a94053867f26e2058a04fc003022e1ecc34685af00ce1c3408287cb0f8e17dc3e085f5013e346c6ae8795123223e40758d59087a1b42075c5f50bee0e8c00780ad15ed027e00181170152020403385e1013e0e9c3d98645001e1b7c35a80eb01ae075208bc0a9032a1784062808100ce045c1d141958102019c1d185f70bea346c08bc47109123b9c24e811682db4fb414441638276346a09fc3f71a3504ee03383a308e2121c76f412b890e0f7a08bc4251da9035619980028153091c040409f8bf217d468b83f71a75025603383a30912121c7864081870e019e00183510c9622ec1d185f507fe142ca36850f0a7a019c04a809f15a24aac0548f091bee3a840c682c9076e0202054c003117611242188d731b1208141ca409f8b8a11242c040958652000a045c6b50461019e1a882250005015624e82468057112475c400381160e8c02a8049265e0154024840100aa000c299802b08920cb402a80030a6600ac218875700ce0154001853306820df41968205012a36546c580a91b3d025602a82f90681019e1a0837d065a17dc2fa8d891d963b5407e879301523b14095813d03160d4c482402b868201541be832d1e1e3c240548ee1040a3b4421983351b35000e033832d0bee000c2248df71dfe00ac0af81168007019c2a28341012a000c6c9409586820cb427888b71202000c19686f300ce366c1148d7280cf0d0402a8359013e14ec04a80671b25027e9c68054812b11241ce4067865a1bcc02a837d1b36367c289875709e222dc48094950e22365202ac32d067601540338e8680ab0154033c43f0129015606a833b01160df419685f70bea36e475f8eb50f260154467806680ab022c6dc832d06fa3afc19d8eb50f2603542fb85f500aa019e1cc85dc80ab0cb41be8ebf06763ad40548ead011636e406a88d5120a01540d4856680ab0cb4407834106fa3afc19d8eb501523ab404a85fb0bea37a402a8ea9093a152c69540558bf617e402a8066812b035419d808b06fa0cb404a8db91d7e3ad46c1809f0152065475640a988e64c7a04fc09506760dca04ac32d0a4a027c06a801706760df40548f0d1b2a058c6f9832f1c3a00ec09d8edf012a159c0cc81a1027e09220b1c37d06763c341a0803902763b7c04a816d06d902a61be832d02c600e405483c882c70df41e4832d015210f401d8df7065e388206ac0d5069a027c19e834081ab035421f8de9070a0df475f832d06763ad43c98639062e24144608163064e3a520b1c5f90bea1d6c0b1858a862f1c5c09e86f50eb60c5a1c2c33b087e0dce743832c815318fc054433d81fa00546bf40a9890a02a499d40d5825e0cec1a0808b06fa17d406a854b067a057c687834d087a0dcc07e8dca86e736542428d9e869b0d040458db901fa360a19ec5f5172d0cee1a8833d0676000c1a0433b81160f046dc413b8676) (q (ReplayFast.packedGroup 6 0x2e4400869900ea05340c240758c8e0a8c03a82fc817304f411784b7061a02e209ec14b001e0ad206dc13d00220c9412780db0892058209ece270022050209bc17f1f36097a030c793238900e61218061007104be0b0843d00ed04ae40283f2825329dc1e881b90591046606b8000809b473c026911f02320acc82f4119a4ba046455e805f0862493a08cd25d01fa110c92b40fb85f6038a026d25d087a0132077c329003502a612680a88163379482c8270815b2b4439b8751077a1f743e880b128de02b2058c751077a1f4498785af027a007a055c00f03e5007e55a800f059206d41e882b70b520ecc46d801f10763d4a04ac21d05860462039c073077a058c03985af0256050c6568731290a0962039c0730772065c0ca85af01f6174c62d80b1155602ac05e8095017a1df44de81370d3604a4097800b098a03bc41593d6826f1df41ed412f802a1df400081298d321a6c3da8801002a0ea41188743027e035c0ae4095802a30f455580ab18de098c34a87fb037e0bac000901718a6025460a40b187722cbc0f1800f18de30f400a936b01621a54188888f112622346298877107e217c0cf828b0342059c0c3818f185604bc1468c150e6e015c094821f026e04fc0cc8544826f1df43ff8137059631840b98bd91841068647784f704b1066627b857518c1065e5e381958b9a2c1a0c8cedd04e6099c7ac410d9e6e0002040c4b701010086192810c801b008400640ef8c5603ba0c1c1f106c105a63ec823a82c3005425e415d98ae401a0a5c35b07d5051e00d8390827f32d463840c5966219a459940a3802a028c5c280c51706051c5b4813f288613649ad413f8296051c5b48b83002a04fc9ad414b818a2e240518b850d2604fc00a814716d22e0c0628b890b8e2df49b1889111f22234481819103da028c5c287ed18121b543e287970e1a1d5c5c3891b0325051e5c180c51712028c5c2813f028e0edc0aa414783d2173c34982bd0f8a332a09fcb83014613645c240f781ee041a09ec04328dd031606283b916d2028c5c28b8309b20ef40aa83050b6e10bc0c98b81026f1d14464411f89da0002051c0a310122e0c0ed842f018a0e2c15540a397062da40078a7d12fa005426d842f023e4b5448b889303b603142d788b326a21d1439691a10146510c0c884f7288a0fe40c184090896125c5bd411f885e2e0c1b181d503b5028e0c880a32885046e089842e82330f841474113844a1daa088c32504f102e61808178807b00f49aa80bd0222084401e80fd023205740898e2708024a9430c80b9061d046608880fd172a003c25c814a822703f40e54111817a03f422180368173017c01e8e39012619d405c83450019043610c80410121040e0078284805f14fc1694029805e1bc47a680291fb1002e33f86a50d421ebc00540cf896e3cdc3af8ada816b0ef40aa4089819e0cbc01d8089002a463c1989193063645f413294b1028e3df2044c3ed025a00543dc918f019e4514324832f01121a9401d86730cfe00c48c483e90c920cbc01d80150662464c319831b22fa36f4a5889011efa08ac71e912a81471e047cb404b82360aec3a0810280870c940214045802a11aa021c04307360e24008804303f60eac05a404386320dc41d040398b2239242594037802a0002002c04305da4e0c16a4003823e15fa000c13f000246f4a438118800300e402580a3008a41f401c90d7006e012c8c581610c821d6c17b91b50e1a0cdc17f85291cd215fc15294791092213c42680050226044442d883111e621f4000813d0e2a0de40f781e7252218343778339111e224c17d88770006452c1a482c50529012e01c90d70c82011483e804b049a00dc29491b90eae065a025c19500223e0a01cc137007203948974039808a41f4025803900624664086900e8097011483e8325231614e418d9180808b012c022842b02b5012e09b804582b6527c02290d7237218dc8dd804b237a1d5c18e918128d6241c42882b90d1e403c7c18307072e004404981691d21012e45d815a808b056c287804b008a46dc290939d237901160cc91b50a1e435c71194510c2a14240d081ab008a02f20d0cc392375066628988bb2379065e10b884d11e651ac18a9180823304648cc4195889246e209fd1b908923e0a056c13f001e02b415b4185832e2b420becba70ad62eca0a5c0152371042e07a810a8257052c624812b18d9058e64a8c730ba2316a056c16307a206d418482c8803f02b400f417b8a664f120a3d059028e37942c741539bca03b602180ec828f10ac07e82d08077005483a403580221042017c035005e00ec78d40bb82f60a22003c015063e001c1b183b10192003c05d8281051208e403f8abd2706010c14e8077087a12f205dc31f000e0d8c18d8153001e0c7c10c801500fe051a056cb4f06ea0dba00fcc9b19a9001e1b1801f000e003c53b82b7015a02ea003c00f002e05f4003862312b9001e0be800f002e0d8c003861b0dc1001e0be800f002e0d8c00384570e8e1d143ec8805063e1dac73d818500ba08dc123418586c629fa0bec36310d105ee6f282d282e710b40d941538472054a0b1c49f1d9e36a20aac2a917d104fe12793648277145c6ce40db802a3d1c06a8f1f049e036a095c5cb18d10426084843f087a3eea084d23d08923e9206ec627202902ee05d8ad1001e) (ReplayFast.packedGroup 6 0x2c1a14043845e00da01fc03f007b01ec1948015003601ec000801104f60c940118437007a134c9ee836504ee10ba01ec01500f6008c192801b0002010c9e280af28da186428782dd002201e41268327033a00f40c5810f027101ee03d8313008501ee03d8043802a010a03dc037015601f403d84cf09b20f1203ec015231e110c01b407b83f6005400d8001002251bc45e80790fa62b44269808101b20d0c0b28fce806f006c01b4077a1a610c486d406b803a196a02dc015230a4014158914280ab4f74034402786660bc2003c05d003a003c04294252706001c02080e5013a0b52003c00f010a008414082d101da009c29f842f003a001a013c00f01da009a003c90f003a003c0a2880100aa001c03585f080ab003c00e805b0042054c4e08055018d01ae007801d028a202440087e900ba01ac00385ed025201749e58ad080d3091c010405d803a04aa029c01d0d450086372801d803a41640108026803b008401180bb0039008602e807700be01a400780170046304c03d807d00a6198c40d928500420754955845f0312038c18693db052e4fb45c8897880fb003c00b816904ad01ee03b86491c7a014a03bc0690046053c1444069804601a403b807b10360a1a03dc6df2922359c05c407780d21b7c011801d103602e40bc92fd09fd01a602e86df0dba01a412b811880d31d34007801702a208b434080230ea2038c04e405d80220072029c023013900862a992850d6a095c011805300421b7c08c405380d2003c0b64021a50a003c02e86b50dd24b740348abd27060bb49cc855304ae014c27b846309624df4a53807703a207240668269004206c2029c02300a612ac07d405d80460a22029c023019a1d3a001c641000500e6a0d80388087006c0ad403f8036041a019d3cb0065007601180908037005400d801d16e100ce1da8bdd02e9006e0298225006600fc00e801b00a6008c12380d91bca003c9828b050086441412c854d09aa1d143c38ca10306130c22482ce808700740198b05048e03649828053007e0e0400d804300460d8c6f28179009a05dc914913d0326039c128805d019e0ecc09a405d896e003c3488223010500ce029803f0702007400d80231bca091c07f938d254a1844309805d07e205e4026838f026e00cc067879300e9017600e800f04b2135400a82ef19c9014e01f8023003a014c02e80b3292614ec0f2405d865200fa029c03f008600741948146809b0644a30403f803a37941448113013632b2019d30f2341007e144813e803b014c00883ad12f202ac07e801d003e022400a8053001e10bc34a8033007e1a8c026830b015a0cbc113404d80221ee400e895300ae0ee412b87a50f5e01341408f7706aa0172026c053002202c445e801d00f603f400780e50c921b6c18d867f0142021a019c04d239622840728de5065e0c6c8999083023a08848c2401f804624f200ec01100a60eb400f807d003a37941278015055d00760088053049e093407e8097009a022c04c801d099a005486e9017087a00cc8cf82ad292a0f74426816b238223cc09d401d803a022c029824f012e01340088079049a03e404c84cd002a420c86e8003238210f4218919f2356056406488e705420bea04cc24f01fa4b2a045c053049e025c045804c812f004402983ad003e01f6007807c803b004402983ad003e003c03e801100a603f4127824d003a0132045c75700cb00548e5401d8726005484190dd05be15fc00e9184809710c48d5401f803e012c1d981588097004408080f901fa093c00f88d9048e01e4106808b0096025c0328291013210ba045c00f003e236402b810101f203f40088053049e022c065820d018204942ef85470e82025c8a4855505ad030604c816f057d007e029800f00ae109c150876b01ca00440648015011616bc1dc83bd049e03f400f85768117014c12783b3260e0044987829100ae0ef407e8101001e032c0458427002a037c15080e506ba05ac3a788c90531022e1d9930702b2094c14f8c75002a243c30d835f057e452415340538662022c0294099802a08f2045c7b506cd014ea4380fd024d013e1f48202806b0bc40af80d480430084011876b009e17844bc40218046179c2f68547006a092c0d383b10d460ebc4028021066e36d47148157000e10bc04c8a428043373471786a314a61f4c3e886490042002c029822f20a600342334053802a036a01ac6a30bda008c00780170ed6022c3248a1f1b9a1a94010867f04aa030401a83d7267a019406980e109462b4417380528117003c2f385470bda008c19b8db5076238a40918245038e1d4404540cf82fa16142a040778d0223648ba937c806b091c11780d10001008e01a8077019e008c9b9820e819f01dc00780d700ee083c01a837f061a0c94713864700ee003c82c8a1f0506038c067856480ef03cc03b8015021903ce276807780ee00d409e86a280ef01dc12780350376006c82c80fd025d01de079803500ee0c941418e27049e0dfc071801881e701dc01a807b02064d5401b84d301e60d0a03bc035020e09f4127846d02c2159421c8076827b0e3454940a7814e102c19c83f102f20e0c1a583fb038a226443692ed0349046612a822c81b71b7c0004035802a036c01a81188173017c13740758426106201ac4b7006a036c79b822f0d6a0c9425b80170c8e)))) (q (q (ReplayFast.packedGroup 5 0xb4a00bc01304b60a22009c0150026006401e8005003a037403b843106d1004e00c807b003a009421740098012004c1034005800a00bc01680151f0e00841de80a300e2005c01b9495016d00de1de8049003a471401d850b00850086002802d002a00bc6f28283003a055401091c500720f742358189061e00dc9654021805e379400a90db000a3e1c1418021049a52540c09081239a15fc02294c900d60ba402f402d800a00bc010805d005a08140224039801a33fa017c141000b0174017801d004201e4034812b002a09f412690db000a32348ce8039093a420401685270359017600e8064805f001c00e802f05b20422017c00705b201740168021000e00bc143405d800e005403a400b802a002c02e8cfa80eb046c5b840618cda0312024c01d1ff5010e2d78042807f007400a800a804b00541b2823c801f0ef400d400d802a003401f8b70801b006c0d781a90092066c0d1823f254a51542a28611001a00fc235400d81e200942a98555001a003a02fc449239a09848df400b8016018202bc00b01d90136005951c800b002c0024043801603aa01fc00b041500f600582ec8073002c0fe403780160902007c00f03fd00ce00593828057002c824401b801602f200bc00b15c9003e00b800b801e07dc0058023007a006c07b400f801600f4077800b00fe00e41948327064a0e4402f803f004600dc01e800f00ae00540bc834f01d200cc026807508fe052428780a7009200aa019c00f001601fc01c8057072200fc02f8325002a05e41a780e9003600f45598329064e008c9a58fcf0526027c053400f80160ca400785ed0065003e03f83bf001e00e4405800b072200fc01e801b04661e240498ac9008635ac3848230808700e402f800b007a1f74163885d015100ce005807f00720c941c8805f004600f402683f100ea05c404a8793006500e6005805f0702006c0bc92290072010a02fc00f00bd01fe01e801b03f60ee4171400b801600f4135405f856a00da020c695057d0066020803d00fe017c040842b0031020601e8f33000e13b203ec133016901ee402838d0eda01e600e942480c33cdc08f4047803613b201dd1cb00c24732015c037003602fc047822e8017002c01e801b020e0ef4023805726aa0d0c021400b807a006c0838015001601e4192803b066203d401e801b159200ac12e832f06362acc01b820900f6086c040807d053608042b14081a396111c7c4407d872600dc00784290ed606d493786c90d26420466391cc80f700f400d92f9087500ee192803d06620054197831b0076464c8be8f7d2962463a03cc03d003607ec085803e8017010c00d86490616) (ReplayFast.packedGroup 4 0x6c0178155000208bc00b83250772002c3db83b3065e0c6c061805b025a0f2c0ee813100fa07d2017c00305c900b600182f4800b00141664023800a029200ed0150046005c318812120321194294826d08563f5418a900528d6241c428857f054205e2001c0050006005c0119059293e379400f806f0512523c1cf8073042a47143988060800700bc00e800d006e00b40018de51fa9000e00684652032112478f823502f600e40019010806f0ae401b4039a8da52540ce40378906000423b802f003e003401683250862435410290d2805f192c71a801c805b018c016842b08663e1a016d0150572436a00ec00d003a404c23f800108e6403410280dc803b1a3400e4025803e0c94006801f0046512400b401f804a007c1088056803f0094108876b06ba007a012cde5004202bc0004021800a011a00fc06f003d007600b848b090646bc8e28001040a10c48d3401799ca472c157803d0095001e395808c800b001c0028325001a00741bd4013864e00d2002c0050122001e0088005801a0054003800516e1001e009800704f60152002c005003a005c6f2844901a9005e00986b700da0132009c013002a005c00e80251f11005e0108017002a004c01282b91bca3d1a012c4490009008600a8013022e001200cc65700cd005e00b80130222)) (q (ReplayFast.packedGroup 3 0xccc00f400b800e000400a803f002e003c00582db05e60014295852d004e0cfa005c32f007e000400a8007002e00141988f00800f0ef400d8007007e0004005801d0e6e143c00a80170f1a00b419f802905e6028c31d889d11e60d5a003c001001600740068007064e09aa003c03f0002002c00e8737002a0ef419f8025000e048401a87570055007639b8015064a0cbc00f854a8017000439b800b065e10ac2a5400b807e0ef400d92cb020a0ef401f8001002a006c01681550e6e0b6c08d832705e2063400e400180420002002c0410009000600a8001007e0ef400d822f005e028c00588a10766030a005c3bd002a) (q (ReplayFast.packedGroup 2 0x4c0514007807a001419292cb002a0a8400c8011049a228400b80dd064e013401982b905e2014402c90b100623eac16f90cd022a0fd486a804f05820022002c01500090006003800b29060004194801500160016001811a8003003c0038001002a00fc00b800d05b60bc419f852f0009003e0058015064e) (ReplayFast.packedGroup 1 0xd0002000c0028325002a014c00b876b06ba008a002c331000700040298127000a0c9400380150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33357 : (runProg 6 (evenMask 217) (s33357,get4 s33357 0) p33357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33357 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),Z6944,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4500 u112 112),(R Z7630 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5186,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6174,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3591,(R (R Z7092 u88 88) u116 116),(R Z190 u100 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4745 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1939,Z5441,Z1939,Z1939⟩,⟨(R u113 Z2733 113),Z6402,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z397,Z3842,Z7255,Z397⟩,⟨Z1247,Z4901,Z1247,Z1247⟩,⟨Z2119,(R Z5748 u112 112),Z2119,Z2119⟩,⟨(R u113 Z2952 113),(R Z6664 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4092 u76 76),(R Z7494 u88 88),(R u79 Z657 79)⟩,⟨(R u90 Z1424 90),(R (R Z5024 u76 76) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2258 44),Z5982,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3162 127),(R Z6797 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,Z6969,(R u65 Z31 65)⟩,⟨Z922,(R Z4597 u102 102),Z7687,Z922⟩,⟨Z1817,(R Z5243 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2533 113),(R Z6223 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z244,Z3641,Z7143,Z244⟩,⟨(R Z1072 u86 86),Z4772,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2009,Z5486,Z2009,Z2009⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6483 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7293 u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),(R Z4922 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2148 44),(R (R Z5811 u102 102) u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,Z6719,Z2997,Z2997⟩⟩,⟨⟨Z708,Z4142,(R Z7530 u88 88),Z708⟩,⟨(R u94 Z1480 94),(R (R Z5043 u76 76) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2330,Z6026,Z2330,Z2330⟩,⟨Z3208,Z6841,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R Z7006 u116 116),(R u65 Z64 65)⟩,⟨Z961,Z4652,Z7768,Z961⟩,⟨(R u36 Z1834 36),Z5266,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2550 49),Z6302,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3730,Z7192,(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,Z4836,Z1129,Z1129⟩,⟨(R u36 Z2035 36),Z5601,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),Z6564,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3990,(R Z7395 u116 116),(R u90 Z495 90)⟩,⟨Z1355,(R Z4959 u76 76),Z1355,Z1355⟩,⟨Z2182,(R Z5847 u112 112),Z2182,Z2182⟩,⟨(R u127 Z3045 127),Z6747,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4243,(R Z7555 u88 88),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5064 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2357,Z6072,Z2357,Z2357⟩,⟨(R u63 Z3235 63),Z6884,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R Z7039 u88 88),(R u65 Z126 65)⟩,⟨Z980,(R Z4712 u112 112),Z980,Z980⟩,⟨(R Z1920 u102 102),(R Z5299 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6364 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,Z7217,(R u79 Z344 79)⟩,⟨(R u22 Z1185 22),(R Z4873 u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2066,(R Z5703 u112 112),Z2066,Z2066⟩,⟨(R Z2906 u116 116),(R Z6619 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u44 Z581 44),Z4038,Z7432,(R u44 Z581 44)⟩,⟨Z1393,(R Z4995 u76 76),Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R Z5869 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,Z6767,Z3101,Z3101⟩⟩,⟨⟨Z758,Z4364,Z7597,Z758⟩,⟨(R Z1657 u88 88),Z5146,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2381,(R Z6115 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3259 127),Z6913,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3299 127),(R Z6949 u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4508,Z7644,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨(R u49 Z2511 49),Z6195,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,Z7098,(R u1 Z200 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4750 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1943,(R Z5455 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2745 113),Z6423,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3854,Z7263,(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),(R Z4906 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2133,(R Z5793 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R Z6691 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z669,(R Z4100 u76 76),(R Z7504 u88 88),Z669⟩,⟨(R u90 Z1431 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5995,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6804 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,Z6975,(R u1 Z36 1)⟩,⟨Z927,(R Z4610 u102 102),Z7741,Z927⟩,⟨(R u36 Z1822 36),(R Z5249 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2537 113),Z6234,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3668,Z7169,(R u22 Z261 22)⟩,⟨(R u22 Z1079 22),Z4778,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2016,(R Z5495 u112 112),Z2016,Z2016⟩,⟨Z2806,Z6535,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7307 u88 88),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z4928 u76 76) u102 102),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u44 Z2152 44),(R Z5816 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3003,Z6727,Z3003,Z3003⟩⟩,⟨⟨(R u94 Z714 94),(R Z4174 u112 112),(R (R Z7536 u88 88) u116 116),(R u94 Z714 94)⟩,⟨Z1499,(R (R Z5047 u76 76) u112 112),Z1499,Z1499⟩,⟨Z2344,Z6038,Z2344,Z2344⟩,⟨Z3214,Z6849,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z7012,(R u65 Z68 65)⟩,⟨Z967,(R Z4678 u112 112),Z7785,Z967⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5280 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2574 113),Z6314,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3738,Z7200,(R u15 Z314 15)⟩,⟨Z1151,Z4847,Z1151,Z1151⟩,⟨Z2039,(R Z5623 u102 102),Z2039,Z2039⟩,⟨Z2871,Z6576,Z2871,Z2871⟩⟩,⟨⟨Z512,Z4006,(R Z7402 u88 88),Z512⟩,⟨Z1367,(R Z4963 u76 76),Z1367,Z1367⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨(R u127 Z3056 127),Z6751,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4326,(R Z7563 u88 88),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5070,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2361,(R Z6090 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3242 63),Z6891,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,Z7046,(R u65 Z130 65)⟩,⟨Z984,(R Z4720 u112 112),Z984,Z984⟩,⟨Z1927,(R Z5303 u112 112),Z1927,Z1927⟩,⟨(R u36 Z2664 36),(R Z6373 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z374,Z3771,Z7221,Z374⟩,⟨Z1190,Z4880,Z1190,Z1190⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5722 u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6624,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4046,Z7452,(R u15 Z619 15)⟩,⟨Z1401,(R (R Z5003 u76 76) u102 102),Z1401,Z1401⟩,⟨(R u44 Z2246 44),Z5915,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3120 u108 108),(R Z6779 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z762 15),Z4428,Z7604,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5161 u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6131,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3264,Z6917,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z6953 u88 88),(R u65 Z23 65)⟩,⟨Z864,(R Z4540 u112 112),Z7653,Z864⟩,⟨(R u36 Z1774 36),Z5215,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2525 113),Z6202,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R Z7104 u116 116),(R u65 Z225 65)⟩,⟨(R u22 Z1031 22),(R Z4759 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1977,Z5462,Z1977,Z1977⟩,⟨Z2767,Z6442,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7276,(R u1 Z408 1)⟩,⟨Z1273,(R (R Z4912 u76 76) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2138 44),(R Z5800 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2986,(R Z6704 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R Z694 u30 30),(R Z4110 u76 76),(R Z7510 u88 88),(R Z694 u30 30)⟩,⟨(R Z1445 u76 76),(R Z5034 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2303,Z6006,Z2303,Z2303⟩,⟨Z3188,Z6812,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z6992,(R u1 Z40 1)⟩,⟨Z941,(R Z4620 u102 102),(R Z7751 u116 116),Z941⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5257,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3684,(R Z7174 u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1086 22),Z4783,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2027,(R Z5504 u112 112),Z2027,Z2027⟩,⟨(R u127 Z2834 127),Z6543,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z470,Z3931,(R (R Z7317 u88 88) u116 116),Z470⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4934 u76 76),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2156,Z5826,Z2156,Z2156⟩,⟨(R u90 Z3007 90),Z6731,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z719,Z4186,(R (R Z7543 u88 88) u116 116),Z719⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5052 u76 76) u112 112),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2349,(R Z6047 u88 88),Z2349,Z2349⟩,⟨(R u94 Z3219 94),(R Z6866 u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7019 u116 116),Z88⟩,⟨Z972,Z4688,Z7801,Z972⟩,⟨Z1892,(R Z5284 u102 102),Z1892,Z1892⟩,⟨(R Z2593 u116 116),(R Z6340 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,(R Z7205 u88 88),(R u15 Z320 15)⟩,⟨Z1174,Z4853,Z1174,Z1174⟩,⟨(R u36 Z2043 36),Z5650,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2880,(R Z6591 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z551 79),Z4018,(R Z7409 u88 88),(R u79 Z551 79)⟩,⟨Z1377,(R Z4980 u76 76),Z1377,Z1377⟩,⟨(R u44 Z2197 44),(R Z5858 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3063 127),Z6756,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4343,Z7568,(R u79 Z748 79)⟩,⟨Z1606,(R Z5093 u102 102),Z1606,Z1606⟩,⟨Z2365,Z6095,Z2365,Z2365⟩,⟨(R u127 Z3249 127),Z6901,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3560,Z7056,(R u36 Z159 36)⟩,⟨Z988,(R Z4733 u76 76),Z988,Z988⟩,⟨Z1931,(R Z5308 u112 112),Z1931,Z1931⟩,⟨Z2669,(R Z6379 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z378,Z3797,Z7231,Z378⟩,⟨(R u22 Z1195 22),Z4887,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2104,Z5732,Z2104,Z2104⟩,⟨(R u49 Z2917 49),Z6639,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4064 u76 76),Z7460,(R u15 Z630 15)⟩,⟨Z1411,(R Z5007 u76 76),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5958,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3124,Z6784,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z766 15),Z4458,(R Z7609 u116 116),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6154,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R Z6932 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R Z6958 u88 88),(R u65 Z27 65)⟩,⟨(R u90 Z904 90),Z4548,(R Z7670 u116 116),(R u90 Z904 90)⟩,⟨(R Z1812 u100 100),Z5220,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2529 113),Z6211,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,Z7133,(R u65 Z233 65)⟩,⟨Z1064,Z4766,Z1064,Z1064⟩,⟨Z2001,(R Z5478 u102 102),Z2001,Z2001⟩,⟨Z2781,Z6466,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z426 1),Z3877,Z7288,(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),(R (R Z4917 u76 76) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2144,(R Z5805 u102 102),Z2144,Z2144⟩,⟨(R Z2991 u26 26),Z6713,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z702,(R Z4118 u76 76),(R Z7524 u88 88),Z702⟩,⟨(R Z1468 u30 30),(R Z5039 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2319,(R Z6018 u116 116),Z2319,Z2319⟩,⟨(R Z3200 u30 30),Z6825,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R Z6998 u116 116),(R u1 Z44 1)⟩,⟨Z951,Z4638,Z7764,Z951⟩,⟨(R u36 Z1830 36),Z5262,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2546 49),Z6290,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3701,Z7186,(R Z295 u102 102)⟩,⟨(R u22 Z1095 22),Z4810,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u36 Z2031 36),Z5587,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2846 127),(R Z6559 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3976 u76 76),Z7342,(R Z483 u26 26)⟩,⟨Z1341,(R Z4954 u76 76),Z1341,Z1341⟩,⟨Z2170,Z5835,Z2170,Z2170⟩,⟨Z3012,Z6738,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z731 15),Z4210,(R (R Z7549 u88 88) u116 116),(R u15 Z731 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5056 u76 76),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2353,Z6063,Z2353,Z2353⟩,⟨(R u94 Z3223 94),Z6880,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,Z7032,(R u65 Z115 65)⟩,⟨Z976,Z4700,(R Z7841 u116 116),Z976⟩,⟨Z1911,Z5292,Z1911,Z1911⟩,⟨(R u49 Z2610 49),(R Z6351 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,(R Z7211 u88 88),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z4858,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2047 36),(R Z5679 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2884,Z6603,Z2884,Z2884⟩⟩,⟨⟨(R Z562 u76 76),Z4030,Z7424,(R Z562 u76 76)⟩,⟨Z1388,(R Z4988 u76 76),Z1388,Z1388⟩,⟨Z2235,(R Z5863 u112 112),Z2235,Z2235⟩,⟨Z3086,Z6762,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z752 79),(R Z4355 u112 112),Z7590,(R u79 Z752 79)⟩,⟨(R Z1630 u30 30),(R Z5123 u112 112),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2369,Z6103,Z2369,Z2369⟩,⟨(R u127 Z3253 127),Z6907,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z173,Z3578,(R Z7086 u88 88),Z173⟩,⟨Z999,(R Z4739 u76 76),Z999,Z999⟩,⟨Z1935,Z5312,Z1935,Z1935⟩,⟨(R u49 Z2719 49),(R Z6394 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z386,Z3829,Z7248,Z386⟩,⟨Z1199,Z4897,Z1199,Z1199⟩,⟨Z2112,(R Z5739 u112 112),Z2112,Z2112⟩,⟨(R u113 Z2940 113),Z6648,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4078 u76 76),(R Z7486 u116 116),(R u79 Z646 79)⟩,⟨(R Z1418 u26 26),(R Z5011 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u44 Z2254 44),Z5966,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3151 127),Z6792,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4470,(R Z7620 u116 116),(R u79 Z787 79)⟩,⟨(R u36 Z1724 36),(R Z5179 u112 112),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6937,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3294 127),Z6945,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,(R Z7631 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5187 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u44 Z2465 44),(R Z6178 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3593,(R Z7093 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4747 u76 76) u112 112),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1940,Z5447,Z1940,Z1940⟩,⟨(R u113 Z2738 113),Z6410,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3847,Z7256,(R Z400 u88 88)⟩,⟨Z1248,Z4902,Z1248,Z1248⟩,⟨Z2122,(R Z5749 u112 112),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6666,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4094 u76 76),(R (R Z7498 u88 88) u116 116),(R u79 Z658 79)⟩,⟨Z1425,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5991,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3163 127),(R Z6799 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,Z6972,(R u65 Z32 65)⟩,⟨Z924,(R Z4600 u102 102),Z7734,Z924⟩,⟨(R u36 Z1819 36),Z5244,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2534 113),Z6226,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z247,Z3642,(R Z7155 u116 116),Z247⟩,⟨(R Z1074 u86 86),Z4773,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2010,(R Z5490 u112 112),Z2010,Z2010⟩,⟨(R (R Z2803 u86 86) u102 102),Z6486,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7294,(R u65 Z446 65)⟩,⟨(R u90 Z1323 90),(R Z4924 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2149 44),(R (R Z5812 u102 102) u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2998 90),Z6721,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u94 Z711 94),Z4146,(R Z7531 u88 88),(R u94 Z711 94)⟩,⟨(R u94 Z1481 94),(R Z5044 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2338,Z6028,Z2338,Z2338⟩,⟨Z3211,(R Z6845 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z7007,(R u65 Z65 65)⟩,⟨Z964,(R Z4658 u112 112),(R Z7779 u116 116),Z964⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5267,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2551 49),Z6303,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z300,Z3733,Z7193,Z300⟩,⟨Z1130,Z4838,Z1130,Z1130⟩,⟨(R u36 Z2036 36),(R Z5604 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,Z6566,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z504 90),Z3998,(R Z7398 u88 88),(R u90 Z504 90)⟩,⟨Z1356,(R Z4960 u76 76),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R Z5848 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3049 127),Z6748,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4250,(R Z7556 u88 88),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5067,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,Z6076,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6886,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7040,(R u65 Z127 65)⟩,⟨Z981,(R Z4714 u112 112),Z981,Z981⟩,⟨(R Z1922 u102 102),Z5300,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6366 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,Z7218,(R u79 Z346 79)⟩,⟨(R u22 Z1186 22),(R Z4874 u102 102),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5705,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6620 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u44 Z585 44),Z4040,Z7444,(R u44 Z585 44)⟩,⟨Z1394,(R (R Z4998 u76 76) u112 112),Z1394,Z1394⟩,⟨Z2241,(R Z5870 u112 112),Z2241,Z2241⟩,⟨Z3110,Z6772,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z759 15),Z4366,Z7599,(R u15 Z759 15)⟩,⟨Z1659,(R Z5158 u102 102),Z1659,Z1659⟩,⟨Z2384,Z6118,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6914 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3316 u112 112),(R Z6950 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4510,Z7645,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1770 36),Z5210,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2515 49),Z6196,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,Z7099,(R u1 Z201 1)⟩,⟨Z1023,Z4751,Z1023,Z1023⟩,⟨Z1944,Z5457,Z1944,Z1944⟩,⟨Z2750,Z6434,Z2750,Z2750⟩⟩,⟨⟨(R Z404 u88 88),Z3861,Z7270,(R Z404 u88 88)⟩,⟨(R u90 Z1264 90),(R Z4908 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2134,(R Z5794 u102 102),Z2134,Z2134⟩,⟨Z2961,(R Z6692 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z671,(R Z4104 u76 76),(R Z7505 u88 88),Z671⟩,⟨(R u90 Z1433 90),(R Z5030 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2265 44),Z5999,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3175,(R Z6805 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R Z6979 u116 116),(R u1 Z37 1)⟩,⟨Z937,(R Z4612 u102 102),Z7744,Z937⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5254 u112 112),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2538 113),Z6235,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z262,Z3672,(R Z7170 u116 116),Z262⟩,⟨(R u22 Z1080 22),(R Z4780 u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2019,(R Z5499 u112 112),Z2019,Z2019⟩,⟨(R u63 Z2814 63),Z6536,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3895,(R Z7308 u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1329 90),(R Z4930 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2153,(R Z5819 u112 112),Z2153,Z2153⟩,⟨(R u90 Z3004 90),(R Z6728 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z715,(R Z4176 u112 112),(R Z7537 u88 88),Z715⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5049 u76 76),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2345,Z6042,Z2345,Z2345⟩,⟨Z3215,(R Z6853 u116 116),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7014,(R u65 Z70 65)⟩,⟨Z969,(R Z4680 u112 112),Z7792,Z969⟩,⟨Z1871,(R (R Z5281 u102 102) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6320,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,Z7201,(R u15 Z315 15)⟩,⟨Z1153,(R Z4850 u102 102),Z1153,Z1153⟩,⟨Z2040,(R Z5643 u112 112),Z2040,Z2040⟩,⟨Z2872,Z6587,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z518 15),Z4008,(R Z7404 u88 88),(R u15 Z518 15)⟩,⟨Z1369,(R Z4964 u76 76),Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R Z5853 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3057 127),Z6752,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4334 u102 102),(R (R Z7564 u88 88) u116 116),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5071,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2362,(R Z6091 u116 116),Z2362,Z2362⟩,⟨(R u63 Z3244 63),(R Z6898 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z141,Z3547,(R Z7050 u116 116),Z141⟩,⟨Z985,Z4724,Z985,Z985⟩,⟨Z1928,Z5304,Z1928,Z1928⟩,⟨Z2665,(R Z6374 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z375,Z3773,(R Z7224 u116 116),Z375⟩,⟨Z1192,Z4881,Z1192,Z1192⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5723 u102 102),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6628,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4052 u76 76),Z7454,(R u15 Z620 15)⟩,⟨Z1402,(R Z5004 u76 76),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5947,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6780,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z763 15),Z4438,Z7605,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2397 u112 112),Z6138,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3265 63),(R Z6918 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,(R Z6955 u88 88),(R u65 Z24 65)⟩,⟨(R u22 Z876 22),Z4542,(R Z7657 u116 116),(R u22 Z876 22)⟩,⟨Z1785,Z5216,Z1785,Z1785⟩,⟨(R u113 Z2526 113),Z6203,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,Z7116,(R u65 Z226 65)⟩,⟨(R u22 Z1032 22),Z4760,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1978,Z5463,Z1978,Z1978⟩,⟨(R u22 Z2768 22),Z6454,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,Z7277,(R u1 Z411 1)⟩,⟨Z1287,(R Z4914 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2139 44),(R Z5801 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2988 u26 26),(R Z6706 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4112 u76 76),(R Z7511 u88 88),(R Z695 u30 30)⟩,⟨Z1447,(R Z5035 u76 76),Z1447,Z1447⟩,⟨Z2304,Z6007,Z2304,Z2304⟩,⟨Z3194,Z6814,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z6993,(R u1 Z41 1)⟩,⟨Z948,Z4630,Z7752,Z948⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5259 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2543 49),Z6266,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z275,Z3686,Z7176,Z275⟩,⟨(R u22 Z1088 22),Z4802,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2028,(R Z5505 u112 112),Z2028,Z2028⟩,⟨(R u127 Z2837 127),Z6544,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z472,Z3955,(R Z7318 u88 88),Z472⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4935 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2167,(R Z5828 u112 112),Z2167,Z2167⟩,⟨Z3008,Z6733,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z726 15),Z4194,(R Z7544 u88 88),(R u15 Z726 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5053 u76 76) u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2350,Z6050,Z2350,Z2350⟩,⟨Z3220,(R Z6871 u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7020,(R u1 Z91 1)⟩,⟨Z973,(R Z4694 u112 112),Z7813,Z973⟩,⟨Z1893,(R Z5288 u112 112),Z1893,Z1893⟩,⟨Z2594,Z6342,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z328 79),Z3746,(R Z7206 u88 88),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4855 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2044,(R Z5659 u112 112),Z2044,Z2044⟩,⟨Z2881,(R Z6592 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R Z7410 u88 88),(R u79 Z555 79)⟩,⟨Z1381,(R (R Z4982 u76 76) u102 102),Z1381,Z1381⟩,⟨Z2229,(R Z5859 u112 112),Z2229,Z2229⟩,⟨Z3068,Z6757,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z749 79),Z4346,Z7569,(R u79 Z749 79)⟩,⟨(R Z1627 u30 30),(R Z5098 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2366,Z6096,Z2366,Z2366⟩,⟨(R u127 Z3250 127),Z6902,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3561,(R Z7068 u88 88),(R u36 Z160 36)⟩,⟨Z989,(R Z4734 u76 76),Z989,Z989⟩,⟨Z1932,(R Z5309 u112 112),Z1932,Z1932⟩,⟨Z2700,(R Z6387 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z379,Z3823,(R Z7235 u116 116),Z379⟩,⟨(R u22 Z1196 22),(R Z4890 u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2107,(R Z5734 u112 112),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6643 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4072 u76 76),(R Z7471 u116 116),(R u15 Z632 15)⟩,⟨Z1412,(R (R Z5008 u76 76) u112 112),Z1412,Z1412⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5959,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3127 63),Z6786,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4460,Z7611,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5174 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6155,Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z6933,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,Z6961,(R u65 Z28 65)⟩,⟨(R u90 Z905 90),Z4550,Z7671,(R u90 Z905 90)⟩,⟨(R Z1813 u100 100),Z5221,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2530 113),Z6218,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R Z7134 u116 116),(R u65 Z237 65)⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z2002,(R Z5479 u102 102),Z2002,Z2002⟩,⟨Z2790,Z6478,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R Z7290 u116 116),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4918 u76 76),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2145,(R (R Z5807 u102 102) u112 112),Z2145,Z2145⟩,⟨Z2992,Z6714,Z2992,Z2992⟩⟩,⟨⟨(R u94 Z705 94),(R Z4120 u76 76),(R Z7527 u88 88),(R u94 Z705 94)⟩,⟨(R Z1470 u30 30),(R Z5040 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2326,(R Z6019 u116 116),Z2326,Z2326⟩,⟨(R Z3201 u30 30),(R Z6826 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6999,(R u1 Z45 1)⟩,⟨Z952,Z4640,Z7765,Z952⟩,⟨(R u36 Z1831 36),Z5263,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2547 49),(R Z6294 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3703,(R Z7188 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4811,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2032,Z5591,Z2032,Z2032⟩,⟨(R u127 Z2847 127),(R Z6560 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3978,(R Z7380 u116 116),(R Z484 u26 26)⟩,⟨Z1343,(R Z4955 u76 76),Z1343,Z1343⟩,⟨Z2171,(R Z5839 u112 112),Z2171,Z2171⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z732 15),Z4211,(R Z7550 u88 88),(R u15 Z732 15)⟩,⟨(R u94 Z1542 94),Z5058,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2354,Z6064,Z2354,Z2354⟩,⟨Z3224,(R Z6881 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R Z7034 u116 116),(R u65 Z116 65)⟩,⟨Z977,Z4704,(R Z7849 u116 116),Z977⟩,⟨Z1913,(R Z5294 u112 112),Z1913,Z1913⟩,⟨(R u113 Z2632 113),(R Z6354 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R (R Z7212 u88 88) u116 116),(R u79 Z340 79)⟩,⟨Z1181,(R Z4868 u102 102),Z1181,Z1181⟩,⟨(R u36 Z2048 36),(R Z5698 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2885,Z6604,Z2885,Z2885⟩⟩,⟨⟨Z577,Z4032,Z7425,Z577⟩,⟨Z1389,(R Z4989 u76 76),Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z5864 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3087 44),Z6763,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4356 u112 112),Z7591,(R u79 Z754 79)⟩,⟨Z1631,Z5125,Z1631,Z1631⟩,⟨Z2370,Z6106,Z2370,Z2370⟩,⟨(R u127 Z3254 127),Z6908,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z179,Z3582,(R Z7087 u88 88),Z179⟩,⟨Z1004,(R Z4740 u76 76),Z1004,Z1004⟩,⟨Z1936,Z5432,Z1936,Z1936⟩,⟨(R u113 Z2727 113),(R Z6395 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z390,Z3830,Z7249,Z390⟩,⟨Z1202,(R Z4898 u112 112),Z1202,Z1202⟩,⟨Z2113,(R Z5743 u112 112),Z2113,Z2113⟩,⟨(R u113 Z2943 113),Z6658,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4080 u76 76),(R Z7487 u116 116),(R u79 Z647 79)⟩,⟨(R Z1420 u26 26),(R (R Z5021 u76 76) u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 Z2255 44),Z5970,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3152 127),(R Z6793 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4478 u102 102),Z7622,(R u79 Z792 79)⟩,⟨Z1737,Z5181,Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6162,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z6939,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3295 127),(R Z6946 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4504,Z7632,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u100 100),(R Z5188 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2478,Z6182,Z2478,Z2478⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3595,(R Z7094 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1020 u116 116),(R Z4748 u76 76),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1941,(R Z5450 u112 112),Z1941,Z1941⟩,⟨(R u113 Z2739 113),Z6411,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z401,Z3848,Z7258,Z401⟩,⟨(R Z1259 u26 26),Z4903,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2128,Z5750,Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z6670,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4096 u76 76),(R Z7499 u88 88),(R u79 Z659 79)⟩,⟨Z1427,(R (R Z5026 u76 76) u102 102),Z1427,Z1427⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5992,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6802 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3393,Z6973,(R u65 Z34 65)⟩,⟨Z925,(R (R Z4606 u102 102) u112 112),(R Z7738 u116 116),Z925⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5245,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2535 113),Z6227,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3661,Z7156,(R u22 Z255 22)⟩,⟨Z1075,(R Z4775 u102 102),Z1075,Z1075⟩,⟨Z2013,Z5492,Z2013,Z2013⟩,⟨(R (R Z2804 u86 86) u102 102),Z6490,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7295,(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4925 u76 76),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 Z2150 44),(R (R Z5813 u102 102) u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3001 90),Z6722,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z712,(R Z4154 u102 102),(R Z7532 u88 88),Z712⟩,⟨(R u94 Z1482 94),(R Z5045 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨(R u94 Z3212 94),Z6846,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7008,(R u65 Z66 65)⟩,⟨Z965,(R Z4660 u112 112),Z7780,Z965⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5277 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2572 113),Z6310,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3735,Z7195,(R u15 Z308 15)⟩,⟨Z1141,Z4841,Z1141,Z1141⟩,⟨(R u36 Z2037 36),Z5605,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2859,Z6571,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z505 90),Z4002,(R Z7399 u88 88),(R u90 Z505 90)⟩,⟨Z1364,(R Z4961 u76 76),Z1364,Z1364⟩,⟨(R Z2185 u108 108),(R Z5849 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3050 127),Z6749,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4318,(R (R Z7561 u88 88) u116 116),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5068,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2359,Z6078,Z2359,Z2359⟩,⟨(R u63 Z3238 63),(R Z6887 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,Z7041,(R u65 Z128 65)⟩,⟨Z982,(R Z4716 u112 112),Z982,Z982⟩,⟨Z1925,Z5301,Z1925,Z1925⟩,⟨(R Z2645 u116 116),(R Z6371 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z353,Z3764,Z7219,Z353⟩,⟨Z1187,(R Z4875 u102 102),Z1187,Z1187⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5717 u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6622,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z586,Z4042,Z7446,Z586⟩,⟨Z1399,(R Z4999 u76 76),Z1399,Z1399⟩,⟨(R u44 Z2243 44),(R Z5871 u112 112),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6776 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z760 15),Z4422,Z7601,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2393,Z6122,Z2393,Z2393⟩,⟨(R u127 Z3261 127),Z6915,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z6951 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4532,(R Z7649 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1772 36),Z5211,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2518 49),Z6198,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,Z7100,(R u1 Z213 1)⟩,⟨(R u22 Z1025 22),Z4753,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1948,(R Z5460 u112 112),Z1948,Z1948⟩,⟨Z2753,Z6435,Z2753,Z2753⟩⟩,⟨⟨(R Z405 u88 88),Z3864,Z7274,(R Z405 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4909 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2135,(R Z5797 u102 102),Z2135,Z2135⟩,⟨Z2965,Z6695,Z2965,Z2965⟩⟩,⟨⟨Z689,(R (R Z4106 u76 76) u112 112),(R Z7508 u88 88),Z689⟩,⟨(R u90 Z1435 90),(R (R Z5032 u76 76) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3177,Z6809,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z6980,(R u1 Z38 1)⟩,⟨Z939,(R Z4616 u102 102),Z7746,Z939⟩,⟨(R u36 Z1824 36),Z5255,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2540 113),(R Z6238 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3675,Z7172,(R u22 Z263 22)⟩,⟨(R u22 Z1082 22),Z4781,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2024,Z5501,Z2024,Z2024⟩,⟨(R u63 Z2815 63),Z6539,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z3903,(R Z7311 u88 88),Z455⟩,⟨(R u90 Z1330 90),(R Z4931 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2154,(R Z5824 u112 112),Z2154,Z2154⟩,⟨Z3005,Z6729,Z3005,Z3005⟩⟩,⟨⟨(R u94 Z716 94),Z4182,(R Z7539 u88 88),(R u94 Z716 94)⟩,⟨(R u94 Z1529 94),(R Z5050 u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2347,Z6043,Z2347,Z2347⟩,⟨Z3217,Z6854,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,Z7015,(R u65 Z71 65)⟩,⟨Z970,Z4682,(R Z7794 u116 116),Z970⟩,⟨Z1873,(R Z5282 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2576 113),Z6323,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3741,(R Z7202 u88 88),(R u15 Z317 15)⟩,⟨Z1167,Z4851,Z1167,Z1167⟩,⟨(R u36 Z2041 36),(R Z5647 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2875,Z6588,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z531 15),(R Z4014 u102 102),(R Z7407 u88 88),(R u15 Z531 15)⟩,⟨Z1375,(R Z4965 u76 76),Z1375,Z1375⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6754,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4338,(R (R Z7565 u88 88) u116 116),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5072,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2363,(R Z6092 u116 116),Z2363,Z2363⟩,⟨(R u63 Z3247 63),Z6899,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z146,Z3553,Z7051,Z146⟩,⟨Z986,Z4728,Z986,Z986⟩,⟨Z1929,Z5306,Z1929,Z1929⟩,⟨(R u36 Z2666 36),(R Z6375 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z376,Z3774,Z7228,Z376⟩,⟨(R u22 Z1193 22),Z4882,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5728 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2912,Z6630,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z621 15),(R Z4054 u76 76),(R Z7458 u116 116),(R u15 Z621 15)⟩,⟨Z1403,(R Z5005 u76 76),Z1403,Z1403⟩,⟨(R u44 Z2248 44),Z5954,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6781,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4454 u112 112),Z7606,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6142,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R Z6929 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R (R Z6956 u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R u22 Z877 22),Z4544,Z7660,(R u22 Z877 22)⟩,⟨Z1791,(R Z5218 u112 112),Z1791,Z1791⟩,⟨(R u113 Z2527 113),Z6207,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,Z7128,(R u65 Z227 65)⟩,⟨Z1049,(R Z4764 u112 112),Z1049,Z1049⟩,⟨Z1998,(R Z5473 u102 102),Z1998,Z1998⟩,⟨(R u22 Z2769 22),Z6455,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7280 u116 116),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4915 u76 76),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2140 44),(R Z5802 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),(R Z6707 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4114 u76 76),(R Z7522 u88 88),(R Z696 u30 30)⟩,⟨Z1464,(R Z5036 u76 76),Z1464,Z1464⟩,⟨Z2317,Z6015,Z2317,Z2317⟩,⟨Z3198,Z6816,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z6994,(R u1 Z42 1)⟩,⟨Z949,(R Z4634 u112 112),Z7758,Z949⟩,⟨(R u36 Z1828 36),Z5260,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2544 49),(R Z6282 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z284,Z3688,Z7181,Z284⟩,⟨(R u22 Z1089 22),(R Z4804 u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2029,Z5506,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6555,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3971,(R Z7340 u116 116),(R Z480 u26 26)⟩,⟨(R u90 Z1334 90),(R Z4936 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2168,(R Z5832 u112 112),Z2168,Z2168⟩,⟨(R u90 Z3009 90),(R Z6734 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z728 15),Z4206,(R Z7546 u88 88),(R u15 Z728 15)⟩,⟨(R u94 Z1536 94),(R Z5054 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2351,Z6054,Z2351,Z2351⟩,⟨(R u94 Z3221 94),(R Z6878 u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7021,(R u1 Z92 1)⟩,⟨Z974,(R Z4696 u112 112),Z7817,Z974⟩,⟨Z1894,Z5289,Z1894,Z1894⟩,⟨(R u49 Z2597 49),Z6346,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3747,(R Z7207 u88 88),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),Z4856,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2045,Z5661,Z2045,Z2045⟩,⟨Z2882,Z6595,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z556 79),Z4024,Z7411,(R u79 Z556 79)⟩,⟨Z1382,(R Z4984 u76 76),Z1382,Z1382⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z750 79),Z4350,Z7588,(R u79 Z750 79)⟩,⟨(R Z1628 u30 30),Z5099,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2367,Z6098,Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R Z6903 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3574,(R Z7083 u88 88),(R u36 Z161 36)⟩,⟨Z990,(R Z4736 u76 76),Z990,Z990⟩,⟨Z1933,Z5310,Z1933,Z1933⟩,⟨(R u49 Z2706 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z380,Z3826,Z7236,Z380⟩,⟨(R u22 Z1197 22),Z4892,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2108,Z5735,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6644 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4074 u76 76),Z7472,(R u15 Z634 15)⟩,⟨Z1413,(R Z5009 u76 76),Z1413,Z1413⟩,⟨(R u44 Z2252 44),Z5962,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),(R Z6790 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4464,Z7612,(R u15 Z768 15)⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z6934,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3327,Z6962,(R u65 Z29 65)⟩,⟨(R Z913 u86 86),(R Z4592 u102 102),Z7683,(R Z913 u86 86)⟩,⟨(R Z1814 u100 100),Z5236,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2531 113),Z6219,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,Z7136,(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z4769,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,(R Z5484 u112 112),Z2004,Z2004⟩,⟨(R Z2800 u102 102),Z6479,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7291 u116 116),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4919 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2146,(R Z5809 u102 102),Z2146,Z2146⟩,⟨Z2994,Z6716,Z2994,Z2994⟩⟩,⟨⟨Z706,Z4122,(R (R Z7528 u88 88) u116 116),Z706⟩,⟨(R Z1471 u30 30),(R Z5041 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2327,(R Z6020 u116 116),Z2327,Z2327⟩,⟨(R Z3202 u30 30),Z6827,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z7000,(R u65 Z62 65)⟩,⟨Z953,Z4644,(R Z7766 u116 116),Z953⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5264 u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2548 49),Z6298,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3704,Z7189,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4827,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2033,Z5596,Z2033,Z2033⟩,⟨(R u127 Z2849 127),Z6562,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3980,Z7381,(R Z485 u26 26)⟩,⟨Z1344,(R (R Z4957 u76 76) u102 102),Z1344,Z1344⟩,⟨Z2179,Z5841,Z2179,Z2179⟩,⟨(R u63 Z3025 63),(R Z6745 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4238 u112 112),(R Z7551 u88 88),(R u15 Z735 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5061,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2355,Z6066,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z6882 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R Z7035 u116 116),(R u65 Z117 65)⟩,⟨Z978,Z4706,(R Z7852 u116 116),Z978⟩,⟨(R Z1918 u102 102),Z5295,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6362 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R Z7213 u88 88),(R u79 Z341 79)⟩,⟨(R u22 Z1183 22),(R Z4871 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u36 Z2049 36),Z5699,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2888,Z6606,Z2888,Z2888⟩⟩,⟨⟨Z579,(R Z4034 u112 112),Z7427,Z579⟩,⟨Z1390,(R Z4991 u76 76),Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R Z5865 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3091 44),Z6764,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z755 79),Z4358,(R Z7594 u116 116),(R u79 Z755 79)⟩,⟨(R u94 Z1644 94),Z5137,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2371,Z6110,Z2371,Z2371⟩,⟨(R u127 Z3257 127),Z6909,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3585,(R Z7088 u88 88),(R Z188 u76 76)⟩,⟨Z1010,(R (R Z4742 u76 76) u102 102),Z1010,Z1010⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨(R u113 Z2731 113),(R Z6398 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z392,Z3831,Z7250,Z392⟩,⟨Z1207,(R Z4899 u112 112),Z1207,Z1207⟩,⟨Z2115,Z5745,Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R Z6662 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4086 u76 76) u102 102),(R Z7489 u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1421 90),(R (R Z5022 u76 76) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5974 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3153 127),(R Z6794 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4482,(R Z7627 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1758,(R Z5183 u112 112),Z1758,Z1758⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6166,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z6942,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3297 127),(R Z6947 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4506,Z7643,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5189 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2509 49),Z6194,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3596,Z7097,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4749 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1942,Z5452,Z1942,Z1942⟩,⟨(R u113 Z2744 113),Z6418,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3849,(R Z7262 u116 116),(R Z402 u88 88)⟩,⟨(R Z1260 u26 26),(R Z4904 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2131,(R (R Z5792 u102 102) u112 112),Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4098 u76 76),(R Z7502 u88 88),(R u79 Z660 79)⟩,⟨Z1429,(R (R Z5027 u76 76) u102 102),Z1429,Z1429⟩,⟨(R u44 Z2261 44),Z5994,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z6974,Z35⟩,⟨Z926,(R (R Z4608 u102 102) u112 112),Z7739,Z926⟩,⟨(R u36 Z1821 36),Z5247,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2536 113),Z6230,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z256,Z3666,Z7162,Z256⟩,⟨(R u22 Z1077 22),Z4776,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2015,Z5494,Z2015,Z2015⟩,⟨(R (R Z2805 u86 86) u102 102),Z6534,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7305,(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4926 u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 Z2151 44),(R Z5814 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3002,Z6723,Z3002,Z3002⟩⟩,⟨⟨(R u94 Z713 94),(R Z4156 u102 102),(R Z7535 u88 88),(R u94 Z713 94)⟩,⟨Z1493,(R Z5046 u76 76),Z1493,Z1493⟩,⟨Z2343,Z6034,Z2343,Z2343⟩,⟨(R u94 Z3213 94),Z6848,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z7009,(R u65 Z67 65)⟩,⟨Z966,Z4668,(R Z7784 u116 116),Z966⟩,⟨(R u36 Z1837 36),(R Z5279 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2573 113),Z6312,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3737,(R Z7199 u116 116),(R u15 Z309 15)⟩,⟨Z1150,(R Z4845 u112 112),Z1150,Z1150⟩,⟨Z2038,Z5606,Z2038,Z2038⟩,⟨Z2860,Z6572,Z2860,Z2860⟩⟩,⟨⟨(R Z507 u76 76),Z4004,(R Z7401 u88 88),(R Z507 u76 76)⟩,⟨Z1366,(R (R Z4962 u76 76) u112 112),Z1366,Z1366⟩,⟨(R Z2186 u108 108),Z5850,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6750 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4322,(R Z7562 u88 88),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5069 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2360,Z6087,Z2360,Z2360⟩,⟨(R u63 Z3239 63),Z6889,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3539,Z7043,(R u65 Z129 65)⟩,⟨Z983,(R Z4718 u112 112),Z983,Z983⟩,⟨Z1926,Z5302,Z1926,Z1926⟩,⟨Z2656,(R Z6372 u88 88),Z2656,Z2656⟩⟩,⟨⟨Z365,Z3765,Z7220,Z365⟩,⟨Z1188,(R Z4879 u112 112),Z1188,Z1188⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5721 u102 102) u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2909 u88 88),Z6623,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z618,Z4044,(R Z7450 u116 116),Z618⟩,⟨Z1400,(R Z5000 u76 76),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5872,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3119 u116 116),Z6777,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z761 15),Z4426,Z7603,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6130,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),Z6916,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R Z6952 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4538 u112 112),Z7650,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1773 36),(R Z5213 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2524 49),Z6199,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z7101,(R u65 Z221 65)⟩,⟨(R u22 Z1027 22),Z4757,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1950,Z5461,Z1950,Z1950⟩,⟨(R u22 Z2762 22),(R Z6438 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z406,Z3866,(R Z7275 u116 116),Z406⟩,⟨(R u90 Z1268 90),(R Z4910 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2136,(R (R Z5798 u102 102) u112 112),Z2136,Z2136⟩,⟨Z2977,(R Z6703 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4108 u76 76) u112 112),(R (R Z7509 u88 88) u116 116),(R Z692 u30 30)⟩,⟨Z1438,(R Z5033 u76 76),Z1438,Z1438⟩,⟨Z2300,Z6003,Z2300,Z2300⟩,⟨Z3182,Z6810,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z6981,(R u1 Z39 1)⟩,⟨Z940,(R Z4618 u102 102),Z7747,Z940⟩,⟨(R u36 Z1825 36),Z5256,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2541,Z6242,Z2541,Z2541⟩⟩,⟨⟨(R u22 Z264 22),Z3682,Z7173,(R u22 Z264 22)⟩,⟨(R u22 Z1083 22),Z4782,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2025,(R Z5503 u112 112),Z2025,Z2025⟩,⟨(R u63 Z2826 63),Z6540,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3927,(R Z7313 u88 88),Z459⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4933 u76 76) u112 112),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2155,Z5825,Z2155,Z2155⟩,⟨(R u90 Z3006 90),Z6730,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u94 Z717 94),Z4184,(R Z7542 u88 88),(R u94 Z717 94)⟩,⟨(R u94 Z1530 94),(R (R Z5051 u76 76) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2348,(R Z6046 u88 88),Z2348,Z2348⟩,⟨(R u94 Z3218 94),Z6862,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z7018,Z87⟩,⟨Z971,Z4686,Z7796,Z971⟩,⟨Z1880,(R Z5283 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2577 113),(R Z6338 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3742,(R Z7203 u88 88),(R u15 Z318 15)⟩,⟨Z1168,Z4852,Z1168,Z1168⟩,⟨(R u36 Z2042 36),(R Z5648 u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2878,(R Z6590 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z550 79),(R Z4016 u102 102),(R (R Z7408 u88 88) u116 116),(R u79 Z550 79)⟩,⟨Z1376,(R Z4979 u76 76),Z1376,Z1376⟩,⟨(R u44 Z2191 44),(R Z5857 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),Z6755,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4342,(R Z7566 u88 88),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5091,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2364,Z6093,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z6900,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z158,Z3555,Z7052,Z158⟩,⟨Z987,Z4732,Z987,Z987⟩,⟨Z1930,(R Z5307 u112 112),Z1930,Z1930⟩,⟨(R u36 Z2667 36),(R Z6378 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z377,Z3794,Z7229,Z377⟩,⟨(R u22 Z1194 22),(R Z4885 u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2083,Z5729,Z2083,Z2083⟩,⟨(R u49 Z2914 49),Z6631,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4062 u76 76),Z7459,(R u15 Z622 15)⟩,⟨Z1404,(R Z5006 u76 76),Z1404,Z1404⟩,⟨(R u44 Z2249 44),Z5956,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6783,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4456 u112 112),Z7608,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5168 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2399 u102 102),Z6143,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3267 63),Z6930,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R Z6957 u88 88),(R u65 Z26 65)⟩,⟨(R Z888 u26 26),Z4546,Z7665,(R Z888 u26 26)⟩,⟨Z1808,Z5219,Z1808,Z1808⟩,⟨(R u113 Z2528 113),Z6210,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,Z7131,(R u65 Z232 65)⟩,⟨Z1063,Z4765,Z1063,Z1063⟩,⟨Z1999,(R (R Z5477 u102 102) u112 112),Z1999,Z1999⟩,⟨(R u22 Z2773 22),Z6462,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R Z7287 u116 116),(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),(R Z4916 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2142,(R (R Z5803 u102 102) u112 112),Z2142,Z2142⟩,⟨(R Z2990 u26 26),Z6712,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4116 u76 76),(R Z7523 u88 88),(R Z697 u30 30)⟩,⟨Z1465,(R (R Z5038 u76 76) u112 112),Z1465,Z1465⟩,⟨Z2318,Z6016,Z2318,Z2318⟩,⟨(R Z3199 u30 30),Z6817,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z6997,(R u1 Z43 1)⟩,⟨Z950,(R Z4636 u112 112),(R Z7763 u116 116),Z950⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5261,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2545 49),Z6286,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3697,(R Z7185 u116 116),(R Z294 u86 86)⟩,⟨(R u22 Z1092 22),(R Z4809 u112 112),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2030,Z5508,Z2030,Z2030⟩,⟨(R u127 Z2841 127),(R Z6558 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z3974 u76 76),Z7341,(R Z482 u26 26)⟩,⟨(R u90 Z1338 90),(R Z4953 u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2169,(R Z5833 u112 112),Z2169,Z2169⟩,⟨(R u90 Z3010 90),Z6735,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z730 15),Z4209,(R Z7548 u88 88),(R u15 Z730 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5055 u76 76),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2352,Z6062,Z2352,Z2352⟩,⟨(R u94 Z3222 94),Z6879,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R Z7031 u116 116),(R u1 Z104 1)⟩,⟨Z975,Z4698,Z7832,Z975⟩,⟨Z1896,Z5290,Z1896,Z1896⟩,⟨(R u49 Z2598 49),(R Z6350 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,(R Z7208 u88 88),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z4857,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2046,(R Z5678 u102 102),Z2046,Z2046⟩,⟨Z2883,Z6600,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z557 79),Z4026,Z7413,(R u79 Z557 79)⟩,⟨Z1387,(R (R Z4987 u76 76) u112 112),Z1387,Z1387⟩,⟨Z2231,Z5862,Z2231,Z2231⟩,⟨(R u44 Z3085 44),(R Z6761 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4354 u112 112),Z7589,(R u79 Z751 79)⟩,⟨(R Z1629 u30 30),Z5100,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2368,Z6102,Z2368,Z2368⟩,⟨(R u127 Z3252 127),Z6905,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z162,Z3575,(R Z7085 u88 88),Z162⟩,⟨Z998,(R Z4738 u76 76),Z998,Z998⟩,⟨Z1934,Z5311,Z1934,Z1934⟩,⟨(R u49 Z2707 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z383,Z3827,Z7237,Z383⟩,⟨(R u22 Z1198 22),(R Z4894 u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2110,Z5736,Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z6647,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4076 u76 76),Z7484,(R u79 Z645 79)⟩,⟨Z1414,(R Z5010 u76 76),Z1414,Z1414⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5963,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3140 63),Z6791,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4466,Z7614,(R u79 Z786 79)⟩,⟨(R u36 Z1723 36),Z5178,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z6936,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3352,(R Z6968 u116 116),(R u65 Z30 65)⟩,⟨Z917,(R Z4593 u102 102),(R Z7685 u116 116),Z917⟩,⟨(R Z1815 u100 100),Z5240,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6222 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R Z7142 u116 116),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z4771,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2007,Z5485,Z2007,Z2007⟩,⟨(R Z2801 u86 86),(R Z6482 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7292,(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4920 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u44 Z2147 44),(R Z5810 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2995 90),(R Z6717 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u94 Z707 94),Z4130,(R Z7529 u88 88),(R u94 Z707 94)⟩,⟨(R u94 Z1478 94),(R Z5042 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2329,Z6023,Z2329,Z2329⟩,⟨(R Z3203 u30 30),Z6839,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z7002,(R u65 Z63 65)⟩,⟨Z960,Z4646,(R Z7767 u116 116),Z960⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5265,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2549 49),Z6299,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3706,Z7190,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4834 u112 112),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2034,(R Z5599 u102 102),Z2034,Z2034⟩,⟨(R u127 Z2850 127),Z6563,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3982,(R Z7385 u116 116),(R u90 Z491 90)⟩,⟨Z1349,(R Z4958 u76 76),Z1349,Z1349⟩,⟨Z2180,(R Z5843 u112 112),Z2180,Z2180⟩,⟨(R u63 Z3037 63),Z6746,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4242,(R (R Z7554 u88 88) u116 116),(R u15 Z738 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5062,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2356,Z6068,Z2356,Z2356⟩,⟨(R u63 Z3234 63),Z6883,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,Z7036,(R u65 Z118 65)⟩,⟨Z979,(R Z4710 u112 112),Z979,Z979⟩,⟨(R Z1919 u102 102),Z5297,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),(R Z6363 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R Z7214 u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1184 22),(R (R Z4872 u102 102) u112 112),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2050,(R Z5702 u112 112),Z2050,Z2050⟩,⟨Z2899,Z6615,Z2899,Z2899⟩⟩,⟨⟨(R u44 Z580 44),(R Z4036 u112 112),(R Z7431 u116 116),(R u44 Z580 44)⟩,⟨Z1392,(R (R Z4993 u76 76) u102 102),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z5868,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R Z6765 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z757 79),Z4362,Z7596,(R u79 Z757 79)⟩,⟨(R u94 Z1645 94),(R Z5144 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2380,(R Z6114 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z6910,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3589,(R Z7091 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1017 u88 88),(R Z4744 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1938,(R Z5439 u112 112),Z1938,Z1938⟩,⟨(R u113 Z2732 113),(R Z6399 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z394,Z3832,(R Z7254 u116 116),Z394⟩,⟨Z1235,(R Z4900 u112 112),Z1235,Z1235⟩,⟨Z2116,(R Z5747 u112 112),Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R Z6663 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4088 u76 76) u102 102),(R Z7491 u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1422 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5975 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3154 127),(R Z6796 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z811,(R Z4498 u112 112),Z7629,Z811⟩,⟨(R (R Z1759 u100 100) u102 102),Z5185,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6170,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6943 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33357 ok33357)
