import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s40743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7231862348601457147924) (lf 57349)) (node (lf 1351717) (lf 1008905282241593360) (lf 945866977925791818) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 7379517383576880857140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194319) (lf 1004410480452206634) (lf 16175194319) (lf 16175194319))) (node (node (lf 40134926016521) (lf 117660831105048) (lf 9002983966861419020308) (lf 40134926016521)) (node (lf 1466419) (lf 123156979630104) (lf 1466419) (lf 1466419)) (node (lf 7852499033) (lf 8043699252721969889338) (lf 7852499033) (lf 7852499033)) (node (lf 9150697582724241866934) (lf 111057922941002) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44531361882121) (lf 1135014320159031342) (lf 1098968476817391652) (lf 44531361882121)) (node (lf 11585104751532957843482) (lf 963856087935942684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407855819) (lf 9150666037728258162766) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 8117306057544056471560) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 1117005968225271886) (lf 891820483057057848) (lf 6107144219)) (node (lf 44535120453701) (lf 900819985864507432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 122604942622732) (lf 1925283) (lf 1925283)) (node (lf 3277113) (lf 738667308461096972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3187075) (lf 765693304271880212) (lf 1204363)) (node (lf 127005875364007) (lf 9150503874056812068880) (lf 120953527566416) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 8855355988668131672116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 972875382422962226) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 927848736091652124) (lf 7305676355290286866468) (lf 1138699)) (node (lf 31339638579237) (lf 900822184887795736) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 7896134315027861192776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 1004421478253002834) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 918841538581725238) (lf 891803991053746214) (lf 10403094675)) (node (lf 2072757) (lf 7527109337371195686940) (lf 2072757) (lf 2072757)) (node (lf 8389369933) (lf 1117024664016584816) (lf 8389369933) (lf 8389369933)) (node (lf 3358995) (lf 765686710691774472) (lf 3358995) (lf 3358995))) (node (node (lf 51129237020685) (lf 136354475827320) (lf 7248412728) (lf 51129237020685)) (node (lf 14564270277) (lf 918844280247222312) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 909808494965243924) (lf 16443547813) (lf 16443547813)) (node (lf 3260743) (lf 765688906225369100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 15033720899) (lf 909808493555810324) (lf 9463472261)) (node (lf 837765199679471754) (lf 9150666003643397701648) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418185) (lf 1117015864970772532) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389599349) (lf 1004411581708681284) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946296333) (lf 109962102112296) (lf 909817289648832548) (lf 1946296333)) (node (lf 16443154581) (lf 981896874993221656) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 9150666034429723279432) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619420) (lf 1098999263142862940) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 99516339626117) (lf 1116999922454822970) (lf 990885382684344362) (lf 99516339626117)) (node (lf 1613893) (lf 1008919576698273820) (lf 1613893) (lf 1613893)) (node (lf 1008927827197264028) (lf 74773166686216) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440927) (lf 8117450172732132589576) (lf 3440927) (lf 3440927))) (node (node (lf 14832345229) (lf 123154966183952) (lf 891820485607211076) (lf 14832345229)) (node (lf 129207314784459) (lf 1080977167783411752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16711999689) (lf 1004396186398179364) (lf 16711999689) (lf 16711999689)) (node (lf 3211601) (lf 76973062160396) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 1135014318145765392) (lf 7748524305053594992660) (lf 10134560903)) (node (lf 11745452199) (lf 95660598951960) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 1008918478931460150) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 945864779774967878) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 918820095555379332) (lf 138551552344104) (lf 7969885242734605287460) (lf 918820095555379332)) (node (lf 31339772813353) (lf 1080983764853276696) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687688) (lf 1080987069562355788) (lf 123159866687688) (lf 123159866687688)) (node (lf 974959) (lf 666607515399782408) (lf 974959) (lf 974959))) (node (node (lf 963870385950048390) (lf 963882483530252364) (lf 97861904039986) (lf 963870385950048390)) (node (lf 98531217785703672605851654) (lf 918829986595848232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1004396184787566604) (lf 843877) (lf 843877)) (node (lf 3522857) (lf 9002956938666584981512) (lf 3522857) (lf 3522857))) (node (node (lf 1826971) (lf 837748699420753936) (lf 9002956971651933814852) (lf 1826971)) (node (lf 51132458688581) (lf 1135039055815114792) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 990882084351082532) (lf 16846250187) (lf 16846250187)) (node (lf 3490135) (lf 9002920912068589207564) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 7969732111551181389844) (lf 155655)) (node (lf 125356406513826) (lf 1008908580776525840) (lf 8117513259410799607882) (lf 125356406513826)) (node (lf 121509793800333) (lf 1008908583192444980) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 990885382885965866) (lf 16040911055) (lf 16040911055))) (node (node (lf 79791760605864921497911300) (lf 131954482479128) (lf 6272640672762163413028) (lf 79791760605864921497911300)) (node (lf 92487031319405306755432466) (lf 963869282075574296) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852466197) (lf 8043744288718243676218) (lf 7852466197) (lf 7852466197)) (node (lf 13872528070710259515448) (lf 115455096930384) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389081661512728584) (lf 918833290969448500) (lf 9002812839971183280166) (lf 10035389081661512728584)) (node (lf 12550758555) (lf 1134992876326158364) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 747672308692598792) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 123159664943190) (lf 972885277557686328) (lf 6107389979)) (node (lf 44535120453641) (lf 123157516566568) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 1004392886789505044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473723) (lf 7748371178268217606156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3416479) (lf 765693307761541140) (lf 1597587)) (node (lf 1035927981061849222) (lf 9150512881256066826256) (lf 9002984000946279481426) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 8855364995867386429492) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 107758515421240) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 123158389817372) (lf 8117333094534983532580) (lf 9597722763)) (node (lf 64324987412517) (lf 1080966172666970136) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 9150512912042392404040) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 122609640243282) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 123158390030390) (lf 1098969576328790054) (lf 14161207443)) (node (lf 516155) (lf 8043681221830785957916) (lf 516155) (lf 516155)) (node (lf 12839492372788972978204) (lf 630578720997998600) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3408153) (lf 891787497708126216) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875817996) (lf 1135039058432458864) (lf 115455969345592) (lf 10478164982626875817996)) (node (lf 972888033719779464) (lf 123158724673576) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13208400242012120989734) (lf 122605479264276) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162443) (lf 7969759128750899150860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 107212047712272) (lf 990873288056438804) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 810733698323546136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540220488) (lf 9298276004821570879540) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8389566565) (lf 945863680263340100) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321394720907) (lf 113260637044776) (lf 990882084149461028) (lf 86321394720907)) (node (lf 31339772796967) (lf 1135019264605519896) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 8043708269816829296716) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067245789) (lf 5460866824533992112136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 98966046916740) (lf 927851487487967304) (lf 7969876238833885413418) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 8855401011470265925660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232406172) (lf 972852292678778888) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3178789) (lf 7748524298456525225992) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 702640709391581200) (lf 7969903274725300846660) (lf 270351)) (node (lf 120410416439435) (lf 123159664312360) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081609) (lf 1004410480049553444) (lf 16712081609) (lf 16712081609)) (node (lf 3195219) (lf 7748515293456293724172) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 95668450738200) (lf 8117477200926966628372) (lf 13355835527)) (node (lf 16040452263) (lf 109955994943512) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1008919578443104310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 990900776048754758) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 900827139535339566) (lf 945846087204864036) (lf 5301985295)) (node (lf 66524279136297) (lf 136354475212824) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354476007624) (lf 9298239989218691383372) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056439) (lf 7748299118475156291592) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846101) (lf 123158994116684) (lf 882803388868755506) (lf 48932092846101)) (node (lf 127007486189767) (lf 1116988373152940072) (lf 127007486189767) (lf 127007486189767)) (node (lf 106994141370981130044981282) (lf 891789698409218060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 1098953083654602760) (lf 3506477) (lf 3506477))) (node (node (lf 122056126677134) (lf 963849490866176016) (lf 990899677409542212) (lf 122056126677134)) (node (lf 51132458688525) (lf 7379517380278345973806) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194667) (lf 1098968476817285156) (lf 7584194667) (lf 7584194667)) (node (lf 3440987) (lf 76973062357004) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 747678905762365460) (lf 1138821)) (node (lf 1368103) (lf 8043681215233716191248) (lf 990902975944425546) (lf 1368103)) (node (lf 120960038027404) (lf 8043681235024925491252) (lf 120960038027404) (lf 120960038027404)) (node (lf 1974385) (lf 1098971775352168490) (lf 1974385) (lf 1974385))) (node (node (lf 110510650499207) (lf 107212853018652) (lf 747687703466000420) (lf 110510650499207)) (node (lf 133603213615283) (lf 1116991671687872536) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852302357) (lf 1135030263882940474) (lf 7852302357) (lf 7852302357)) (node (lf 13872528070710125068344) (lf 120952655151184) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 9731940489) (lf 123157382332451) (lf 990883183661088806) (lf 9731940489)) (node (lf 1126002723126591642) (lf 7527082315773431414812) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 1117015867252473942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 8117315064743311228936) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 123159933378650) (lf 108857020432440) (lf 14698127515)) (node (lf 48933166948361) (lf 900822184887795752) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1004396185324437524) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 9002749775282748817420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 7305712375291212873748) (lf 1409359877)) (node (lf 31338833174537) (lf 8855401004873196158992) (lf 1098997064119713880) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 8855401024664405458996) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 115455096930360) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 95668450738216) (lf 7231925407792333471780) (lf 11476787339)) (node (lf 64325255864341) (lf 963880277192015896) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 9150548940839411433544) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 990910671653404760) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 9003001991155533185062) (lf 7748434236364146507923)) (node (lf 565315) (lf 7600977378459460927516) (lf 565315) (lf 565315)) (node (lf 139103053766861) (lf 738665112055087112) (lf 139103053766861) (lf 139103053766861)) (node (lf 3375389) (lf 990866690986672136) (lf 3375389) (lf 3375389))) (node (node (lf 10537361557) (lf 79167521751056) (lf 1098997064119550008) (lf 10537361557)) (node (lf 99740291233317385855918146) (lf 927853678659469352) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892519) (lf 1004421474092253204) (lf 1892519) (lf 1892519)) (node (lf 3342667) (lf 801717703244398604) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 918823943845543952) (lf 7453367392674450538516) (lf 13221666949)) (node (lf 7315169293) (lf 918820090991050776) (lf 7315169293) (lf 7315169293)) (node (lf 12396716465226405969936) (lf 7600959378354602573878) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 136905641320629) (lf 990899676537126980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112709673787525) (lf 119859854393384) (lf 7453367401470543560740) (lf 112709673787525)) (node (lf 100617327796375) (lf 1117005965339246616) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 9298086866831360507980) (lf 5973286937) (lf 5973286937)) (node (lf 139105000128732) (lf 7231754255613330292744) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3691192343) (lf 123158725681224) (lf 972870983906623530) (lf 3691192343)) (node (lf 918844288368394372) (lf 9150566931048665137180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778319) (lf 74774039224328) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 7969903241739952013320) (lf 3326245) (lf 3326245))) (node (node (lf 778267) (lf 7895909104260166680592) (lf 945863679390908484) (lf 778267)) (node (lf 8634004080183119200394) (lf 123159932780584) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136354878750920) (lf 1004413778584485924) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375445) (lf 9002893890470824935436) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963800) (lf 990873288056635412) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 119852807553048) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973368853) (lf 1117015865104990262) (lf 5973368853) (lf 5973368853)) (node (lf 16712130791) (lf 1099000917913403462) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 981880387217866798) (lf 8117513238520078680100) (lf 13892722831)) (node (lf 66524279119897) (lf 1135043453861691416) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 9002677715489687502856) (lf 2023647) (lf 2023647))) (node (node (lf 84628054144109948558278664) (lf 1117004870861127756) (lf 9002902918560800620594) (lf 84628054144109948558278664)) (node (lf 127008023109831) (lf 900818886352863272) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 76972189941772) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 7231790286609372577804) (lf 3162419) (lf 3162419))) (node (node (lf 1335331) (lf 1116971880478474256) (lf 945864778902536262) (lf 1335331)) (node (lf 44535388872717) (lf 8855337970971087274030) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 91265841102886) (lf 8389501005) (lf 8389501005)) (node (lf 3178845) (lf 972854492574449676) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 7969741118750436147220) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9298059812248247402512) (lf 1098993765584617552) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 9298059832039456702516) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 1004410480989077554) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 900799099506311300) (lf 878301993364799516) (lf 9002758795676143108132) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 123157516566552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1008918480139419720) (lf 1761367) (lf 1761367)) (node (lf 16712114393) (lf 134148203872319) (lf 16712114393) (lf 16712114393))) (node (node (lf 5570207763) (lf 1080971125033140276) (lf 7748515307749944885286) (lf 5570207763)) (node (lf 12550840477) (lf 8855247889082935050268) (lf 12550840477) (lf 12550840477)) (node (lf 6241869853) (lf 1080987070501879898) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 7231889363602151653384) (lf 3440913) (lf 3440913))) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 972888576092618808) (lf 14698111115)) (node (lf 13490512069) (lf 123157785034792) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 882786897200971796) (lf 2007269) (lf 2007269)) (node (lf 3342661) (lf 7305658327697637818380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 801722104780570644) (lf 4630618117)) (node (lf 1400875) (lf 9150566924451595370512) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 8855419039062914973748) (lf 44535523155985) (lf 44535523155985)) (node (lf 16309182643) (lf 122610311200824) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 100066497314856) (lf 801730900873592868) (lf 13624500363)) (node (lf 16443154611) (lf 1117002666804314136) (lf 16443154611) (lf 16443154611)) (node (lf 8191327264458147414166) (lf 9298140907827865796680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 1098997064119607384) (lf 2072701) (lf 2072701))) (node (node (lf 3556974613) (lf 981891933633462330) (lf 882798990016839722) (lf 3556974613)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 123709890863261) (lf 882780300131205128) (lf 123709890863261) (lf 123709890863261)) (node (lf 3490077) (lf 7453367386077380771848) (lf 3490077) (lf 3490077))) (node (node (lf 14832345243) (lf 918813493921251344) (lf 891820483728162884) (lf 14832345243)) (node (lf 99740291233317385788735498) (lf 1135019264605519912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 122605479493652) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 891789696731381772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 123156242235408) (lf 8117450179329202356244) (lf 2617319431)) (node (lf 164933992218636) (lf 123155771523096) (lf 164933992218636) (lf 164933992218636)) (node (lf 133605361377491) (lf 8855337975369133785142) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 1098986069003329604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7526974222789667537028) (lf 131954482479144) (lf 8117450188125295378468) (lf 7526974222789667537028)) (node (lf 135252212596902) (lf 1080981565829988376) (lf 135252212596902) (lf 135252212596902)) (node (lf 136904298930391) (lf 9298122895628379537484) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056863) (lf 630578721870413832) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1135017070347386952) (lf 972870985248866346) (lf 14429642899)) (node (lf 1630279) (lf 9150666010240467468316) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 666609717040283660) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 990866690986868744) (lf 3309863) (lf 3309863))) (node (node (lf 778255) (lf 9297861653864642740240) (lf 1098986069003206724) (lf 778255)) (node (lf 44535388921925) (lf 131956428636200) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742795) (lf 945846088077295652) (lf 7315742795) (lf 7315742795)) (node (lf 3539285) (lf 7748542315054057996300) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852209159) (lf 112161125400600) (lf 8117513229723985657876) (lf 40133852209159)) (node (lf 1974447) (lf 138546786926616) (lf 1974447) (lf 1974447)) (node (lf 7852417093) (lf 1008916280176607290) (lf 7852417093) (lf 7852417093)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 1080971124630487086) (lf 972867686713983012) (lf 13892968591)) (node (lf 11511308765289616048152) (lf 837755296490520604) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733439131) (lf 9298140911126400680014) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 7231862342004387381256) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107194376) (lf 981897981551394894) (lf 972875383295377458) (lf 84628054252200188107194376)) (node (lf 8486430125394151096454) (lf 123157382332456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1004421473555382284) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 666609717912698892) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 7527082309176361648144) (lf 1098987168514834502) (lf 1351843)) (node (lf 59929625468997) (lf 8043744282121173909550) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 91266713640998) (lf 7449960527) (lf 7449960527)) (node (lf 3162467) (lf 6125057704176870785044) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 7305649324896429572116) (lf 90117)) (node (lf 3557105701) (lf 8855247882485865283600) (lf 990902974870585418) (lf 3557105701)) (node (lf 121509793849541) (lf 7527091336166825705524) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 909820589593149482) (lf 16175194287) (lf 16175194287))) (node (node (lf 40134926082057) (lf 119859854393368) (lf 990873289130475540) (lf 40134926082057)) (node (lf 32439284441139) (lf 819754091852234776) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241853461) (lf 9150503897146556252218) (lf 6241853461) (lf 6241853461)) (node (lf 2039929) (lf 122609103372362) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 819754099167117364) (lf 765703199876530214) (lf 10035172900632860393480)) (node (lf 12550824107) (lf 123155771621404) (lf 12550824107) (lf 12550824107)) (node (lf 120410684874907) (lf 9298239990318203011150) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 738665112927502344) (lf 3285391) (lf 3285391))) (node (node (lf 3959644179) (lf 1117005970372755534) (lf 909834881834975288) (lf 3959644179)) (node (lf 48933166964805) (lf 918834384642424872) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 1098955282677751820) (lf 1990851) (lf 1990851)) (node (lf 3326265) (lf 7231862344203410636812) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3219847) (lf 7231889370199221420052) (lf 1335435)) (node (lf 819750800901554310) (lf 9298077826646756917264) (lf 1098999263142838352) (lf 819750800901554310)) (node (lf 131405532717255) (lf 9150503893848021368884) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1004423675128807474) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 963877533110681628) (lf 765702101975515172) (lf 5033271307)) (node (lf 31339638579221) (lf 918836583665713176) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 8043708267617806041160) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 990907373118521426) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 927848737836482614) (lf 945847186716491814) (lf 12013707411)) (node (lf 2072733) (lf 7527172387765978988572) (lf 2072733) (lf 2072733)) (node (lf 6241755165) (lf 1135039062526099568) (lf 6241755165) (lf 6241755165)) (node (lf 3424531) (lf 801715505831755784) (lf 3424531) (lf 3424531))) (node (node (lf 10477894764999764770828) (lf 138553498820732) (lf 134148203872312) (lf 10477894764999764770828)) (node (lf 119310502109321) (lf 927851479636181032) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 1004413777510744084) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 7231889365801174908940) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 107212047581200) (lf 81369229623316) (lf 10000343173)) (node (lf 1053944579064422562) (lf 9298239956233342550032) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388905489) (lf 1135030263480287284) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867061) (lf 909834883244310596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42333143965709) (lf 109964249595944) (lf 90165322645540) (lf 42333143965709)) (node (lf 134702322458773) (lf 123158993141784) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 9298239987019668127816) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227553884) (lf 1099000919389798492) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 810733704834072708) (lf 1135014320964337722) (lf 93465736577066) (lf 810733704834072708)) (node (lf 5167980613) (lf 9150512887853136592924) (lf 5167980613) (lf 5167980613)) (node (lf 1135030266232520860) (lf 122604673957896) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473695) (lf 882780301003620360) (lf 3473695) (lf 3473695))) (node (node (lf 990878240020267148) (lf 1080943082922508304) (lf 9002902928456405270596) (lf 990878240020267148)) (node (lf 120410282221707) (lf 1117005965339246632) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712081637) (lf 1004400584444756004) (lf 16712081637) (lf 16712081637)) (node (lf 3244369) (lf 1098955282677432332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 107212852920344) (lf 9002902902068126203924) (lf 11208302727)) (node (lf 11745452175) (lf 98959536488472) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 8855355989767643299894) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 1004418178912763974) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 810743601377476654) (lf 891802893421166628) (lf 1171471)) (node (lf 31339772813337) (lf 1117012562409111576) (lf 31339772813337) (lf 31339772813337)) (node (lf 136354476007638) (lf 1117015866581385292) (lf 136354476007638) (lf 136354476007638)) (node (lf 974943) (lf 7231790284410349322248) (lf 974943) (lf 974943))) (node (node (lf 31337759301641) (lf 981896879892283468) (lf 972875381952938034) (lf 31337759301641)) (node (lf 98531217821732469624815622) (lf 927837185984806952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 76972189745164) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 972852293551194120) (lf 3375405) (lf 3375405))) (node (node (lf 1237135) (lf 900799095143464976) (lf 8117540277710028996676) (lf 1237135)) (node (lf 59928551710789) (lf 1135043453861691432) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 1004423674189283364) (lf 16846250155) (lf 16846250155)) (node (lf 3539287) (lf 945832893065330700) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 8117306064141126238228) (lf 155659)) (node (lf 125355399856260) (lf 9150422809263519252496) (lf 9002956974950468698186) (lf 125355399856260)) (node (lf 120960038027460) (lf 9150422829054728552500) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911023) (lf 1004423674591936554) (lf 16040911023) (lf 16040911023))) (node (node (lf 79791760605869319544422404) (lf 136352529055768) (lf 747687701855387684) (lf 79791760605869319544422404)) (node (lf 102816619602099) (lf 981883680853491736) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852499013) (lf 1008923976758116410) (lf 7852499013) (lf 7852499013)) (node (lf 113643749955258445950812216) (lf 122609640030288) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035389081661512712200) (lf 918841538447507508) (lf 882796790993584166) (lf 10035389081661512712200)) (node (lf 16845856939) (lf 7527055294175667142684) (lf 16845856939) (lf 16845856939)) (node (lf 8191345281055680184474) (lf 9150566962934502342742) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 123159665205334) (lf 990899676335603768) (lf 10537361555)) (node (lf 48933166964745) (lf 1080963973643681832) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 747678908379611156) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7969732107153134878732) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 9002776801278559600660) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9298086833846011674640) (lf 9003002015344788996178) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 9150512901047276126260) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 122608700391480) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 1080971123422527516) (lf 765702103854563364) (lf 10403029131)) (node (lf 64324987412501) (lf 1135009369000722456) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 9298086864632337252424) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 1098993765584617535) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 9002956955159259398182) (lf 12013756563)) (node (lf 516151) (lf 1008916278163341340) (lf 516151) (lf 516151)) (node (lf 123709890977997) (lf 1004379691844468744) (lf 123709890977997) (lf 123709890977997)) (node (lf 3424537) (lf 909801896486043656) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 1098993765584617528) (lf 10478164980977407000588)) (node (lf 1663051) (lf 1080973869248479272) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 945837291984273428) (lf 1958119) (lf 1958119)) (node (lf 3195211) (lf 8117333081340843999244) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 783715955024183312) (lf 81371108671508) (lf 11074117765)) (node (lf 2885984269) (lf 819740897712504856) (lf 2885984269) (lf 2885984269)) (node (lf 12396576851988690042896) (lf 7379535399074901999670) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566517) (lf 1004418178778546244) (lf 8389566517) (lf 8389566517))) (node (node (lf 112709673787531) (lf 113262784528424) (lf 90167201693732) (lf 112709673787531)) (node (lf 65424767508519) (lf 963883575726948376) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 1008919579919499340) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599029) (lf 6051162634893771505672) (lf 16980599029) (lf 16980599029))) (node (node (lf 810733704834072708) (lf 963880284506996808) (lf 882798992701292586) (lf 810733704834072708)) (node (lf 125907840344261) (lf 9150548916650155622428) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 1004421473286946824) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7969885227341442498568) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 6641530507245635469328) (lf 8117477227315245695044) (lf 778273)) (node (lf 129207314768011) (lf 1080981565829988392) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117024664420122824) (lf 891802892548751396) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3227987) (lf 7969876222341210996748) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 98966985670680) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 16040452239) (lf 112155286634520) (lf 16040452239) (lf 16040452239)) (node (lf 6241853523) (lf 1008923976489680950) (lf 6241853523) (lf 6241853523)) (node (lf 8121147447) (lf 1004423676470984774) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 918841538044854318) (lf 972867685371740196) (lf 9731956875)) (node (lf 66524279136281) (lf 138553498501144) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 9298276018015710412876) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 7969660047360073564168) (lf 2056431) (lf 2056431))) (node (node (lf 31338296188937) (lf 1080976071694614604) (lf 7969876243231931924530) (lf 31338296188937)) (node (lf 113812943986823) (lf 1135002771930857512) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 909804096918732812) (lf 1892581) (lf 1892581)) (node (lf 3522861) (lf 6051198665889813790732) (lf 3522861) (lf 3522861))) (node (node (lf 2214830105) (lf 981863889644093456) (lf 9003002007648207601732) (lf 2214830105)) (node (lf 59928551710733) (lf 7527091332868290822190) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1099000915631702052) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473755) (lf 1098955282677628940) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7231871355800711905300) (lf 1204357)) (node (lf 30239724216359) (lf 1008916277358034960) (lf 9003002010946742485066) (lf 30239724216359)) (node (lf 990904631520952460) (lf 1008916279773954100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946257) (lf 1099000916034355242) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 110510650499205) (lf 783715955829489692) (lf 7969741127546529169444) (lf 110510650499205)) (node (lf 102816619585683) (lf 1135006070465789976) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262711205956) (lf 7600977402648716738632) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16712130805) (lf 122610311200848) (lf 16712130805) (lf 16712130805))) (node (node (lf 79724123619464) (lf 123157383241780) (lf 91266713321510) (lf 79724123619464)) (node (lf 1532085) (lf 7896017197248293535772) (lf 1532085) (lf 1532085)) (node (lf 1810525) (lf 1135030265761988694) (lf 1810525) (lf 1810525)) (node (lf 3440907) (lf 747672312182259720) (lf 3440907) (lf 3440907))) (node (node (lf 12550627475) (lf 123159933640794) (lf 972886377069330488) (lf 12550627475)) (node (lf 48933703852041) (lf 918836583665713192) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 1004400583371014164) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 6272640659568023879692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 801722102901522452) (lf 2483101701)) (node (lf 31338833158153) (lf 9150548910053085855760) (lf 1098999263142969436) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 9150548929844295155764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 122609640030264) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 107214061027368) (lf 7305712384087305895972) (lf 13624270987)) (node (lf 64324987297813) (lf 981894675969933336) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 9298122893429356281928) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 1004423677678944344) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 900827140340645946) (lf 801734195918815274) (lf 1220629)) (node (lf 581699) (lf 7896125283639350624284) (lf 581699) (lf 581699)) (node (lf 121510733389981) (lf 1004392885984198664) (lf 121510733389981) (lf 121510733389981)) (node (lf 3391773) (lf 74774038904840) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 810727101253746704) (lf 120953527566392) (lf 121506572230805)) (node (lf 99739700883462732043010058) (lf 123158993141800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 990873288258060308) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 801717704855011340) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 918841536031588368) (lf 882786896194338836) (lf 13221798021)) (node (lf 164929563033612) (lf 927827290380009496) (lf 164929563033612) (lf 164929563033612)) (node (lf 1728595) (lf 7896107283534492270646) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1004423676336767044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112710479126669) (lf 15033720872) (lf 882795692287361060) (lf 112710479126669)) (node (lf 135801968418983) (lf 1135020364117164056) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 8043744298613848326220) (lf 8120901657) (lf 8120901657)) (node (lf 1056891) (lf 630578719991365640) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 1117002669690388552) (lf 93465736773674) (lf 5838675991)) (node (lf 8412634141899923931268) (lf 1080987066341130268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 122604674187272) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 909801898767892488) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 1008892088101863440) (lf 972885277557784644) (lf 188431)) (node (lf 8634058123378647646346) (lf 1080983764853276712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549855944) (lf 90165322702884) (lf 136355549855944) (lf 136355549855944)) (node (lf 3391829) (lf 891789697402585100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 102265520603160) (lf 81371108868116) (lf 1122313)) (node (lf 131403384938639) (lf 15032713240) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241804357) (lf 1135030263614505014) (lf 6241804357) (lf 6241804357)) (node (lf 16712130775) (lf 111057050402890) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 123156980588590) (lf 945846088949710884) (lf 11745222795)) (node (lf 66524279021593) (lf 783712100156768284) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357895706) (lf 9298122896727891165262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 6272631650169745866760) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107210772) (lf 1135019267223158860) (lf 9002920932959310135346) (lf 84628054252200188107210772)) (node (lf 118211393151111) (lf 918833285130780712) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 666609716033650700) (lf 3277107) (lf 3277107))) (node (node (lf 303139) (lf 1134986279256391696) (lf 972886377069412422) (lf 303139)) (node (lf 59929625501773) (lf 1008918478394589230) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 1004418176765280294) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 9002983962463372509196) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 747678909252026388) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 7600977371862391160848) (lf 990910671452045392) (lf 88859811120682653817520134)) (node (lf 61028331806795) (lf 7896125296833490157620) (lf 61028331806795) (lf 61028331806795)) (node (lf 1657395039200723024) (lf 1004413779524010034) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 109960357789828) (lf 878304192388087836) (lf 6567806592340562624548) (lf 109960357789828)) (node (lf 8929061900174174208146) (lf 1080963973643681816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 8855355999663247949896) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437720) (lf 134148203995216) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570453523) (lf 1135014320561684532) (lf 7969876236634862157862) (lf 5570453523)) (node (lf 16980074677) (lf 9150395794262824747036) (lf 16980074677) (lf 16980074677)) (node (lf 68725718605901) (lf 1117015867520909402) (lf 68725718605901) (lf 68725718605901)) (node (lf 3457297) (lf 7305676339897124077576) (lf 3457297) (lf 3457297))) (node (node (lf 14698373275) (lf 131956429054064) (lf 111057922768952) (lf 14698373275)) (node (lf 14564270279) (lf 1080966172666970152) (lf 14564270279) (lf 14564270279)) (node (lf 1876165) (lf 1004410478975811604) (lf 1876165) (lf 1876165)) (node (lf 3162439) (lf 747674509326467084) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 9002812830075578630164) (lf 2483200005)) (node (lf 3959808043) (lf 1080987065535823888) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434569) (lf 9150566944242804670516) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 134148203995192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 107214597963816) (lf 9002812838871671652388) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 1135017065582231576) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1080987069293920328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 1099000919121363032) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3557007381) (lf 123157785894970) (lf 891806189405798442) (lf 3557007381)) (node (lf 1630403) (lf 9150503880653881835548) (lf 1630403) (lf 1630403)) (node (lf 139103322218653) (lf 1004410478170505224) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522845) (lf 882780299124572168) (lf 3522845) (lf 3522845))) (node (node (lf 10537312397) (lf 927820693310210064) (lf 7748524331441874059332) (lf 10537312397)) (node (lf 120410416455883) (lf 963883575726948392) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 1098959680724262932) (lf 15503777959) (lf 15503777959)) (node (lf 3408207) (lf 909804095509299212) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 123158389719056) (lf 882786898073387028) (lf 4764803079)) (node (lf 1433647) (lf 1080949679992307736) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 9298059833138968330294) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 1099000917779185732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918813498284261508) (lf 136350381572136) (lf 882795694166409252) (lf 918813498284261508)) (node (lf 135252212596886) (lf 1117010363385823256) (lf 135252212596886) (lf 135252212596886)) (node (lf 136903762043081) (lf 1008926176989364300) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007735) (lf 6051198663690790535176) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 927853684363739212) (lf 990885383758381098) (lf 12282159239)) (node (lf 47834058006599) (lf 9298275991627431346204) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095064) (lf 1004384090159480844) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326247) (lf 74774039101448) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 783705503087001616) (lf 7969939303522319876164) (lf 86441664369572614215221262)) (node (lf 51132727140427) (lf 136354475212840) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 7969903243938975268876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852209157) (lf 112163272884248) (lf 9002956945263654748180) (lf 40133852209157)) (node (lf 16174669969) (lf 900815587817930776) (lf 16174669969) (lf 16174669969)) (node (lf 5570600981) (lf 8855337977568157040698) (lf 5570600981) (lf 5570600981)) (node (lf 16577781975) (lf 972888576562495562) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 9002983975657512042532) (lf 7600842263877932630150)) (node (lf 1531963) (lf 900805692213231644) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1080987069696573518) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 7305649318299359805448) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269787) (lf 123159128072270) (lf 9002983983354093436978) (lf 1269787)) (node (lf 8486466154191170060422) (lf 1080962874132037672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 990868890211549196) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 9002677717688710758412) (lf 3506487) (lf 3506487))) (node (node (lf 1368227) (lf 7600869285471334072336) (lf 9002956972751445442630) (lf 1368227)) (node (lf 51132458639373) (lf 1008923975952810030) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 1098969576328912934) (lf 7449731119) (lf 7449731119)) (node (lf 3195235) (lf 6272631656766815633428) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 738671708118220820) (lf 155653)) (node (lf 88255274414891845003001860) (lf 9150395787665754980368) (lf 111057922818122) (lf 88255274414891845003001860)) (node (lf 112713566560397) (lf 7896026217641687826484) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 1004418177033715754) (lf 16040943823) (lf 16040943823))) (node (node (lf 79790579942186610048679940) (lf 15033720856) (lf 9003001981259928535060) (lf 79790579942186610048679940)) (node (lf 92487031319406406334308386) (lf 900818886352863256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852466245) (lf 1008919578711539770) (lf 7852466245) (lf 7852466245)) (node (lf 66528305946681) (lf 1098989367538212938) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389073414974177288) (lf 878301994975412276) (lf 7969759143044550311974) (lf 10035389073414974177288)) (node (lf 12550824091) (lf 1080949679992406044) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855771) (lf 9298276019115222040654) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 9002749773083725561864) (lf 3293443) (lf 3293443))) (node (node (lf 6107127827) (lf 1135020368882270286) (lf 107757508788280) (lf 6107127827)) (node (lf 40136939708425) (lf 927841584031383592) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 7305649320498383061004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3375485) (lf 765693305882492948) (lf 1597579)) (node (lf 1035927981531652258) (lf 1008919575892967440) (lf 134148204101712) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 9298077846437966217268) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 97863783407666) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 981891931620196380) (lf 7748398213060121411620) (lf 5033517067)) (node (lf 64325255864371) (lf 981886979388424216) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 1008919579651063880) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 981891933365026870) (lf 972868784883367974) (lf 14161191059)) (node (lf 16980025501) (lf 7600959364060951412764) (lf 16980025501) (lf 16980025501)) (node (lf 8389369885) (lf 1135043460572610680) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 9002812823478508863496) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 138553499082876) (lf 972892974139195448) (lf 85837127537679366701088780)) (node (lf 13490495625) (lf 963880277192015912) (lf 13490495625) (lf 13490495625)) (node (lf 1892455) (lf 81369229680660) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 7305676342096147333132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 878287698908119056) (lf 945837291111645204) (lf 11074084997)) (node (lf 1053937981793255562) (lf 9298275985030361579536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843418129) (lf 9150666023434607001652) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131109) (lf 107758515519556) (lf 8121131109) (lf 8121131109))) (node (node (lf 5167521805) (lf 112161125400616) (lf 945846087204667428) (lf 5167521805)) (node (lf 1098977826827436180) (lf 1080976068271767576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901719) (lf 9298276015816687157320) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675347548) (lf 134148204101727) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85771907383428) (lf 918844286085726280) (lf 1098971775351849002) (lf 85771907383428)) (node (lf 6778626117) (lf 8043744272225569259548) (lf 6778626117) (lf 6778626117)) (node (lf 9298167940976811278492) (lf 945830694914506760) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490079) (lf 9002893888271801679880) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 1116971880478343184) (lf 909834882237677636) (lf 270363)) (node (lf 129206375243915) (lf 1135020364117164072) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175112393) (lf 122606552809508) (lf 16175112393) (lf 16175112393)) (node (lf 3342673) (lf 7453367388276404027404) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355786375) (lf 10939072536) (lf 909808493958610964) (lf 13355786375)) (node (lf 16040452267) (lf 100059182333976) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 9150503894947532996662) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982748852) (lf 972886377539240006) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 819750800632234030) (lf 9002902910864219226148) (lf 3154255887)) (node (lf 66524279136309) (lf 1135026961187029016) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354006221000) (lf 1135030265090900044) (lf 136354006221000) (lf 136354006221000)) (node (lf 909407) (lf 7305577260705321746440) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 981896882039767116) (lf 97863783088178) (lf 31337759285257)) (node (lf 98531217821735768159698950) (lf 123156979630120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 9002983960264349253640) (lf 3391789) (lf 3391789))) (node (node (lf 1826967) (lf 918813493921382416) (lf 972885278900027460) (lf 1826967)) (node (lf 42336231399437) (lf 1008905284254859310) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 90167202013220) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 972854491232206860) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 738671709997269012) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 7527172381168909221904) (lf 972888577434910794) (lf 1026919682161262724)) (node (lf 990904631520952460) (lf 7527172400960118521908) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 93465736896554) (lf 16040714415) (lf 16040714415))) (node (node (lf 79791760605869320014209030) (lf 138551552344088) (lf 7231871364596804927524) (lf 79791760605869320014209030)) (node (lf 100617462112403) (lf 123157382332440) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241689621) (lf 1080987068354396218) (lf 6241689621) (lf 6241689621)) (node (lf 13872496543863466033208) (lf 118753631862864) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9731956877) (lf 963877534721294388) (lf 91264834273318) (lf 9731956877)) (node (lf 16845856923) (lf 1008901984511967260) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 9298140915524447191126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 747672310303211528) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 107759387836472) (lf 10537361547)) (node (lf 48933703852101) (lf 1116992771199516712) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852630117) (lf 1004393986301149204) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8117306059743079727116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3473789) (lf 801722101290909716) (lf 1089541)) (node (lf 31338833174565) (lf 8043744265628499492880) (lf 1098993765584830546) (lf 31338833174565)) (node (lf 999912930287337614) (lf 8043744285419708792884) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 122608834625592) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 1116999920441557020) (lf 9002776810074652622884) (lf 11476770955)) (node (lf 31339638464533) (lf 918844280247222296) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 8043744296414825070664) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315739) (lf 1098993765584724050) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 1080971125167358006) (lf 972868786225610790) (lf 14161240211)) (node (lf 516143) (lf 8855337961075482624028) (lf 516143) (lf 516143)) (node (lf 139103322218715) (lf 666607518017028104) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473689) (lf 74772159856648) (lf 3473689) (lf 3473689))) (node (node (lf 10478164982626875768844) (lf 1135043458626453624) (lf 990910671452045368) (lf 10478164982626875768844)) (node (lf 50033081294923) (lf 1117002666804314152) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023655) (lf 1004418175557320724) (lf 2023655) (lf 2023655)) (node (lf 3244363) (lf 765688909715030028) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 837759150552727568) (lf 1098959680723943444) (lf 13221601413)) (node (lf 7315218469) (lf 837755296490422296) (lf 7315218469) (lf 7315218469)) (node (lf 101553901283135817486237712) (lf 7527109351664846848054) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 112434676557187077582389300) (lf 972885278027612228) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479093899) (lf 117658683621416) (lf 1098968476816965668) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 981897974504865816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 8855365009061525962828) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599005) (lf 6272523563778688778248) (lf 16980599005) (lf 16980599005))) (node (node (lf 98966516703364) (lf 981894683016511560) (lf 891806190077001770) (lf 98966516703364)) (node (lf 112713432342661) (lf 9298122869240100470812) (lf 112713432342661) (lf 112713432342661)) (node (lf 778331) (lf 990866691188293640) (lf 778331) (lf 778331)) (node (lf 3260709) (lf 9002902895471056437256) (lf 3260709) (lf 3260709))) (node (node (lf 221207) (lf 7379400270195359711248) (lf 909834884116725828) (lf 221207)) (node (lf 8634058124478226456770) (lf 1117010363385823272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355549855972) (lf 1004411579561197604) (lf 136355549855972) (lf 136355549855972)) (node (lf 3277139) (lf 8117450174931155845132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 107214463729688) (lf 945837291111841812) (lf 13355901063)) (node (lf 96218744414351) (lf 113254932480024) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973368901) (lf 1008926175512969270) (lf 5973368901) (lf 5973368901)) (node (lf 7986667575) (lf 108858899685446) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 927837191689322542) (lf 90167201890340) (lf 9731956871)) (node (lf 31339638497305) (lf 1117024657037197336) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398278219) (lf 8043744299713359953998) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 8117233999950018412552) (lf 2056415) (lf 2056415))) (node (node (lf 48932092846089) (lf 1080976073842098252) (lf 9002893911361545863218) (lf 48932092846089)) (node (lf 127008023060679) (lf 819754091852234792) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 1004413776973873164) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 6272559594774731063308) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 123154966315024) (lf 1098986069003436100) (lf 2214830097)) (node (lf 51132727140421) (lf 7527172397661583638574) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 91265840906278) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 945832894810177548) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 747678907372978196) (lf 1335429)) (node (lf 56628540203047) (lf 8855337954478412857360) (lf 972892974139195472) (lf 56628540203047)) (node (lf 120960037978252) (lf 8855337974269622157364) (lf 120960037978252) (lf 120960037978252)) (node (lf 1657395039200723052) (lf 122607492333618) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 79174032212100) (lf 878297595318222876) (lf 8117315080136474017828) (lf 79174032212100)) (node (lf 6863008549520194945170) (lf 900819985864507416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711205908) (lf 7896125307828606435400) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 136905775554777) (lf 7248535632) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 123157382455348) (lf 1098969576328593446) (lf 1204243)) (node (lf 1532061) (lf 8043591149838238384156) (lf 1532061) (lf 1532061)) (node (lf 6241869901) (lf 9298239994716249522262) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 9002758780282980319240) (lf 3375377) (lf 3375377))) (node (node (lf 14698111123) (lf 1080983770423492698) (lf 108858899480632) (lf 14698111123)) (node (lf 12101460473106039078920) (lf 927843783054671912) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7852564517) (lf 81370236256276) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 747674507715854348) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 7748434233061047418900) (lf 4630585349)) (node (lf 1333096278779019272) (lf 9298122862643030704144) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 44535523156041) (lf 9298122882434240004148) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315731) (lf 122610042732600) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 98966985670696) (lf 801730898994544676) (lf 11476885643)) (node (lf 12148170917) (lf 123158724673560) (lf 12148170917) (lf 12148170917)) (node (lf 135804116066455) (lf 1008926176720928840) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 118754504335448) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 918841538850160698) (lf 801734197529428010) (lf 29139004497941)) (node (lf 614467) (lf 8043699236229295472668) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 747672311309844488) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440925) (lf 1098953083654176776) (lf 3440925) (lf 3440925))) (node (node (lf 10537361549) (lf 837748699420622864) (lf 1098999263142838328) (lf 10537361549)) (node (lf 99740291179273090748661770) (lf 1080976068271767592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 1004423673115541524) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 9002812825677532119052) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 927848735286345744) (lf 7748515297854340235284) (lf 7231862348606289805445)) (node (lf 164933992267812) (lf 963856087935844376) (lf 164933992267812) (lf 164933992267812)) (node (lf 6107619411) (lf 8043681236124437119030) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028021) (lf 107759388057668) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112710479093893) (lf 15033983016) (lf 7748515306650433257508) (lf 112710479093893)) (node (lf 135801968320663) (lf 981902372551442456) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 1008923977966075980) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056887) (lf 7969624018563054534664) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1117002671837872200) (lf 1098971775352045610) (lf 5838921751)) (node (lf 1026930679425286276) (lf 1117015863360159772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827035) (lf 1098953083654496264) (lf 1827035) (lf 1827035)) (node (lf 3211559) (lf 945830694042075144) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 8855139796094808195088) (lf 990899676335702084) (lf 778263)) (node (lf 8634058124478159274122) (lf 1117012562409111592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549839560) (lf 90166329475108) (lf 136355549839560) (lf 136355549839560)) (node (lf 3424597) (lf 891789699281633292) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271623) (lf 107214866432024) (lf 1098959680724140052) (lf 13745036271623)) (node (lf 1071952929991475342) (lf 131948911853592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852499027) (lf 9298276005921082507318) (lf 7852499027) (lf 7852499027)) (node (lf 16712130743) (lf 122609103142986) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 123158389964846) (lf 9002956954059747770404) (lf 13892706443)) (node (lf 11511308765289750364200) (lf 810733698323644444) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 121510733439179) (lf 1008926177123582030) (lf 121510733439179) (lf 121510733439179)) (node (lf 137455464202462) (lf 6567779555349635563528) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 84628054252196339615170568) (lf 1135019269370642508) (lf 1098976173398556722) (lf 84628054252196339615170568)) (node (lf 8486466157489772093634) (lf 963869282075574312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 1004418175020449804) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 7748299120674179547148) (lf 3309875) (lf 3309875))) (node (node (lf 319523) (lf 1008901983706660880) (lf 990900775847329862) (lf 319523)) (node (lf 51132727140365) (lf 1008919577906233390) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 972868785353195558) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 990868891083964428) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 9002758786880050085908) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1008918476381323280) (lf 118754504278096) (lf 88859811120685952352403462)) (node (lf 61028197556295) (lf 8043699249423435006004) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706640) (lf 97862910869554) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 109960827576454) (lf 918823944650850332) (lf 765702100364902436) (lf 109960827576454)) (node (lf 8929061901273685835922) (lf 1116992771199516696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103366625961301253300994070) (lf 9150503904843137646664) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 134155384815696) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 837769597188259894) (lf 882796793678037030) (lf 82814444134824463330082835)) (node (lf 16980074653) (lf 7527091322972686172188) (lf 16980074653) (lf 16980074653)) (node (lf 51133398229021) (lf 1135030266030424154) (lf 51133398229021) (lf 51133398229021)) (node (lf 3490065) (lf 765686708812726280) (lf 3490065) (lf 3490065))) (node (node (lf 8043618171440365453450) (lf 131956429316208) (lf 118753162035256) (lf 8043618171440365453450)) (node (lf 119310502125705) (lf 1116994970222805032) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 891794096455729172) (lf 1876133) (lf 1876133)) (node (lf 3211591) (lf 7969741114352389636108) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 882786895388934164) (lf 4630683653)) (node (lf 58827831894059) (lf 1117015862554853392) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523123217) (lf 9298140896832749518900) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 134155384815672) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 102265520603176) (lf 882795691481956388) (lf 1155085)) (node (lf 12148056213) (lf 927853678659469336) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061472918) (lf 1117015866312949832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 120953527591004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83417800140907063963435012) (lf 123158390063162) (lf 93463857528874) (lf 83417800140907063963435012)) (node (lf 1663171) (lf 9298077833243826683932) (lf 1663171) (lf 1663171)) (node (lf 139103053652125) (lf 891787499385962504) (lf 139103053652125) (lf 139103053652125)) (node (lf 3359007) (lf 7748515291257270468616) (lf 3359007) (lf 3359007))) (node (node (lf 121506572181645) (lf 963849490866044944) (lf 7969885260326791331908) (lf 121506572181645)) (node (lf 129206509478091) (lf 981897974504865832) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081639) (lf 1099000914557960212) (lf 16712081639) (lf 16712081639)) (node (lf 3539279) (lf 76971183112204) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 1080971122617221136) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 1116978477548142616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 7600977392753112088630) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513076) (lf 108858027147334) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918820095555379338) (lf 136352529055784) (lf 9002893903664964468772) (lf 918820095555379338)) (node (lf 135252212498582) (lf 1135024762163740696) (lf 135252212498582) (lf 135252212498582)) (node (lf 136904298930377) (lf 9150566957436944203852) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007727) (lf 6124985639985762959368) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 927853686511222860) (lf 9003001993354556440618) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 810743593928343592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101313244) (lf 738667311078342668) (lf 15101313244) (lf 15101313244)) (node (lf 3375401) (lf 1098953083654373384) (lf 3375401) (lf 3375401))) (node (node (lf 1269911) (lf 810727101253877776) (lf 8117513256112264724548) (lf 1269911)) (node (lf 59928820162635) (lf 138553498501160) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 972867685841567780) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 8117477196528920117260) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541666230281) (lf 113262784528408) (lf 8117540251321749930004) (lf 22541666230281)) (node (lf 1974417) (lf 918829986595848216) (lf 1974417) (lf 1974417)) (node (lf 7852417045) (lf 9298059835337991585850) (lf 7852417045) (lf 7852417045)) (node (lf 16577781943) (lf 990902975072010314) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1116999921649516590) (lf 990882085223497764) (lf 1187857)) (node (lf 11584834533905444192282) (lf 918820090991149084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733373595) (lf 1117015866715603022) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 738665111048454152) (lf 3162371) (lf 3162371))) (node (node (lf 1946378259) (lf 123159128334414) (lf 9003001997752602951730) (lf 1946378259)) (node (lf 8486466157489704943750) (lf 1116991671687872552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891)) (node (lf 3178809) (lf 6125057699778824273932) (lf 3178809) (lf 3178809))) (node (node (lf 1400995) (lf 7896017190651223769104) (lf 972886378411655238) (lf 1400995)) (node (lf 59928551661581) (lf 1008926174976098350) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 1099000915765919782) (lf 16175194347) (lf 16175194347)) (node (lf 3309923) (lf 6567779561946705330196) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 7748371182666264117268) (lf 90119)) (node (lf 98967120789636) (lf 9297969740255699828752) (lf 1098989367538090058) (lf 98967120789636)) (node (lf 121509793849485) (lf 1008906384169156660) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 972870984376451114) (lf 16040943791) (lf 16040943791))) (node (node (lf 79791760533807327459983364) (lf 15033983000) (lf 1098959680724369428) (lf 79791760533807327459983364)) (node (lf 92487031301390908245950482) (lf 918833285130780696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973254165) (lf 9150512904345811009594) (lf 5973254165) (lf 5973254165)) (node (lf 13872528070710259515480) (lf 1099000918181838922) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10035389081661512728588) (lf 837768497676632116) (lf 765703203366191142) (lf 10035389081661512728588)) (node (lf 16845856947) (lf 1116978477548240924) (lf 16845856947) (lf 16845856947)) (node (lf 138003407790235) (lf 1008926177660452950) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 6272640657369000624136) (lf 3326211) (lf 3326211))) (node (node (lf 6107127819) (lf 981902379597906006) (lf 945863679390810168) (lf 6107127819)) (node (lf 48933703852103) (lf 963870381587218472) (lf 48933703852103) (lf 48933703852103)) (node (lf 1597603) (lf 738671709124853780) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 738667310071709708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3391869) (lf 7969759133148945661972) (lf 1335443)) (node (lf 1035923583015338118) (lf 8855364976076177129488) (lf 972892975481421906) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 1008919578308886580) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 1099000916571226162) (lf 7718199347) (lf 7718199347))) (node (node (lf 80396297311661228071944203) (lf 123156242333724) (lf 7969759141945038684196) (lf 80396297311661228071944203)) (node (lf 29140480991253) (lf 123157785034776) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 8855365006862502707272) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 115455969452114) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 123157517459510) (lf 91266713518118) (lf 12013723795)) (node (lf 138550948823196) (lf 7896107269240841109532) (lf 138550948823196) (lf 138550948823196)) (node (lf 68725718491165) (lf 9298276037806919712880) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375385) (lf 882780298319167496) (lf 3375385) (lf 3375385))) (node (node (lf 10478164982626875818004) (lf 1117024662070427760) (lf 990907372917112888) (lf 10478164982626875818004)) (node (lf 14564270217) (lf 981894675969933352) (lf 14564270217) (lf 14564270217)) (node (lf 6912794663) (lf 81370236452884) (lf 6912794663) (lf 6912794663)) (node (lf 3424585) (lf 765688907835981836) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 89619861667856) (lf 972858889278521364) (lf 13221568645)) (node (lf 1053944578863022218) (lf 85764591550488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843385361) (lf 9298239976024551850036) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121131061) (lf 122608700489796) (lf 8121131061) (lf 8121131061))) (node (node (lf 5167620109) (lf 112163272884264) (lf 972867685371543588) (lf 5167620109)) (node (lf 1499191) (lf 1117004865827602456) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 7896134317226884448332) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498824900700) (lf 134155384815724) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 98966516703378) (lf 918844288233209928) (lf 882798990822244394) (lf 98966516703378)) (node (lf 5167947781) (lf 1008923974744850460) (lf 5167947781) (lf 5167947781)) (node (lf 1135028616763637916) (lf 1004418174752014344) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522847) (lf 891787498379329544) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 1134986279256260624) (lf 7748542345840383574084) (lf 270359)) (node (lf 129207314800843) (lf 981902372551442472) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711983305) (lf 882795693293994020) (lf 16711983305) (lf 16711983305)) (node (lf 3162451) (lf 882782498147827724) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 13086556184) (lf 7748542319452104507412) (lf 11208351879)) (node (lf 11745419407) (lf 102258474024984) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 9298077847537477845046) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1004421477447696454) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 837765199141748782) (lf 7969903257133114802212) (lf 5301739535)) (node (lf 31339772715033) (lf 131956428636184) (lf 31339772715033) (lf 31339772715033)) (node (lf 1117015867454570696) (lf 9150666036628746534988) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 115457138689183988937637950) (lf 666607517010395144) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 123158993854540) (lf 1098976173398360114) (lf 48929945329673)) (node (lf 118211393167559) (lf 1080959575597105192) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 1004410478438940684) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 9003001974662858768392) (lf 3457325) (lf 3457325))) (node (node (lf 1826959) (lf 927820693310341136) (lf 9002983993249698086980) (lf 1826959)) (node (lf 59929625469003) (lf 9150395804158429397038) (lf 59929625469003) (lf 59929625469003)) (node (lf 1126030764498567338) (lf 122606553235492) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391835) (lf 990868890010124300) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 9002749779680795328532) (lf 1106053)) (node (lf 1026919682161262724) (lf 7600959357463881646096) (lf 9002983996548232970314) (lf 1026919682161262724)) (node (lf 112713499443340) (lf 7600959377255090946100) (lf 112713499443340) (lf 112713499443340)) (node (lf 8855513644349823500462) (lf 122606955888682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79791760605869320014209028) (lf 89620666974236) (lf 7305658340891777351716) (lf 79791760605869320014209028)) (node (lf 133602945179827) (lf 1080962874132037656) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852498965) (lf 1117015865373425722) (lf 7852498965) (lf 7852498965)) (node (lf 13872528070710259286072) (lf 122610042732624) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9731956873) (lf 981891933230809140) (lf 972868784883171366) (lf 9731956873)) (node (lf 138001260109995) (lf 7379508363183486566428) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 1080987070233444438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 7969741112153366380552) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 1098986069003108408) (lf 12550643867)) (node (lf 44535120437257) (lf 1135007169977434152) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 765693306889125908) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 738667311950757900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3506557) (lf 7231925398996240449556) (lf 872488965)) (node (lf 22542605918217) (lf 1008923973939544080) (lf 9003002018643323879512) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 1008923976355463220) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 111057050353720) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 1135014318951071772) (lf 801730897383931940) (lf 13624254603)) (node (lf 64325255864357) (lf 927851479636181016) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 1008923977697640520) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 9002983976757023670310) (lf 14161436819)) (node (lf 1597507) (lf 9298059818845317169180) (lf 1597507) (lf 1597507)) (node (lf 123709890977949) (lf 1004384089891045384) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490073) (lf 972852292208754696) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 702640708586242064) (lf 118754504278072) (lf 86322065875085)) (node (lf 58829174317131) (lf 1135017065582231592) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892551) (lf 972858889748545556) (lf 1892551) (lf 1892551)) (node (lf 3260747) (lf 9002776796880513089548) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 900827137522073616) (lf 7305793440084505690132) (lf 11074183301)) (node (lf 7315218445) (lf 900805692213133336) (lf 7315218445) (lf 7315218445)) (node (lf 12396716465226540187664) (lf 7527172402059630149686) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104933028083) (lf 1004421477313478724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 119857706909736) (lf 7305793448880598712356) (lf 86321394720901)) (node (lf 93696104730989123407757334) (lf 123159127375896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 9150512914241415659596) (lf 8120901705) (lf 8120901705)) (node (lf 16980549853) (lf 630578718380752904) (lf 16980549853) (lf 16980549853))) (node (node (lf 1237015) (lf 123158725419080) (lf 891806191956049962) (lf 1237015)) (node (lf 1026932878649893058) (lf 1008926173768138780) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778327) (lf 1004423672310235144) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 909801896888844296) (lf 3309861) (lf 3309861))) (node (node (lf 221199) (lf 7526974222785304559632) (lf 9002920942854914785348) (lf 221199)) (node (lf 8043708269824413548682) (lf 1135024762163740712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131956832239816) (lf 909817291058266148) (lf 131956832239816) (lf 131956832239816)) (node (lf 3342675) (lf 882782500026875916) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 100066497314840) (lf 972858889278717972) (lf 13356032135)) (node (lf 131403384971431) (lf 117653515862040) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852466259) (lf 1080987068085960758) (lf 7852466259) (lf 7852466259)) (node (lf 16712130803) (lf 1098987168514957382) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 963865988708352046) (lf 1098968476817162276) (lf 11745239183)) (node (lf 66524279119913) (lf 1135039055815114776) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961290) (lf 1008923978100293710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023663) (lf 666607518889443336) (lf 2023663) (lf 2023663))) (node (node (lf 84626873552489231146975240) (lf 1117004868713644108) (lf 891810588123512882) (lf 84626873552489231146975240)) (node (lf 118210990497927) (lf 837768490630152232) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 76971183169548) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 666609714423037964) (lf 3457327) (lf 3457327))) (node (node (lf 2214797329) (lf 1080943082922639376) (lf 9002920943954426413126) (lf 2214797329)) (node (lf 59928820162629) (lf 1008916279371300910) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 882796792805621798) (lf 7584194637) (lf 7584194637)) (node (lf 3539291) (lf 9002956940865608237068) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7748380189865518874644) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 9150485859658302554128) (lf 115455969345616) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 9150485879449511854132) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171728) (lf 882803389875388466) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 900799099506311300) (lf 878300893853155356) (lf 747687705345048612) (lf 900799099506311300)) (node (lf 8929061901273753084066) (lf 918834384642424856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12544308438262711091220) (lf 8043699260418551283784) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16712130777) (lf 14966161488) (lf 16712130777) (lf 16712130777))) (node (node (lf 3422724115) (lf 123158390014004) (lf 882796791798988838) (lf 3422724115)) (node (lf 2072763) (lf 1008905283046899740) (lf 2072763) (lf 2072763)) (node (lf 8389369947) (lf 9298276023513268551766) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 765686707202113544) (lf 3408145) (lf 3408145))) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 111056043720760) (lf 12550627467)) (node (lf 119310502125765) (lf 981886979388424232) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 122605479067668) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 7231871351402665394188) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 7969795161945964691476) (lf 2483134469)) (node (lf 1333096278779002888) (lf 1008926172962832400) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 62127843434573) (lf 1008926175378751540) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 120952655151160) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 107214463729704) (lf 7969795170742057713700) (lf 13624369291)) (node (lf 12148170901) (lf 1080973869248479256) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571270) (lf 9150566955237920948296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 122610042896472) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946361877) (lf 927848738104918074) (lf 9002812842170206535722) (lf 1946361877)) (node (lf 680003) (lf 1008918477186629660) (lf 680003) (lf 680003)) (node (lf 139103322218701) (lf 122604673761288) (lf 139103322218701) (lf 139103322218701)) (node (lf 3473693) (lf 7305793433487435923464) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230797) (lf 900799095143333904) (lf 134148204101688) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 1117004865827602472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 81371108990996) (lf 16577781959) (lf 16577781959)) (node (lf 3539277) (lf 882782497342423052) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1105927) (lf 981891930814890000) (lf 7969876226739257507860) (lf 1105927)) (node (lf 164933992267788) (lf 981870486713761816) (lf 164933992267788) (lf 164933992267788)) (node (lf 102158438020456222074355730) (lf 1008916279908171830) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641205941) (lf 122608700719172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 702640716170477700) (lf 131952334995496) (lf 7969876235535350530084) (lf 702640716170477700)) (node (lf 100617260679318) (lf 123159664312344) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709622509769) (lf 9150548943038434689100) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056879) (lf 8117197971152999383048) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1135017068199903304) (lf 9002956957358282653738) (lf 12282159251)) (node (lf 1026932878448541828) (lf 1135030261869674524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1827031) (lf 1099000913752653832) (lf 1827031) (lf 1827031)) (node (lf 3260711) (lf 972852292208951304) (lf 3260711) (lf 3260711))) (node (node (lf 516111) (lf 9150287701274697891856) (lf 107759387934788) (lf 516111)) (node (lf 1679437) (lf 1135026961187029032) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 122606553006116) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 909804095912099852) (lf 3490133) (lf 3490133)))) (node (node (node (lf 22541129293831) (lf 109964249595928) (lf 7969939277134040809492) (lf 22541129293831)) (node (lf 1433745) (lf 136347495235608) (lf 1433745) (lf 1433745)) (node (lf 6241804309) (lf 7527172404258653405242) (lf 6241804309) (lf 6241804309)) (node (lf 16577880279) (lf 945866978798223434) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1080959579020197934) (lf 8117540260117842952228) (lf 13892706439)) (node (lf 94300641405253634983526424) (lf 819740897712603164) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003542139091) (lf 9150566958536455831630) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 738665109437841416) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210760) (lf 963883583041880142) (lf 9002956961756329164850) (lf 84628054252200188107210760)) (node (lf 7896134315035445444742) (lf 981883680853491752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 972854491702034444) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 7969660049559096819724) (lf 3326259) (lf 3326259))) (node (node (lf 417827) (lf 7379508356586416799760) (lf 108858899562566) (lf 417827)) (node (lf 59928820162573) (lf 9150512897748741242926) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 1004423674323501094) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 1098955282677858316) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 6567806583544469602324) (lf 1597575)) (node (lf 100617059360903) (lf 8855355968876922372112) (lf 1098997064119550032) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1008918478797242420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974511) (lf 1004418177570586674) (lf 1974511) (lf 1974511))) (node (node (lf 109960827576452) (lf 918841536836894748) (lf 7231889378995314442276) (lf 109960827576452)) (node (lf 1482805) (lf 1135007169977434136) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9298077857433082495048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 972892974609006674) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 9002893904764476096550) (lf 10134659219)) (node (lf 1482909) (lf 1008906382558543900) (lf 1482909) (lf 1482909)) (node (lf 68725718605853) (lf 9150666044325327929434) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522833) (lf 7969759126551875895304) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 136354475565176) (lf 120952453726264) (lf 1286173)) (node (lf 13490512009) (lf 1135009369000722472) (lf 13490512009) (lf 13490512009)) (node (lf 16443547845) (lf 1004411578487455764) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 747674511205515276) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 891794094777892884) (lf 4630814725)) (node (lf 129204361715851) (lf 1135030261064368144) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 1080987067951743028) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131123) (lf 891820484734795844) (lf 8121131123) (lf 8121131123))) (node (node (lf 1946263563) (lf 107214866432040) (lf 891802890870915108) (lf 1946263563)) (node (lf 16443154597) (lf 963882476215304216) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 1135030264822464584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619436) (lf 122610311331932) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 99516339626131) (lf 1080971125435793466) (lf 972870983906426922) (lf 99516339626131)) (node (lf 1728707) (lf 7896134290838605381660) (lf 1728707) (lf 1728707)) (node (lf 1135030266232520908) (lf 909801897895477256) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3408159) (lf 7969876220142187741192) (lf 3408159) (lf 3408159))) (node (node (lf 14832345237) (lf 981863889643962384) (lf 8117459212916736180292) (lf 14832345237)) (node (lf 113813212455051) (lf 123159127375912) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175128777) (lf 1004393987374891044) (lf 16175128777) (lf 16175128777)) (node (lf 3178833) (lf 972854491232010252) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 891794095449096212) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 1134992876326060056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 7896125297933001785398) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863540) (lf 122608834707526) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 918820095354028164) (lf 138549404860456) (lf 891802891542118436) (lf 918820095354028164)) (node (lf 1107986125593821334) (lf 123159932780568) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570696) (lf 9298140910026889052236) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007711) (lf 6567707497755597504520) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 963882481382768716) (lf 1098971775352274986) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 900815587817930792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101313240) (lf 1004392886252634124) (lf 15101313240) (lf 15101313240)) (node (lf 3457321) (lf 8117513223126915891208) (lf 3457321) (lf 3457321))) (node (node (lf 1269903) (lf 819734300642836496) (lf 945863681135755332) (lf 1269903)) (node (lf 44535388921869) (lf 1117024657037197352) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 1004421475165995044) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 909804097791148044) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 117658683621400) (lf 972858890620960788) (lf 40133852274697)) (node (lf 16107552912) (lf 981880382318559256) (lf 16107552912) (lf 16107552912)) (node (lf 6241853509) (lf 7896125300132025040954) (lf 6241853509) (lf 6241853509)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361898505) (lf 1135002774548742190) (lf 9003001990056021557284) (lf 44531361898505)) (node (lf 11585104751532957909018) (lf 927827290380107804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003542139035) (lf 1135030265225117774) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 7969732104954111623176) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 1080977173353726030) (lf 1098976173398786098) (lf 3959660571)) (node (lf 1646665) (lf 1135006070465789992) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 76973062479884) (lf 1925315) (lf 1925315)) (node (lf 3211577) (lf 6567779557548658819084) (lf 3211577) (lf 3211577))) (node (node (lf 1466531) (lf 8043591143241168617488) (lf 9003002008747719229510) (lf 1466531)) (node (lf 59929625468941) (lf 1117015864568119342) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 882798991828877354) (lf 16175194343) (lf 16175194343)) (node (lf 3424615) (lf 738671706507608084) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p40743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c42e8535b89a6131456b45ff8bfe17f42c44819903620629acc5b10b994d5e0218094a61b168c9865355a0ba479c23891e0a6a742148f5847b24554d4637486d088cb18e4232534f8aae19ec1b684bca2574074895847b223d11960978464a69b0cf42f28588a6970124940534995d22f6c03e8a3ca68f15e400f8228a52f013494b5345808a018c04a435788060d5a9a1c12508cd4d0600b801f01294cfe0218145267b006c04a5339a672378a99dc5570aa6138a99ccddb08d6377a99bc06304514cd62aa855708c14cce2dc85b50de90a1e0fb8286a6630cfc0928464a65f4cbc803847320154cbe246847b21e14cb619f84648e1f1fd4387532b8086026a994c33b073616bc1bc5327a386473c20c91d8a64b07ec2d8822484bf039412f53238bca02e4123460b8c16181c2c45321941a0304591531f96a2030451c531d89aa32ba98dc4cd099632f298cca5d0182271298bd31702da059c7b753179f7e05947bb5315988a30ec9828c489fbb3f7498a8fcd07c63fd298acfdd262a0f847e7531587ce3f767ef8fdd07f23f12989cf172042059c89f53118df21b021f4c3e907ca47a2107c1f9041d1e5e3fa8796841b168c029820c840f187c37a404b8096081a107c04b041d4c3e367865ea61b014c1054f5f9ebe3d9c23c8f40a61715d42bb86b6a61315b42b786b6a49f16ec92753078276069a217c55301e210ba982c6f90d3e17ac28d86c30c324c0e413882910094c062fb85ed0c314bd60fc82c325e94bfe19883ef0b1e0d2297ec3f10202287297dc0e10de94be60b6816720791dc64108770a5ef17b42f78ce4a5eb013c10652f381e2044a978d2f1046608c484652f1a21608bc85e458d8b1a16542c891ec8b1b436c2c690dca5df4bbc8eb859324494bbe2c6858f23b14bb60978468859b0cac1664087806a0d2404392eb89d61e4a974c0350691089e0fd806f04d2089a973d1d307fa3f92972c0af079d4b8e2ab92550056062c0f4476d906a1db2399c8290e651a9633582ce81c31a9c352858881bb037400880e0a5c307ec11352df815e0f42927c1fb249d4b7696d91d725a2471296dd2db07ca0f8c7f452dba40a0ff47eb52d98bc20f441e680230d5a162296bc22f21d93d3e79d8f5b07c63d3a96ac1cf020d4b4e0c084f2a5a30fac1f18fc6a4df156407c926ea59f02bc1e952bf9e763d6c1fe8ed2a57b4af48eb83fb1fd14af61fc83ff1f8d4ae67f3922107fa4752958c59d255f012c10542cf8656084c2fb825f03a60b3a956c6a303120bfa953c6b3254b17f437a52a18aaa1ad437a52758c7204bc14c47a98b4e01741b1470d81121bfe3a584eb90461c32005c59d218e46bc00592b1255a3efc71a824d254249d495e913f221e08bc797804125720ede08880948017166c8c491af255e16648d892d122c6189496787490dfe1ea43b8859b231216748d78331218e07cc2b985710ade15b495f92a708f24a948d2919908ce176427583b700160294144913f05f6091a968c59b231216742cc91af255a3efc8d88491208e0adc02481bb257e052a967c59d0b3246bc9568fbf218e46c414f82b30552411c8b192cd82464b2a958c59b23121674863803f03e616648d891af0b1615cc2b68205049a4a8495852758ae615b412692a124ea44fa965c0490376050a964c41923394b1e35486d0a54b12442458479208e46b48d2812525494b163cd8790a54b15c42b7847925494b0e7df83f123394af62b9856d049a4af2960c0410222036a95fc491208e11e409291a4a57b091c89f52bb81ae06bc0f452b980c2017c95bc30903d14ad612d80fd0c2209fa958c2a9256244fa959c5730ada0912958c2470606458a957c3ef23394ab612890c6a55719fc0af82daa55344fc7df824f235d4a9e2ce90c7254246ba952d1a509ea119a951c7a910421e42950c24d04a244fc0568fbea53f00640088098a53b00940088354a53706f40a252998b0615bc94bc40906ad4a5633f815f09751c963a688010e494a4e34986f4a52301341a9528f82a619a4946c17725171a3c944c72f0fee2072943c3a701394a1619581510cd60b3c3478779106a2052941c6a90a1905362ce8208828f05340098146a50302b406b409f83f207f4779409d813e003c04e455f8aa6157a93fc6970de949f619e85e501720f4293dc2bf209949e619c83a106a949de056927584c20912939c14324e3048408f81e8a4df1834217526d8ab21834219435186720d42924c1ff057649223adc559085d1c26384875aa4d71d643d1c7f50f4549a6130827ea4cf18442e7526590421ea2930c33906ad1e6e37f879a8f9b0ce4930479d8e021eaa3c1c7090f051c0e38187cc8ee71c0c3b947018e021e72931c33906a91d564118754a4c3167c1ab420b83f2082a3a9c8210ea5497e0fc859d041549760fc820ea4b307e492c525b824a052a92cc59d041d1c6e405871aa4af033c0e1525582b20574015525382b6055c01552518d520644286524f80de08a20ebc1d7039e1a8418086c3249b1e1441a88248ccb0304081465f8cca15bc32f524b83f609b41205249824618bc14c5247a48e466c1fe9182a48f0fac1f2918ca48b122c23991aaa4872594920c45512c148fe21d8ccaa47b110c21a8a24a477110421b8ca4a473019c03581e8a46b013491a52378092052a91ac40506ad) (q (ReplayFast.packedGroup 6 0x1ca27a0cf4104a94a160f58537184604dc06181ac9e832a4458d8eed83d6157c2ae84c109ae14b46198c3b026e054c0c08455034e1cd439887df0fca127c36d84f084ab31049b88254839f073c180483da6fe026212acc41250a2df454880831e820dfc624831518160954502809d107a0834025820924b216840278eed0a72308c22192bea71b060434f92d388aa13c295cc5f50c353d9e38d810a9daf3c040258ed69e832c6c62485251882312458d928506fe3d0404e827d04ee31145f3855d0df217b42fb8615100a1d9440082590d86031c34f92d29e83053495c4eed9e823d9c2488eeca66f16c499b538b8b5e17429c4c10925b2186a9c3c1a9270b042c9c1c71b0e6d4e0634f84f0a6ab013c92c52bb882a103c1dd8542a50b053495d8c1718924a149aa937118814dfe02f806103d14dc6289855ca6ab0c546058255140a4d54620535f8e0a1d029aac4d71866157429785391876308c40880c50be21fac3b38258907b3c040e08539107a3b2a12ac27d04aa1be462242558d4209dc13e8be7188a08ec2f682550d861dac4185301820e186496cc71f101d4aee60b92d925754ba63008430a5b30e9c94252d3984614ac61d52d18082035c95ec01901294aee62492b995222c6c5be8147026e3b6c03e8a0504fa31142f6900ca54b084c845528f86ce12f2942c55f188149de0738108907f011492c483d818a308a41dc69f187520e60978639053520de007801b029520d602492729067012495d482983f64dc2043c331010d1a9617486a4904f13349474823a0ee4d52410c6f92601206e175928490274af495c466583da1992408c54d26bd0fa61f583e890171a9c9524357867a0d5a12fc32d04bd1fde19892e88feb153496947ed87ba4b423c7c33d25b1115e0fe927684bb0cb412e43b9866a0ee21aec33306b90d8e1998362843707d410d421983ea086210bc1f5042d08760fa821c876b0cd41da420583e60812144c1f705110a160fb828486930cc41a4435f86660d7a1b0c33306c10d961998364866f0cdc22b44f38a9a13ca20fc551083d13be2a684ee8e471e3c391476b8f1e1daa3b0c78f0ec11c7e3c7871e83b71fdc0ed47d78fee1f5a39cc7f70e711ed63fb87b48f1b1fdc3f6471d8fee1c72397c7f70e5d00363c6800c8ea31e343a847118f1a1c423bbc78d0eed1c163fa87049013202c404476f90161dba3b3c80b0ecd1d7e405875e8b53206c2d4411d903604723eac81b0fa91f7e40d87de8f4f206c3d348019052209a3f3c8290fcd1f4e41487d28f6720a43d9478790521e1a3b2c8290ec91d1641a87448e2720d43894707906a1c1a3f2c8350fc91f6e41a87da8f7320d43dc4785906a1e123bcc8350ef11ffe40088108fe720043f9478190021e023e1c8130f851eb640987ac8f83208c3e0477f90461dfa3a1c8210e851bf641086fc8f8f20843e346e790761b9a3fec83f0dcd1fee41b86e68ff320f4373474790721b9a3a2c8330dcd16a63ff85a88ad31fec2b447438ff215a23a0c7fd0ad1076e3a281da8e7b1d0c0ed47238e8e076a390c74103b51c4e39e81da823b1c8c08e47078e420472053c713014d0036383800c8e0b1c1400646fd8dfa00329bec05124c10bf619482fc85ff0ca417f430186520c02278c54d09e1127e2a7849e893b153c24e44a18a9e1282210c551084148fe220923e87670cd41d943b1866a0ec29b4c1fd26d10d5619c8354a5071554941533783f64cda94bc339252d4d360fe934ca6870cfc9a1404b83f2012a972c33d25c94bb631c92eca59f0cf496752ad86524ab20a6c1f902994b7e19e92de8f530ccc3d45299809a4a62948c33925214d9e2cd9278a4a314d4928420983f20822219c559086509060fe8240848b07f4122424383fa090a91ac33d24690d4e19c83528a131554284434f86720d3a1eac33d07a90f3e19e83ce879b0cf41e6442d8ab210b2215c559085510c62ac843088c30cfc230422983f608a2112c1fb044908ae0fd822a848f07f4123524b8162492a14ac1ff05290a660ff829888d30cfc2344463867e118a111c1fb04450dee19d837a897f155c25f44bd8aae12f225dc55709750a760ff829c852f07fc14b429b83fe0a6a124c1fd04910df619d837c86f30cec1bc437586760dd21bbc33b06ed0f4619e83d087a70cf41e94467867e119a25bc557096d12e62ab84b88a231554288450d8aaa1432285c5550a15143e2aa850e8ab7154c2ad455d8aa615729a3c33b26cd4cd619f9334a64707f499145878b0e4d1a97ac5a125e908360fc820ca52b155c94a527583fe49d29bdc0510f994de6021933d02854dde2cc865ca6eb06fc0a3472b90361caa9b9c1ed018219940e781a2a6e316c411442278b76089a9b7c5ed1e651cfe39f81daa6db404c80e912f090e447a895c5990b9a15dc32e47e18fee1f8280bd01722554dae13e8a04a6d3098c05882448ebb1db43ae42738dea09cc0f4536780de16ec1be51db802e15c410551198af2007c9705077a0ee11bc244848520a941de83b847d08f2415a83bd0770922476a232c33f08c9404e809911b09224062809c489090a404a80bd367202e124488c536788fa11e4809536583f216c492f800f04514d8e0bf81a6a6c311f48ee473b8f1e1cea9afc1890d461154278532fa65e4354800847721b10d560238354a6bb) (ReplayFast.packedGroup 6 0x513606181ed0351512e0ee8510a89302cc054840ea88f00cc1198595055e511604586ff8dfe0812a21d28b02e551060cd86b50a1950fe07580ed005550f60bf86a105fd50ee1e18410a87308ec9de543782a619a424f54358a4e3102a19c7870ff550c653c85ed14e950be2fa8614a63b494c015828d05b54c6e799816720954bde97b8d230be23382264d31b15d22ad42648ad6a6374c6c98e8d10a85b4c8c0fe8511016a0654123857f005550ae2f686c6a853057c25f54278cd21a2aa12cfdd07d2472c1fe9210a84704b409481e8a84348347f883e523c9507e2f78aeea83b010c0a24cc1947a10e467e4a2994525074660843f1951507621e84471a0128a65208a290876285aa0dc1910782143a9e5c07f27954f6e122860527b550666908a3d087e33f2a0bc60d01f210c260bc23b182d50560288148a8271a8c5be53078c5e19822eac1810a324c1a2e9c5d30ad61752502c1ed0e3a1ce4502473d8e7a041aa08c04101ad4e169c281a2a81f016410d540d80fe05daa05c5e3048d502609a81eb034d501e34f86c28ef71cbc3bd4f679ece06b2a02d3f3034d500e0ab82d6a55b0a0c956540182460a529ffc15f0979075e11d81d6a7fb0cfc19e850aa7f74e3c0d153f98df207b42f680c126011ef639187bca7ef077c3ad53f5906206a29f9c7390f1531060bf86a1188206a29f8c72b0e414fbe41886c0a7db012406b53eb830213c29f4c1df0a1d4f9e0a98c48a7cb019499553e3a4e205229f0c04326fe00aa9efd37f01294f760238350a7b717943ad53d98b6e0dea41dc6a910754f5e39981a8a7ab010c0a453d38ada15f433053d18b420822959d259041200449595299a0e64894248847d23ae485c026929906a2135c23053cf8b3219829e6c13703494b8e22a84ee8527087c149802a831b033c971418b8316063401553cb82a205da38fc71f0f6d4f263169330a78f07a416882748e7b1c6c39e47bb8fce1eea9e2c6770de94f0e1d685fb083d18ce31986f4a78317ec12e53bf809e49729dec17f0d420c029ddc34323894ee62cf9262a76f08ec18053b580fe04229d9c19110754e5e0268350a7071d443cc44f38d460eb4279536ba4a60b7296cd2d9020d4c5635a8510a5ab04dc0b94fa98a92143a7d3c04901b13d9e39a872b02e53bb63f2873098931ccc39f4c418d8620c639d8830987709447d34c1783121a8c1804c0b9f5209448ac4be783524e0c0834b7d831213ca12ac25518812c6e2d88a9180c64b82502d2d5035109565f3825516fa0c8c58d855d0a26302c60b827d140a02047b38a90984716c49704be798922f9c12a855d187614e40e08c230be209f450280c51fd130ee12a855d0a262f9c5be8b1b1dda308c29593151876305c13e8181140a07b404080c1270d3bb658d855d0a262f9c5be8eed140a030c0f6939715221c5c09b873303593bb613e82549867054c0bb4be797ce4e746118be704aa0c8c9b58c0b9dda2c6a5f3cc0b184609545be855d0a2614e42958b1b18764c540c08c1704fa28140f6808104f22f9c06080e503524e0c0814c0b989209542af855d0982144c9b584d727662a4461983150a5e054c6058c3b0be21a8422a88110fd21f943ef8825093e1b54361536b982e110c9b553b3963609542ae85130abe13045be84d7152230cc0f58153026e09f450280c300fa06b49d8d38f02e14ebe0c8850ea75b17d420f51d188fa47429d5c5bb06f54ea62f68616a74f077c08953a58302147c34f84f2a7471e3441753a1a73e1b0a41dc3bb0a1d095612a883b273a31029cfc6dd0c294e7629b855c9077095441d8c2b188131161dd926e90431a8441085f70476073e401876d0f0a073c12e41d78d421b0c0eb88250eda0972615c5390ab920ee6208c2b188a095462486f90bda185c40288010aba144c295883b0d8530ae58d8c4504aa31249ce8c170876111c6158c41140a1574289852b187606042f6869f0df21b0c417882d0f1a20242798615075617cc217539d9636095498a8c40a737066c35a850ea7330d9c21653159892157c548855d26e2135c0f5852b262a30cc61d87310fca4e3298ac52b187606043b2c137034d18761b384310dde12f212ac255262a4e6c5be8c45182e308c22085ef018e185c406871d0c3a28140f680810215187618b8c0b188a308c2f78c170882185c402876504ae08ec9cc46178c3a1b5c30b53159882308c12a8c17188a110462485eb0df2187440687b5100a20049ce8b1b0a421b0c36e93150a5e48829cecc45189217ac2208527018e10061a1840084ab0954620539b86462c6a9ccc27717cd095612a8eed27262c6a9cbc10b00fa2a42776d3711dda2a4212acc451846312437c85eb04aa157c9b884d718660c5460586a10d8620bc3c6881118764e56297855c84ab31146118c490bd61be45be8b1b0a4e2a440f58255140a030c222807d02161c5c38e8801101a3b5e36186dd0c3109565be8c4916362a446228c230bd609540a38137018e3de4825811104663bba12ac25506463b5a9c9c53b0ab93b5e76b8c40a72316642e8528582fe06a27a0c0af01bd3b5e9b88a91163609545be8f41182e020c9c88a05013a3d9c0608ed69ecf07ac29b928518461cdc22180c31ecd4e4612a855d03d614dc2968c23187604dc0c081a704fa1cdc6228767018e17bc12c538f8e66))) (q (ReplayFast.packedGroup 6 0x3c141c290e4abeb0e1486f55f380623be2af8c309048d57be1ad84a0abdb048c14c55eb83820372af4c05b2bb9579e0dd81432bcb008406b4f6783d63d9aaf1d42308d15786335868eabbb00d4aee55df873e0194a7d55dd8112576e97587f6abb3101c96f55d79032201a137c26f0c1d57561f783f71f05574e05680daa9bf06f4a6f55d18082036aae7cbb50be22f82ae6c25b2a9d572e0328378ab93189408b8288ab8f045cabb55c58e8a205434555c380320912ad9c01b053953fea8494fea95f1334a57429383fe0a4aac8c6772b65530611894c0a94b0ab4a52542b8df250aa9e5c1ef2795562e0959590a6b74d6cac555c182225042ab5c03b2ad54f0e07493c289e70624279538d8a324e32addc5972b7554ce2919532a83714cca0d483b8a6220ea9d9c533276556fe022925eab7b03c497452518aaa4942addc03f0691423684c8ff909224232adcc04d080a3d02adbc4f507a556d602781bf057a052aad9c5850b064954015836f097956c61df80f5085956be032839d26554ffe33f93feab5b166434c83a726b956ae2d585ad0de9535e11682a129ad53be2d894eea8e7166ca3942cd8cd60b32a29d5a328a556a60c8850cab4f0ab41588f04ab4b01b41bb51bdab4a0e3c1c491bcab4b3d2c1c08f3eab47568c21e844719f5568e512843b147556862ee83d4ab3f16cc1bc559d80d207a291ed23d143a10f4665559bab3628ec2208a1cab37111c2218ce0ab3332fc2688aeaab2f03b40f455959da6564e7ad82511df95396a7282a7056645d2a72d4e520e940c681882a9054e418a818d031056645c2ac8c1e12b1f18cc14d48818ab203c40f4487f90fe22042c4558d8a9e3442ac5cae9098e3442ac4c6050b11561e295855cab0b17b437c8618ab0718bc32d5581816e13f41e9557f815a091aabec6eb0da155ee06992f2aae711c424484872ae6396aa85d50b1acd55e674395231c2555de3128286aaeb131c6575573aa12392aab8c1bb269555be1609552aadb168415f8208a84f509c3ed8814aad70ab4102556984c20902ab3c303064d55962ab8555266a118c2b795638026498aab0c437177d557e24784831d75557624184771d41527e018949eaa73155c2ac9538aab70e5c3de555983764fb2aabc37f24c553f6022820a83ef1dc40fb87430512175ca7e55558082044404c55538376051aaa8c0472a69553e0568244a88b0164a22550faa1e2a32aa6c0632a9701041db4d6d809a498a6b0cd612a4635b2aa4ce8309da3aa2aa3c04f0415551601080110289550e14f81469c1f09441258e0eaa831064a96553f893638b2a9ec043267a0522a9dc1bf0aa61554a8d53bf857a168c9df55399b7e4d1c6e647bd8aa6155c270441f8f7a107aa9bd50d1c9554d6031809aaa67154c2aa851919b554c605e840ca9cf18bca73552f880e4b92a96c05d0b4e0d82413c2f3104d54ae2b68246aa53154c2aa84092a4f07042a055258bb20f9c27683b0aa4715542ac9521817217941ea551f8c5e0a6aa8ec4032a2d546e3678542aa33006406b49bb820210644dd55178aaa15641e783cd002215b4930420f8b42083aa8ac5570aaa4bb2a89ca5915be147c57553c181d24f02a19c5530aae2b5a956c6a328664ab2a88c46d2a1a35d2a87c4cd185d54362ab85552a0d542e23c8d74aa1318b499a5507824a118aa82c68309c54bb619f92ecaa070acc102550180ca0dda9d5c06f275553fea11932ca927524c51e54fd85f6091a790c05d04313bd61258f209dbf3b7c15482ab1db53b7e76f82b31de953ee2d78378a9f30c0c99154f789ba157aa7ac6a90a1153ce33d8588a9e315d497054ef84c24b82a76c011048953a6a7486f4a9d7064428854e989d219cc27054e786060a6aa72c2a92065538e05185d907d60ed2a70c3fd069150a633f9428a60f0aec98354df8092052ca6ec02101bd536e27a9342a9b3166433141db83b61fe2a6bc2c905ed52262039488a9ab0124a69c125028953462b6857d0cb5533e2cc865a8e131c243cc54cd8aca0a1aa65c3d701bd53263a98218a98f004c01080daa98b006406d54c38d32196aa60c05902ca0212a5fc56f0aee174294dc04925351f8e39187e3286d52f63ce83b4a977003c93154b98c5a4cb2a5bc59924f14e0e1029383069152d60dd80dea9671a642e547418f461d02a58c00f0415523e121948f048152be0a99427295b4a240b954ab89ea1182a54c00f0291529e02d808aa94b00ec0b282332889528e2be865ca943003c00d8148a93f016c0b2808aa93b179405c8248a9371f843fc5497a92e3352a4cc5db0769525e67184cd158552560079260a927133451741db8aa203a40ed5491a47a329421c8a12a91f15d400c822aa91b05b4045548b8b364df2a44c4f5259d521e251948580ca0deaa41c3a10ba552062cf9296a8ff1d343ff864ca8fb0e841a7547b8c5a196aa3cc3a128ef166c1a75475825e18e414e5473874a011c1a952918b360e8494854718b3651be0269260a6cf01449b3546d848609042b68011041551ae027925ea8d318b49e75467837a48daa32c0ad0481518e2519330a8c3128c1cd945f8b5e0deaa2ec59f28b70e8c1aa5459874a166c1aa54578c5a4d0aa1bc4cd286d515619486a10e89514e65d8ca5087e284a319c6370c65514635086c2a89f410c8d182b32185) (q (ReplayFast.packedGroup 6 0x1c32ba8d00902ca431a386c0330e1a0812975c7f7006a4baaba7d22d23ca47b423791dea45b5d3c236848524595d3e9188479244d5c4e0ff97129f33016c02c8f98ae2318e4b88574d80763b8aba5c59104095d262c7858cae8f0164b7957459e2e093477b5743a272093485e574180b60164890573f9f820f7c8cd573d85d65aea9e0d73d19c51e263c4876f27815cf62698ac2ae77508c2315739802a008c06f573784764f02b9ad23b19755cce83c847920b15cc620c8948997b32f455a84cf15d15cbe3d98804ae5b07ac9e655d7abae1852b95c8090c295ca632a869aae4f0eec216570781960344929567583c6044aa12c33b06720ea29e5c6a102fe3f76b3a86c29f535c1c14e42ff832a3ea2166c2cd039a0bfa1f4cfdd284a0fa41ff83fb23991c1626a93ca82fb05f43825725907250a2b91c05d04351d962928764ae4317aca28571fa69e1622b8ec367097d5c6e29793aeae331454b5e5717887233eab8ac8010d795c4eb83802aae2304bc233570f8a5a1b42b86d1d923f20e147ae436580ba0d92b85c041012d32f62698cbcae13005401180d8adf73d5cb7d919cacf31bac3779678ac132ad421d8ace8de71bcc37782df03d25824b83c6f3024e5912b82d00d055642e2b81c62f05315c06078842cadff0aa481c56fd886e2d02038c0ed00e147ce03596e4a37b46f47ab91d3070a47cab7dc16520dd5be62cc96a8adef16cc1ba56f58ad65bd2629c15302a2314ab45d6972d15486e4c18955086a25c290ad1d3242a11cc90d56f58ada183ab79c58f2bb95b9637586f32dc95bc62ee83d0addf02ac05481e8addb013406b52b78de65b4cb4092b6add704ac1828294add3177c12256e7816a07a2b72d33304555b8e91882af21f15b860d780deadbf296409d8a8cadbb177496f56db801e006406f4cbd89a232f2b6cc15f2d2a0b7ab6bc0df00420512b64c2eb2d915b1637586ef08b25b12b60d6c10e4d5b5606e8fe8a8830cfca208998ada7177c121569d82a619a426982f12d395b46334815328855b3e21b83ad24095b360308160ad931bdcb6456cb8bda17bc61256c983d6134c09b86412d754b560f592d4ad8f197c91856c5852218ea818c5ab0b9d071ea7281c7071240c2b61c12328cd4eee21a93baad83060438956bf8aee15f430756bd8aa213cc35196b0ad77054433594acad730b6c16c815b25c1076e0a8866b03b55ade0fd81ff05b15ad641286c0ad67153c9c6869f2d631f9c3fd56af8b561732b56c5252d5750f40bf9404ad5316ac2e555898c125622b53c16520095a9637b86410d155a8e00b802501bd5a86379927102895a7e8d7918907fa3efab4ec1390c8e52b2b4dc04902895a6625d84b702ba0de2b4bc33f067612dab4ac1ff067e18e42c45693851e0b6ab48c2ab216d5a3e37786510d355a3609c86fb09a6191c0bc568ba4aa12f2348c2810c751a3634886d50d195a260c88466ad0f1904360568581f607a2b41c213202d594e25e9653096d5a060588244acff4cb4288567d998a191c60c567b99d6191c61253c389e61eec9e156798a22077425f56778d3e060436096759062069ab39c64b04a959c6a1c817f0f0d59be32590868f0f1e1c39f47d78a420d0c09c864b0d8a125c3eb882eacdb148432586c68dff031c37f47d38a420d0c09c864b0fa605cab23c6f70c82591ab35c0c7026e598ab34c52108011f4e24b87d30e51599e09b81aaaccb14d49d7538fa1661a2a0b7d38f02dd52b6a56868a97eb0c0c1214bf397e610e45fa56638be2149c0d588310d8d5986010965f803603eab2ec4d70abd596e0af82deac27055424f4b19826e04e458c52ad86564ab2a72d4e521de401415590b4838f071cb0956598626595e14e82c4acab0c5c190829aabf757ec79055e188aa127a0bbc15105d605dcaf0565382b2119ab28c1510599593e2878509032a4cb29fdc13527f5593633484a0a167200440b5031a06242ca9fdc1eb27f605ca37fc1350355021637f8084ac6f58dc7ad564ba4e20582b24c66b05d61a3ab23c5210d8d4fc69f88172ac8b04ac0f4528981e259120bbd28902ed591605580af1102582c2165247a48e3f047db83e31f750d962d38364ac8705dc944868aac83057c16e563f807e0812b1ec8190d0d58ee00d8096ac73133c32086909853280c21e8c28ac6f475c1c291f69e43169c7905635a30a3cb41c29190a29b451c8a683851e3958ce0959608ac63508c2334edf83024fd4a0341c784023b7c77882a71e4907161d3809a835b0c0c16241ab835607140d641798d222074397817582f2071c0ba559fac3201bc306959eac5f00041a4562d8a22150ab15c06b045158a61558ffaa167439480182ab216557fe05595feac4f070420556258816036ab11d57f062a4a02aead5d521b60fc47c756218bda17bc64f561f8a621b42b0ed61d2c3e0e4c1c68ef8ac3f434c1c88efcac3b3bfc875838f21ad5846b088d20ac37066c188561980de4b82975d2eb011d585e2f685ef17714a2e335928b2795585602c95dcac273b7c78255f59dfa57d4869561189a62b9ab07c1c101ad58360cd8191064d582e03684ab06f55826182829aac0f1c2c0445605848a580e0088019013554660079518ac030c0cabf55ff836a035aafec3e30fed579e02495e6abf71d643d187a8abf302ac0da80deabef) (ReplayFast.packedGroup 6 0x609472c8051299560962a8854f305237a42cb98311aaa6094c138e6f00b60d7c3cd8791305e1fdac19c5513065609ec179827306a3ae2c13d8291bd260c46aa98271bf601bc19d81fb304a15442a695bb0f221e4c93287c1089604046c18049306e00ac05080af07663a12c1bc12508da3ab2c1ad8291bd260c46aa98271bf660941cd93ab305e5fe430885d31c7613641198ba8b06360c4c178043305237a42a895bb0f221e4c3cd87c1089603f404a85510a9e015c032835f1cdd60ceadd87958f2a112ac17c3ef1d895fe62a897f8b05360bcc145831871a0e0475c95af1cdd60bec1795bf1aa960be01c83f10aa26094080844b0f821e4cc16d2ff1d8960ae0de8f40b0534ac46c15827845e609c07e81011b066094c149383053e579ac14c3d707da03740de8ec0b04f165cc12822f00b25d54aee829f07ae0fc41f68d8329be3b02c12c38f072639649b38eb8b047189c1435821805e0222c0fc39908065c02c0ec43f184d5246a488c98b0375b4ca4e875ab03314b42ae58178ec2207ac0ac64f0ca65622c09c6750de9604610185ed21954a2e26a928a904f07bc03e8826b00f01bcc03580f8b8616f42c4580d802a008c06d5239a47208aa858d0b105660aa4817580b93ba01fc5315809950a01f44fb58078b760de2c02ca1900fa2aeac01c083010226cac00c67b0979502e185940aa163400415590b0afff15d42b685d0a89b18cc14b53bd82fe4ef49f9944cacfb59ccb3e540582fe50149de57fdace626b4323891aace71904b3946318c6a18c437a50d588ea4352878c47921e15fee245849120155fe6add879508915fde0f581ed1371493637b86a1277a493436057f5955a283403e8ba088a311443cac7c30f295fce31586290de95fc60f680c1035116862d08662afdf1aac18857ed8d3e145c35e4e359c6a07a2bf5c5fb2fd3084c12f57e78ce219bc2c457e58bea10fc30c53898bea10fc9c457e38ce60d9c94781e3086159360a984cd2c995f8607c860d2f8649baa06c1ef28195f7e2e085c701c15f761b39416ae2b1becbed86150dc21b74343855d102e144cb8a57db900e201440c88010d0e1b6c35f57d9ab7e044abebcf6b05563dfab14d62921355f561018258896312c4036837a811f19cc25e408d811e000404657d3857e083abe8c4dd0ab55f3e02697cd8b36498abe5c5b70de95f26ad585caaf8b191cbe257c78ada0f522d1c5a324c55f1612a864b17c530a60fd8274981f005400e809893f730a460789f7087627ea607c447087e303a614cc2918295f0e99182748e4b01a41bb461b8df6186a09ec03b040a1c9409e57c1867a0ce420557bf8c5a1182bdec09900be019421857bb86ea0dec034875aaf73019404c57b783da030476f435180a20d42bdac5e107995ece2df85c501c15ec62e185bd01c15ebe1d29550af5b16bc1cf85cea5bb0cec96e576397a22f7428f8b02a98300c4a60426f8bbe09baa6ac1bd29a95a4e33c9692aca30bacb2856658d525992b20c67f2c8158662dd9618a8371ac4a0d441f8aa2107a32cc6592ec5567e2da959eaf570fdc1ee8fbaa5bb16cc2c44fdfa5ba1fb63f68fde9f833f04bd583ef07ee3edabd5cfbd07fa4612bd4c24f22793f068d0918d07e23f02bd3c2512139460e1ee9182af4b004c00d809aaf1f267c44284cd1311427e2d5859b0b9d30ee61d978f1fd2092c8764f41880e3d027d1cfa304a2093c84f4fa39f4609347c14fdf9fbe0f7c1f891cc9fbf3f3c1ec8fdeadb35b6494a57a38b56183abd0c75f0e595e7e1b393feaf3b208c83b848708da41ea91fd23f2f2e3382bcdc44117b15e6602196a0af2f48fc21a8cfaaf2b16cc21195caaf27018cbb857918dd61bbc25f81dd0a194e0e2cb803f27053f2623e8fc8a00f401cbb6d76d201d401e23c8491200d5e0e5ec9561aac22ecab41d6831751302e6059782a5af4b5c779578f9876454abc6c3ad08aa419a5cbc18102fe2e5abc5c5b504495e262638bc884df16d413757878b565e162ce85cea5af42741278f8098774b5c1268c3aa5af3e1c12790a29e271674b574f039e26432c96b8f029e275e1496b822d1e255e16799822f22254b5e1198231212d3bce8658fc10496450a765cef31d95302e60590a7049e3e2a7e2d12725ae3d6a779c24f04a23bca3f6c7ed07ee0fbc7e25783a2b23fc412590f8af0310dc67e577f82a61272bbec14505895dee0778112a9330294a4c5779a15a427c23c90a49ec3122c2398f60aeef05941648a64a22b08cc1179114aeeb08c484c508f80b2016c8475773a07a413423c90449ea73d3c1ec83ef1ea55dc62da92e0aedf16d413492e0a3575dbc248847b23555dbe8c7847d230d4d7e02e81f5014a4d7a774d113049a440a771d76f1dc63ba423c8ef0aedf5dbc248847b1ec15dbe7a2847d1e795db623d90f4aeab08bcbaa576b87de5bcaa6ec01329b95da695183b4aecf4354800847d21b95d9622a813720d95d4e1179752aec719542e8576197422eac21b8ba2aebf3cbc863822f221d5d7621d8bbeae6b5cd464c575b92ce11044cd510da21a5d5ebad97571df95d6e11882332121443688690c3045e3cb2bacc605259e5c02babc22d1e192ec621d8bb0ad0729cc26a8bda9d9b313cb418bec9d973b341268eca9deb3b6477a8f02aeab01643864c0b849a302aba9c0590b22)))) (q (q (ReplayFast.packedGroup 6 0x14a4225819f01fa03720ecc0af000200c40ec8d3902223944a0881bb091e36620ecc0010062394472a84751c9216746e384b10ada153c1268dff2a9e115c12d8def045e57ec71f81d9090239320ecc39b09d5047623a848f1c92518c6cc40a7815e012406d40a1815e036a001c79f0f361eb43c883b300060d2203bd4d51b4101962a8854d2e3d000601884b10ada00042ce8d550f22019493280771aa234c41f78ead08f234fc6a2948904a234a203bc5130f261f043c892650ea615b42a8847904320fbc756844b0892040403b8d5d1bb252246e7407781fa1e449328ead08f215bc2b680a100ee4e0c12682b3014e35cc6e58d58814f04746d094891b550286248879101fa499475684790f3215bc05080a7288e09346ca8df9023b1f1405780ad1c05029e0f992651d5a00d423c833103a2072c0ea81d900fa4e0c12682af0552029c37e87070e4e0472050c0fd0396075439580a100fa4e0c157811d890a05ca050c54f0f3615441af81f324ca3ab42c5803508f21c44198856f0dca1b8c0e881d5288e022c11785a90bd21d0c312811d001a02846ca87c51bf335cc6e5d4db1ad51f160de93ec843315b437285510a9a076436c87c51bf660ccbfc81011afe384430a83b30762200c00380a50ac61db4706825d08ae37e411782189aab162c6aa80350fee11e497f8dfa9aab3544698803f25fd0196032848b1a9901963c8879b0ade15442a78479090a122c2488eb11d4636cca3198291cd1000601884b10002019402b859d1c7615442a7848b092211e472c87910f360d7c6e58d551cc139661f795bb25fe37846c38dd9007253546ae400180024d5c2ce8e590922361a737c25b04fd396671d80010ada09441268e590922356402096229cb312446c74e3b80021f1423c8dfb2b761e443cd8e3b26ae12446db4e3b8aa2153c02b806506be39b26fdc3ed1c75372e2ce8dca800303f42b785510a9e1214245849108f237ec1f7983308961efc3e0879b0f264bfc000835f0b3a372c6c38dd928c637726fdc0fd0b1615446fd8e3b0f2b1e541a44e3b87e20f642b68e119d7a35fc74094891d4d37ee01f87c58b3a3792258c4b11caa1f141fb83f307ba35947288e43038215b4a448e491e8201246f44d838c4615342a78337022a046494d8d988f8b12c41bf8d831c7e0e243e28d389b77044494347c59caa16746e387c51caa16746e3856d0082152c1268dff015a55fc08895c1031e20f26c1c4b11b0639246dd8de988fa36626ddc4b11b06392472a859d1b8e0dfc2b6858b27ca34e401982511aca36ec0378def045e37a43a48205049a0aa46ff96011c2d37a602492651d5a390c23a982b1ca136ee2b98571009236ec01580ad049a37fa6ddc6230a9a153c08a8123066e385c3e787cb05521ddc3d682891d5a093417d8e43264637fa6c1c4b106fe16746e38e5509d639341c98d3900ca09446c18d6500260444bdc4d838ae615c41288d65049a01046ff80ad00551f161288d6489d715bc2b58d8289630dfc2b985710ade15ac2a5838f071a0e0427587c51a923994aef806508f23a7c2588491091636bc9a18eb10086049427c802b01ea07a23e2c56f0ad61f1469e84791a8a360e251837b00364cb23e2c59d0f8a372c6aa84791cc135566aa82511ad1355624584911cd253546ce47c58b3a15aca4284a308f237642b5948509460194aaa82511ae513ae2b58e6d1aa23ad4a4284a3011b11e4753403180620234c178e58811b00c41eb9471304e360a018cdfb1cb200c4a2c8d54806338ec6fd8e592996522c6dd855100620234224844b0c2204046c192b11bd20ab41198ec50f4a1f14275874b1d811f162cd949f1cde0e64708408d9c7637ec72c808d04664c346f4408d8f8a1c443df92651c76522c6dd8165006237ec72c94cb0aa21534a4f808d011639bc08080070732360c1d99397080a3a12762c75100620ab41198ec1ae963b1275cc0a9015e1d6a756c5510a9a17641d84e11b06a173c2d78e6e9bf7522c6dd8dfb090e3ae26fdd48b1b7600f4a65982d1bf6532c2a8854f0f221e6c1cd83a7306137eea458dbb007a532c7608eb91d5a162c1a487990ea216747628de91c7655ac11682331bf6355403194ef049a3842760d48b090e36ea756d48b1b763ab42468ec09d5b522c6dd94cb08f63ab42a8854d0a9e56443c887930f361f042248611304a60d473784a3195e14ac65658358aa2153c1ae85a50b9d60962a6854b0a9e325c64c8c9509ee1364be4571f81460ecaac8d48b1b76532c01e982ca997522c6dd837f299639641c7838d0702355475c8e6f0b5e5214251847b1d59555e022809aa9970dfc2cd9263009a014c6c18de904a23b12a45cec5304a39642cd948b1d0a532c02885510a9a153c2ec83b10f561c04aab9459306a498aaabd8251cb2166c0289556a917609472c95910806522aac8d8251cb20144ac8859b24c1564676098251cb2014419c85510a9e56441e183c1077660e44bd8cef24aa60dc75c846b1d5a1164be6834b86720d2cb8f5591ab2260e62ad9837b04a4d9c72c55919d82609472c85510a9a153c6838cf5077e4d9c0288eb908d63ab409293430ade56449315835873260c66aa8e6f3053016c1af54cbb052532c742582987ba3b12a65d8272996360ac13c3f71d89532e05794cb037a3b041f98ec4a997) (q (ReplayFast.packedGroup 6 0x153472c8e7719ea346465a8447146e03c46b44e7789b2174a72cc075080607c46e7833d000200c42a68e7709b214dc65c8e590b5e38fc1c48d392c060274ade83d49cef00042a8854d19ea180473b85bd09d139de2a689910b1215342a58bd115be18cc71492ab05ce31b231fc07503e2373c19e80010a9a152c0ef80b707a60f5420184070c7e35a4300843109520dc472c8991037239da72cc4d90ba135a66b484d92d52172c708c5af086135a62a68d19196a111c51b92f32f5a40c4218463f9aca153426b83a71a724e9c72c407583e2373c000863f03be02dc1ea807509ae136470881f100ea135c26c8dcf0c7e02dc1ea800106e2174203ac1f11b9e18fc05b83d3080e0f5c01885930aa215342a78adf1d8201cc1c787f7274e32d43c88a370e0e1e6c03a835f1ad13b062a681f115be373c31f80b707aa077c0ee84c10062072c0ea86d91d82128c096843108ce180424881710e5e207476284db1a36191cb248c372d2631b2762c00120613b060f88dcf0c7e02dc1ea81df03ba0cf400080311c7610c425483710a9a26442a58e77092211e40d98daa9d0b1b8c0e581d50db24a3273bd2fb0a8538ee3778423097d18fe0f88dcf0a9618fc2538e3b07aa02cc0f44e3b83e218fcb8884a70946373c289833d098200c42a6854b039607540f488810166109c07b95b71c7626442488e77196a136c56f8d1b0c82347429e8b4f1d0a05cc17592ab18d93a160e881cb0e8135a66b483a7020234f273bc54b07020e3c6ce8d3d024a4f8271dc4a30a9a152c26b84d90a6e18c42338013012e32e41c0838f1a7932e665c8641196d18fe0f88dcf006218fc96783cd08f215342a58d7309560fc47308cdb0702135c64b463f8c7e07c46e7833d000200c42a8854d0a96101c23c8d731c76264467a85e9077e12ac25f9255008659d46a28e59820228da71dc33d09ae136429c9545047a0f542f484ab097e078c708c4310c025aa2255c4ab084a07a26fdc1710e831ca439981a6842b12446d541f19b9e13d427d81f11bf6085426b84d90a5e0cf4000854b0c7e08f42f497c90c021bd231fc031092211e46d542159bf60f2401880011b9e07c431f84fb09ea152c24884791b563a9c1f78967042a01243a04215867a0fbc4b385e90a96081c6b9833d12ce17a47088e3b06ce0e9c10a4e3b92ce152c3a08c9900860e3c6a24e11ab364bf464c83a71a89383619081469bf700c40008dcf03e218fc96f8e0307de19161f88d7e8c7f13ec27a833d0aa2152c2958531077625ec67f849108f2192c6d58c270bd218fa0f8c4fb09ea373c19e8001006215442a581f1080614ac29883bb1c9225ec67f847d0bd2192c6cc8c270c7f0adc31d8357ab5616220f8c4fb09ea373c19e80010062152ca3e8e4908fa36640f884d709b214bcbe4954507a2180437a85e9047b0054013814483e313d401881f106ae08f4701435783e200c400084f528fa392423e8d9909f6373c19e854b07920d5c42085e90e82010c31f8d3919320e243228e3e90835d6c4a74741867a17a492a84bf0c8b108c37a463f809237621abc36709b60dfc00080310aa215342a78e491c7e0e9c3118d3900b60d7c3d08703066e046c70b81ff0bd212fc0f196af086108f66e7833d0002154496f897b19f648ec2228a25074e0e6c2f48215acea12fa0f8cdcf098200040188e0d09b607c46fd8e0283e30dfc27e84fb09ea0cf436c854f06ce50a4a0b92e903c612fc33b867b269a162400a81f103fe267c420888511e6249c1ab83110c8a18fc40d8dff1c7e24ec10a87a9047a1d026fdc00107a200441ab8dfa9c1b13ec6e7800100620d3c7068dfb1c0538362a5860129d137ee96f8dd99aca0fdc72a4dcf8bc217746ec84f507820f1c6fd80311c060fdc289854b1b9e383426d94e89c1b130401885510a9607440e586d919fa190467f925116822b3c9e6873510325924634867f0de9380e2a88ccb0a5a13646688641199d37ee00080311d4e51f423c8e549bf30e041c78e6d2bbe35426ecc0311bf23764000947d1caa00c46e7854d19b615041f884911afe06f46db4df98aa215341de8cf509b214dc67cccf70c8233e26ecc0010aa215346e78cf5077a336c1f783f728fa549c6b24dcf89ae1364bff4dcb84c258626c1c3d707e60fdc930804d1af5000e2a8854d000535ae2408e509abb56242158431015e03dc0154d559a9212246964d3f9b66122475847c78902123c6d747c38f861e7a3dfc3f51afd1ebe01c806525460d221cec39d290d01de6b58e7d00ee39da1dcc5510a9a02942ed83b88e0f15442a6854f1a0e0d9c67a46fd8c0210ba2f4c67729e500062cd80008b530dd4ae58d4909463512275cea309463ac2258c7c10f55113e05792c08433006c0a241d98a9a14cc29c8cb4800315b40188551096200040ec821907ae39541fb83dd1aca390ca448e491b061f243e084eb0bde113a224c1bf056e051a10cc1d9000200c4258856d0aa2395410c84490f7e112c07e859d1b8e13ac2038e431d5a1ec43bb81c1049a37fcabf934b05f60c0c6cc8e1721625722275c0fd2bd511262b692650f8e3ab472194891b06392210cc0011aca000410c43b3802202520ecc00103b2359410cc59d1b8e094472a41d9800200c42588e551ca20fcc35d85510a9a0764721840b1d5a1ebc3d587f30f82) (ReplayFast.packedGroup 6 0xf3426e811d000a00c42a8854d0a9e33b46568ad524de28b45fc8cd300ea14e42898537168a343409b864b185a15340e5854f0626322411d9404879b0474018854d0a9e0f3408e80310a9e6064ac38b51000a0004018807728fa255a5a8ccd70c823362516c54f0a9a154467684410886342437e8a2c823b157465480310982001426b84d9023a4e742a685130a5614e465c8cc7085e33242a681d1039607545718b51147204dc03f81710e521ccc98f81a49953000426b84d919513326018854d0c822b9408a8bd6998f15442a68cf89953187cb54411d89b2135c002800100620d3c08e8ca9198e60642a8854d0a9625946648963085612a41b892fa998f15442a696a90c0255f47018cc899530014018895700ef0fb423c83f107b2124403b4957800a254a08ec11d09b200142608001006215442a681cb12ae32a49ca8cc7199e2b1c4b78971167633ac09b96730a4a337c37786eb2b125b1422c863b190634b614096aa99bf10ac3ad84a306e2077c4c08510998f19045648115177132a666e864119bd255e08e800109ae0d3c002834312a7390c1ee8e54823b157401884d709b2153465c967d0a5e15440188ca9000a331c4a9800112ae0474696842b0d620dc42c44ca9995219046554d2d800a152c08e842b09521bd2663c33f06762524628d6790855255e2a8854b08b219dc356863b0dea0a3c08e8c5119522abc65596c91649254e4ab864112a52f1e1b886f513031ab43588588823b00042a586eb0c025f22002c0050aba04721abc5eb1d7904761ab800128fa000419e811d06ae26040028031178e34b4663855106ae332c2a68cdb0792259c08e8005067a0004018854b0946116c28184592b12328424584311b6635ec07892fd27c23532696c5511996153466d8967198e128c22d84591aba328424580491b65331e23c848b1d452f1e018800506ae26042a68cdb1ca2395435d92c719c926061ab898107da0fcc1fa8d7f252239524c0c357000251f40028980823b0d5c002854f178e335408e83a10e071c0c4c0ce5107de3af2381c3ed07e6395208ecbc70a9e1c0c2a68d07078e26241ab8cd5000a0cf400080310a96137c6578291069e5f9c1a184231ca2260408e4c7f80fa2f224c0c6ad0de91c0e00285510a9e26021abc7030776153c1ab8551000a26062ae8cee86af1c0c1dd8005000200c42a88c7f198e135c26c92c7195234141ab848b08ea123c35d80a71ca90d5e63f85510e060eec66384d913020f0400280010062152c1ab4cc78e060eec1e08005000200c42a8854b12f6331c1abc35719e33a8c23c847d1ca24d9c6d94357867a0d5a663c5510e060eec63f8cfd09b632944bd83c1067a0004018854b091611d424780a71c920d5e280845906ad32c61798bbe994312442478e5098ff1c0c2a883bb178e00140188641258e33fa5e3c0050ab91c0e002855d0e051f0e37181cb03aa1b64a2144eb891e11f42758e68822b020c08a47038a9a1c0c68d80310c82191c3e18d1c946703c42184703800a01d419e8001006215442a6854b09b6136456f899119ea0ef431f8601301e2f443188633255631b41738e3108ea38da31fc54d196a154467a8d19088e28dc07885cf20623842053d45b26ce34b46d5838909463672046c05124c501d62a6854f0aba341a002c0310a9a153c2898075000a023468385390a6e2d1468686411a162b5409b854d0a9e341c56a84dd195a13040e881cb03aa2f1c0418dfa811b15442a7852b077633ba002c0750062023431f8005014d04561798e84814f15442a78cef09ba14b4678864119e5001604680010c7e13d41d3947d07360dfc2a8854f000a39246a28e61006a016c1af879b0f224bfc75340058062023431f839b282e0f1c00083a728fa13ec1bf833d0a9a152c2a7862318fe28cc3d287a10e221c0c19b847908fa00140048115023634e46cc8e17014e0224ad581ff074e34e42c48ca11bde08c471440a781fa04040538d6499430894970828f295131fe23c8e3e946715442a7835f00b6257e23c8d388c7f01d42a7854d0062023468384dd079b342c3238c2d0c820c84686408d80ea15442a6854f079a0a440468cd319da32b422084431a1256f451642918aa2153c66a8cef195e11042218d0f2b7a28ba046c4fd09f613d41e680750a26000401885510a96153c296852f069e0a440468ca1068638fc724838908fa34e46cc937f2655023603a83cd09ea00041a780310a2613ec296852f052218fc213808d07de0fdc7248d6508fa366402496a0811b023472a463f8a96153c21880f10dea1a5c31f844319661904658463f946a19045194291867a15442a5854f198e257c66c8b33078e19043258cd718365f9c55f81370522562437a42918396153c31d828105225aac63f43cd80ea15342a783cd0c7e334a1e6c3cd0c7f13f403a854b095610942d7960b03d112ae2d78374879b01d42a8854d0a96153c6768cad0846110c51683cd0bc249fcbff43cd8a9e15342a88ced259e4bcc0f8c5af290901d600080310a96373c0f8863f00ea0f341e980b31ad2396425584309cb315342a586eb0c025f2426c8cb519b6110468c4d698a9a135c26d853f1a36191c3e1c321186d01d603a85510a9e0f5c20184071aca35a41bf839b074e38fc69c810100b6112c3e1835e9ad3101c0f880010aa2))) (q (ReplayFast.packedGroup 6 0x111c66d8d19145a1174009893b08cd11762a689910a9e341c19f854b0056117409285890f8e202c69f840f0382150a516c54d196a498c2a68051008e355403f8ade92bf18fc2a6854f1a0e01ec2578075196a00140008031145a336c4af834326860d3c72684891b31257e2a5895e945b15442a68cf50c7e1d6c2a78d0700f612bc1b88991067e00042a583bd0b12257e31a86f49277152c318463f8a9a01d42a8893b19e901ee2a68075196a154467a833f000201ec3a8843080f715344c8855119ea153c68380050002078c0789801097a28dc3778677088610ac2c483bd19b501d62a6855119ea1c1ca0b8bfd000a153c68393ff18da0004018807519b601ec68c8445146e5c0407884310dde177425e83d323e600449308bd1042637d42428dee80f71c1c2a8854d19ea153c683860125d25f8c0f18d1b251e19043238d1d186e4d44192854080eb15342a88cf50e0e505c5fe854f1a0e4ffc6368991067e56c403a81e324aa0574218834d2dca0ea40218bd10426404a03ad801251e1bbc33b842b077a1622002c5510a9a153c002807500f6341c67a926f0c7e128c21597010c0209fa31fc00500ea15442a6807b19ea26442a78d0713260004018854b023a12a43838371196a18fc3ad81df01e228dc2218cdb12be4bec516495f8a9a257c10a9263009a070c29e8d1d0c960c7c61b4215964e08547244b2788f237a24afc54d146e32d49b38adf00fe02744af8d448c7f153403a807b000a153c683855119ea04743838601000218fa516c54d169e34742a1852519e10476215842d0dde029e0f184be80f70014053807b023a0e6c4e8c42b085a1bac4d1c1df0a2104760538005134610ac00280a7134613acb80833f00ea0004300811d0a62210422c95891336216422289669083153c4208d0e93470e6c03d48418a9e5c04275850b945e14c42228cd4823b0cfc03d80a700ea001400080310a9e04744c48d132b12192c617839b0a9e49bcb80842d145e078c07b854f15ae2fec1d3969317925dc4635807d042634d208ec33f08b2136cac4899f0c82268a03dc0a700ea0014000854f00f6142c19f89d11082344c4d1811c9083029c002807500f6142c4e88601067e000451684eb0a620a44420811c945b0014053807500f6142c4e886010c1200042a784a3195e0dec687800f0882498c66a8a098a62102a4e8c54f0eb610ac0ef80f1094628bc6898caf088620ec66a450b80f6029c03a80050002142c628833b13a21d6c66f81df13461aa428849d1814e24ee00087518c0240c2285c40d0a9e344c65786a90a62144466a81df08821d6c3008d0e80f701d427080050ea21ec4018800100ea029c285864b0982314419d89d10eb6337c0788015129e244c49d885924c6110c442896700f614cc45349d1800a029c3a88c5109520cec3d880750002072c37594eb13a2253c5958c792b1218ec55a8281026e5ab24e8c00100ea029c01880050a16144c3a887b118a20cec25486eb29d6274435c85490a2218041b9864b0982111c5048a2d002a244c49d88a724c601ec4424a2d832a066419d802b01a25eb497949d18c021bac0e5899b191a2d4cac489d115cd282637581cb10b2274c50495891382274631d81371a591d46000800500ea029c19f84e10946116421597010c0256244a78859088e266a37ec42b2e02180451784471a1d142e20684eb09461382275c42b085a1bac9f4440d8a12142c37593f6814f01d40028001006215442a78cef12f625f437e8cff0c8233f43398751014e1424285898103ba16bc25f40a7806200042a7855100ea33bc37e8cff0c8233f426d8751159e329432580050982114c22c840d28b6029c24784eb07123532206c551273632146528c2712fa25ec03d8b41275e1ac4c07923f28a6034c206407b8a4a01ea3a8c55100ea153c67780310dfa33fc3208cfd09b625f44bd80010a961d4422c84f712ae56ac2e749578bfe53a203dc13700f51d46289855100ea153c67780310dfa33fc3208cfd159e136c652864b184e0014260800103961b643a88533168204dc3d88c85279601eca02929724c601441278d588f63066c98a407b83a2072c0ea86d92796069c03d93b08ea301d42a8854f19de00c437e8cff0c8233f426d8ca512fa25ec00280010a92332cbcb94eb0b7a260237ec55100ea001400080312cca1aa4963853119961bf4288947d032a01de2a88b41159e01dc09b8e431b320f7c0a280491ac91bf62a880750062000400292c70a62332cb328b410d52153c67784a508b21bf41d08acf00ee04dc7218d9907be53546b246fd8aa2332c4be897b0a963294bcb85ff0de90f362a6811517a1047622c958880eb001408e83cd09ba01d43a898190aa2153c6598cf32b0e336422084431a2a1bf451a475180ea0f3426e811d000a15442a7855d0a561d4455f8ab1159611042218ad90dfa26f23a8c005023a0f3426e8075272a157429587b100020d3c28980310c9613042a789570ea2306a4abc3cd0aba001408e84dd00ea4e5429587b1026e00041a7851300621b7c0e881cb0db201dc72183dd1fb91ec62a8854f16662c9c59f844108862d2437e89d08ea304dc32586df03a2072c0ea86d90a9e1d947ee87350e5605c403d8c9500ee0f74721407b871e01ec0418e431b320f7475682bd0f62371c3a8974a80eb) (q (ReplayFast.packedGroup 6 0x1d403b83cb06720a441cc842b2e0210b437783b103c603d407b928f00ee180419c829100ea00042a789892b12343c22f802b088a0d3466a43b18a9e2164517836708b22fe21a9c0310002001403a807707960a442a783b1081a4a5c9be83530c9211bc2eb8d448c9301dc14880050a9e35242ebc399303e04045168a2e87970eec93080510f8e34fc27a83b18762122423e8e9e876336bc2378daa86a735cc2378d7680ef0a4403a8005000200c42a8854f19de01dc32483cb07620d4c9a78c0f03ba4a5c28743b18c920a441cc85510002001403a854f19de25ec4be807707960dfc2a6898118f211642c485d70f3a39946a48e7b00b60d7c3cf87ad07620f7475a479d8aa225f44bd80010a9e33bc03a8031000a0a4432483cb00ee260463c84810f3a35545e38d4c8f3b1544000800500ea0a442a78cef12f625f432483cb00621224240898118f211642c485d707320dfc2a6879d1cfa39a469f805b06be01443cf92610f5a0f5c1d8479d8aa225f44bd80010a9e33bc03a8031000a0a4432483cb130231e41cc837f252e2f1c6ac8d9d1b420f7c032805b0f3a0d7a5e3c54f0aa233bc22d937d00a214c45e38cfe98f314440ee839909712fee0ca802a87970004324923500ee15444be897b0a9e33bc1488075000a00c45fd8459181e16241e583c12929303e2a7855119de4d3c2e09675159e33f45df8a2509a601f46a44bfb8062000403a82910c920e6491a80770aa225f44bd854f19de001425c84b72cea19cc2f48acf144a33f41e0937d09a635540808d768797116c22c84f50b120f2c01580510f8e34fa324c075000a00c432487af8f5e1214240846f1ca213d472447af9c9a11e42458e9f09ea3ac2324c5510062001403b82910752153c6778649095e1ebc67f86410d3633f25e3c5510c96309c504c31f02891ebe2a7855119de01d4324845b12f625f4148800500ee0ea42d7800108b21624018966514122fea324c55100620004002807500ee0a441d485af0a9e33bc4bd897d1302142428881dd032a12ec3398cfd0c82303c67f407780620004002807505220e942a8897d12f6153c677854b2bbe0d4c03b84b9096e08540ee81590bd214441e593e080ef153c2a88cef00ea116c018800505220e941bf93ff18d201dc0498043008228945678bbf0f8e0b9c69f84f5181e33fc320864919fa172467d8e2f1c52358c22287ae80ef00c400080750522154400283a506a6153c67793ff18d211644be897b178e077492a8acf00ee328428783cb0b12170467e8c5185d618fa1a9c55112fa25ec354898119fe17041a940778a9e1544677897d12f62f1c92a815d0062001403a8291074a4ffc22d84f5181e33fc320864919fa1704b15809500ee14cc0648fdf199501de2a88acf05220dfc00280310a9e2d040a28077026e404c6cc8da11b3a000c3d44c0f80ea00c42a885310a6a2fee03b8cca978f00c4000800500ea0a441d2854f0aa233bc22d897d12f612f404786e90bd233f43208cff1412332c5e384f50a6a01da5e3c551006233f432086d119fd28261e08a088dfb14cca6943538c8233f2148c005000215441488ca506a616a649d83550b520e1c1c98d3c8b5339941c48d4886a716bc2a88291194a153c6778005000200c41bc800f06a65a643398cfd0aa2329493184cf1d3e11e4726435386f2003cae580050002114c9318bfb0b520e3c726429180ea0014000854b06a60cfc14884590dfa253cac48bf9095e2f1a5fcd589085610c41e381e33002162237ec35300ea0a4422c833f000a000437e893b069e498c1dd80152b1210aa49dc93b1c9a0e04732493b870e0e3471f46fd86a601d41488459067e0014000803106e21bf41dd83c709ea0d3c2c48967068635ac72646fd800a000437e835524c60134029893b072635dc6ee82511d6924ee6948d3104a2354237ec29106e20d4c2578075067e000449d8bfb0ea21d6c078854b0df924ee148837106a612bc03a833f000a00042a58e4d071e35243a8875b01e21bf637a8c0f13010a4603a80050a9e32bc14883bb0dfa24ec2d79485185924ee2a78caf00ea0a441dd893b0dfb153c37e493b800216bca5d837a8523153c1488cae86a701d42a7893b195e2fe41dd8291852216bc002800106f652140078353185b2fec726838f1a912fee1c9838d1a712fe603a800117f214440ef87510eb52fe603a854f127626244c580010dd626042d7842a927701d40028a2d12761bbc593c6eb0846512c25d493b800a28b41b8833b00ea000449d81e30eb60eec5938981002a253c4b3888506a613441a18e4c964f00145168b2712752d462a586f492770014516837100022fe2383c1df084a144203ac93b00f6153400280750a9e341c2a88cf5145a1c1c1b880010c02173a49dc07b0a9a001403a854f1a0e154467a8a2d0e0e0dc449d800116a22fe625d86730ba12d462a689931322153c683855119ea0dc40708b278a9612d437a4a2d897212dc0f186ef086124ee2a6807b00ea00140008031127634724afc2eb251524ee2a6854f1a0e190468d8673096e2b7c3838cb509a23a7c23c847d1c9a02346d747c399ba110c51c463f89a61f0a22ec1370186356203ac07500f700142af4075800a000401885510a9a153c6838cf500ea32d403d837306e212bc31f895f01e203d42128a370886) (ReplayFast.packedGroup 6 0xd4c331862b0c5a0f349d995a90c02335468785eb037e36da1e6c54b2fe50f2e2a782cf063e2d1a167c54f0c7a1b7c0e881cb0db20f2c6178655059d0f2e2a78137033e18f436f81d103961b6414f8147042a0b3e32c8d12842b153c4c4898b0a9a341c2a586a9302a604c63582e31b2901ee03b800100f6157c2a6854f09ba342cac3939519ae60642a78b4b15b618f436c966b1a2d01ee03b80010abe1a642724077800215342a5807703c603c410a807b059e157c26b84d90aba32dc51c87c3088e14dc68f83b98c02142a167c0010a9a152c51b8d1b059e32d42238d190c025fcc34c82cf0ce6000425d846700264ee430097bd18590b3e33984db251d01ee10a854d00f60b3c2698ade859f153403b821500f60b3c65a836701e228dc000863d0dc615340e581d50db22b7c1e48c6d05d60ee21e4d4292e224aaa1dcd64300fa2f42167c21500f6133c2a683cd15bd01ee34180010abe135c2ae82cf00f6167c1d884030a6e51ec08e407b859e01dc2af84c109ae0854078807b07720f241c0809d1a790f2604e8d3887730e3c1c48e3e80f7000431e86e30a9a072c0ea86d91566284403d964300fa2e9a167c0770abe157434180010a9610a425497f30dea1b24a6742158002152c10a97f3059e157c26c855d0a5a533a167c077042a0b3c1dc845d094a0f2421584f5078e19ec339854b00025fcc3248599079519263248707067a00044208bf88e0f267c26988848c93000475883ed07ea39346bb859f2469117610a8077059e0ee41e4842b078e0cf433d86730a960004bf980f106a6196c2c4925112ce216444288a7047a5c2422e445f9932284c2228cba87931ba42578706877303c40f1854b0dea0f2419d837106ce00041dc859913010f2625f850108550ee64b3894f08862162167c21500ee077c41d854b00025fcca678215077610ac1b88367067601dc2a580012fe6078c33986f50d62192434c84bb09ee102a10ac07703c600043778429097a1a64377807703c610a425f80010c5a077c10a883b299d0856377807703c610a425f80010c5a0cfc25e84270c0203c410a84d72df1085630286090002085430080752b12266c2228858842b259c4794077800218f437186df03961b6403b84c108be085416783c90772136c1b3842d25d210c419e83bb078e259c5618ce3102e18b4479c5990b11205ea14979118c2144c17596bb0d1604dc40b8b371002494467292f70d791e7634c84e8879301dc000869907920b3c10a807709d200041b3842d08621e742b98585064219823cec33d00021e7471d862d09ea5624420c59f0e051e76354800103ba129c367850c87930f5c167821500ee00041dc84db06ce197c21692e908621f1c1e4859f0cb618b4bc8831f0a910f261e4833d07ae1c0c27a8e3b24aa4bdc3ce47c78ae6161432d47af93da11145ec479d9d4e395423d83f11b6e01246bf4691a1661a1a32cc52527de1d92167c215303201dc26b84d9059e175e000854b0a175fcca6743b18b3e0d3a10ac077042a0ec43ad842d0c020d9c2eb850a8c93167c93180150b11175e00084d92df1142e30280010a9a26442cc92dc8763085403b80010a9a0cf41dc84d706ce26441d8843080f701ec17882b91821117e304837108610ee603b83b9059e10c41b8807707724e44000445983660512211c4e907731a64000421580ee000431e86e30a9a1b6431682150d3252fa167c0010c025be210ac4c109ae136c1b38adf1a36505c974942917fa346463682eb0d1620543b68779059e2f4203dc2eb2556315203bc0010a9a153c03b82150c0a1804306807b0c4218bc3168a2d06ce108c2af8cb51a322b7c22084d11cf63a7c710811b066e1f2c3d683b900ca381caa78d7680f71bbcb4b800100f60ec62cc9588842b01dc000854b0eb610c4bf9836706e201ec2cc8001067a152c2c485e12526174203dc54d0abe264203bc2150eb610c41dd836706a60d3c148821506a601dc00083ef076101de21883710eb60eec19e854b00f601da1e5c33d0c5a13d42c4855b12cd0ec63ad83bb08620d9c1a783710a9639341d88e49095e140437a43b18a965fcc2358e5109f61bd433986610cb2196a1a9c59900010a4672a8eb508da11fc75384f51d790856000859900020a4431686ef2d2e181430482150b1101d6000859f00ea3a041ec8e5485231bbc5938a2c842b181430486ef03f65b642af81fb0c1a23cc493888511a60b9c1098dec80f7157c4b3407793021bd43ad8677078e162203ac3dd07de390a018c93b2bbe30b2002c5770af60dc45fc400180f601d400280310a9e0a4403b83530f5e08541b380010eb60da468886410c8e344c1908c2e86d31bbc34d4195acca051a000c00100ee0a4410a8367032a10a42a5863126610006000800500ea0a4403b8195067e03c41d8821506ce00c41cf854f1aaa31fc56b4215832a0cfc03b8031000a01d41a987af052200042a7842b085a1bbc30081e3251e21044c48d132b121904325958d2d1e30ba0cac031000a01d41a987af00ee2744018800500ea0d4c3d78077081a144c10a8133052200042a7833b06ce0dac1b4839f13122604383851129d61d6c0cc8195168e180401583cb1a1e012468993a70a150f2e2a7898903961ec43ad8c8b0dde562434896aa86a70a441e583a506a50f2e0188001000a))))) (q (q (q (ReplayFast.packedGroup 6 0x2042167c51927d5074628c85d51dda20420e5c673096d045636a86d308aa127c27880778fce1f72018d6c102e500062a8800100ee153416780310a9e33b426b8ca30982136467b8acd022a2ef2000c0312b0e000203ac2b925550006000855d0061000616780010d320004018854f0db2072c0e885510dbe18f403b82cf0a5e14b418c84c100ea2c945298b43022a2bfa03ac0310a5e14b401882cf0002153c36c81cb03a2154436f863d00ee0c641d8854b077201d432d97f306a60d2a1dccabd0cb233421a5c0dd06950d4e13b827d2d7d0c6626b8cf3167e196456540758ada01dc03a95d906950b3e2af8030842b14b42ad41d58a5a4a0a018c077000215441a98215059e00c41cd8acf0aa22d0431e86df03a2072c36c813703aa2efc32c8cff0caa309c0a382ed1b2907562a88cfd0a9e33bc31e86e30396075436c81370772134c18c8daf18d24c1c955434b8696191472a435d83322fea018c2cf0aa201dc652835d00620d4c000869927150d7603b82cf06a60d56931800f29f50b3e1a9855100ee0b3c65285a908460b3e03b8551042a2d0400082cf06aa15442a78cef27fe31a45a0863d0dc6072c0ea86d9159e0d7418c8cfd077304dc26994ac86bb15442a78cef27fe31a456783191682023c0ac81371b2a01440a243558a9e1544677863d0dc6072c0ea86d906a90b3e03b8551042a2d042a78cef000218f437181cb03aa1b6416783558982136c67e8acf026e32c4a5642cf86a601dc2a8854d19ea25f44bd821516820b3c4c083a900e6153c67793ff18d20004567831906aa19cc67e84d31d090d562a88acf1682153c677854b097a078c09b863f19fa4a4cbcc8d9486330b9c5df42cf8aa2153c67793ff18d217045678cfd026e314210ac2150aee0d7210ac3b906aa0c642a880770a9a33d4167853319960d4c4be897b000226042c4862d29d64b7c1a58214877301dc2a8854d19ea0b3c29a8353000215f422e435d8aa201dc000854d19ea0b3c29a835308b900c603b803086ab0c642a880770a9a33d4167853319960d4c4be897b0a960d5491d8ca519f60d0c1ae857d0d62255a1aec0771bb257644a9435589820c642a880770a9a33d41678533199614d467f851306a6153c67780010c7a1b8c36f86d909b6196c67e9583159e15f4315862d29d64b7c1a586bd1056206434582eb255631a21a5c3f707de359218cc0770aa2153467a82cf0a6614d41a9854f19de00041d8926100220c6426d865b0afa18ac31683d129d50c661a980770aa2153467a82cf0a664984023800126f652046658acf079a0c641fb8d2902ce35da18cceb502ce3542167c00100ee15442a68cf50a9e33bc4bd897d06a60c6416783b92836162433d81910a960d2c652926306aa014492b8a2528a617fc56786f509a201fc35494c31a910d2e4bd897d06960ee4a0d85890cf60d341b6835d28765a2a1aec3b909b6196c19286608697506c1dc8405009a0334b32925524c6196c26d834a859f0c641a9946f0632154403b8ccb06a60b3a18cc0770aa2117c20a800100ee0d4c267835d0816142c1268319264638246ff81bb091a363a18cc5510a9a33d41dc831d0632198a285d2af1bc2371c0dd848d1b0d0d761a984cf06ba4abc6f244cf8aa201dc22fc70319950d7600080770aa2153467a83b906a625f44bd83d728360d742c4445d863e198a1aec0771caa37e42d2854f0aa233bc65295bb06da1e44736879b06b910369fa86c086af566c22f42918b3e196a10ac2911d6a3a9c9bd84711b6d029e053843080f70d9c516407780ee085400086cf0ab901de2a7835700ee08542a68d0d272a2d34ac38cd900f61a0c000865f15ba157409b82c107990d5e000807b0d060d4c32d86290c5a18ac31095830cbe0a7c10a80770c7a1b8c36f854d0db2153c206939508ba0d5c2908b510c022d242f586bd1d4e3894415811b0abe206419b84c114aa1a2c3e782eb0eee608a22ec00100f61a0c1a9865b0c5218ac2a586f5042a157c22e84c10c0201ec03b80010c7a1b9436f81d103961b642a7865915b217acbed861488bb0854206958700ee000431e86df03a2072c36c854f0cb22afa206c00100f61a0c1a9865b042a01dc31e854d0a96153c2af84c12fe6180468485ed2e290d5e2a6854f168a561c599421580f61a0c03b80010a9a153c683821508ba0d5c5a383b90cb6167c3818cd50776102a1dcc62b0c5a56a21abc54f1a26152c29283b90a9e344c2a68d070dbe07440e58d0f081a0d5c66a440d9a2618f41dd840d0c5a196c267859f2a611176000859908b9133e9fa931088bb000410a80770a9e344c2a68d070c7a1b7c0e881cb0db2117466a8533168e196456b445d8002085403d86830cb618b4315854d0a9e01dc683854b07ae1524a75845d246a498402392f3145e111468786012fe511762a6854f00ee341c000862d0c5653ac10a8d1300f61a0c2eb86011a1e17ac2718290842b01dc10a4429a4c23f7a1e5c3cb168d0f360008db707ee0fbc6ac94811b310f2e09b8ad6842b15342a78d070d520004367821507763354381859f246a0b3e6c187bf1d790856b27862d081901ee03d80770a9e2b5c03b807b2b1a15342a78d0700020b3c5a383cb185e04e41e68d1324a24f2410a43cd8d72153c03d8077000256341e58c2f02720b3c5a3854d1a0e) (q (ReplayFast.packedGroup 6 0x1ec442a8313018207b46b2891b121e1be42f68b429acb080c7c08f8f05da17b44464857859609e442b88551a52144c18b81ed12fa24f44ce80c11ac7039c21f817f17cd3576494942913152176a14892090af067c42a8d29004a005c13c853701b214dc19c833d10ae3f7c4b64857818214b429b81ed0a2600a400f8025002e215c2f7896512ba0604073843f020e1c5c39993cd0f85215e3df895d087e3fa242acd29004a005c42a885b04f2217442b80d706720cf43df840f10a5356698195848f7f0cf43df48578bea14e429d852f10a6218442b8437260935562f6945085970b2c2ae885a918f15c42bc85ce85970b2c463458793421bec4ce42cb9a3234a42c180290ae215fc19c833f23b609e41918315063e1adc331829b0c8a056c2c38d55265e249c80b822d1196236445b88e111a222ec45f85510bea1be416592ac9aab00a400b81489aa30f8c90148c7804a005c06b88c69a9f2264a1488a29a9b1bec4134d45867a0cfca7a4d3f887225f2463cd2906720cf419f841307d2231c4ae889f01ce09e44b6843f0bea476c06093f912ea0c8448582031f1a3e242398f829a7b039c21f85f527f11fd629288a88f774eb43dd87f49a6b19ccb4b4d318a5e3462696c67309b25a5a694c60d06760cf407c84329a4f0cec19e86010865347e34c93ce9a3306449fe4d178a4214544cc4d158c0210aa688c0f924d9056e33a82db05b207940ad976f0de9343633a82d90b625ae2685c69f271a1bdc32087e52d69342632084d32d7533ee2928b3699f32d6c1798a5e99ef43748c782ad20b933ce009801103720672678c6f50a022fe2676cc1309aa2a3266fd60d061a4c2a66ed1d3243e12448374cd7a3b2334e83a847b243133462f1830b0491333eb779684999318b43314cc7a1024024154903696332c6452d813b151d32e627a8542996f15b4a514cb1825e4a52656c3e3232d32a63168466994b193c329858899472f7c1788b7a994341742409058993318b415f86cf0b4132360df814a99170fc401c834899130fdc7cb42ff85fe1512642c439177d31fe8ce83ef235d2fce07880eb07a127d65f989f498f314dc2ad4c6d80161732634c39f282d315626c855e92cf259c35e4c518cfe596a616c4f52e2130a602c82312919303e2f084fb07a52ff62e197e697f702e42f2824497f318c42334bc789f65ed25a8c62d169b13d42334b4b853e5f125a4c4c50d1d2d0e28f8ede967f5c949554b27848203d4c0d4b258ada15f43314adb8aae4f12565c63305392ace09d87170e66068a17ec17f05f9295613392e094a70c1414e4a39815e10bc30492890abd1876078861d06ce59d41d484052e01042e13094f108ad041608281c9021528de19581510e4528be5738ac3086e2b3a508c4c10abd27462f6899f92ce501a4c8c6f92e41262606385f104b1259eb95882c92af03e4318963092a7090405896e6929f13dc230493ba09611ec8c64927a3565dca479cbb90c822eda43dcecd174121e62ba857d05365ae2420c64116fd1dde3bb8ff71fa20fbc7f5483b907609541798b7290770bb41788bb6902f59ccb3d47ddae2250a21d1c3a327b91f3e2bb856f0b991f0e43d887900551efe19c8fde87eb0fd41f98fce8eef1ddc1f883fd24491dde8f683f723b11c1e377979305b91c0eb2581e888470fbc21146e587e20ff487646e3a312469423d90468dbf4b9c1fb83ef1f951b562f785f11a4d19262ba856d0b990cd620c83348c8b15e42b885cc8c7f15ec2b985cc8c5315d42b685ca8baf07f461445d5a7fe5864b2045a982ae59142d1c67505b5152e14682d68a17166c2d783990ba1137e7d1914b21b6092c7e7445fa5625f62211c34110260fc41f68ff483ef1a649c841198232378c2ce84231ca607dc104442382324c346f143cd8d32137a0fbc1191bc607dc76182c32a1236d423d8ea480a7014c2d143b38aae15641cc84aa851300641d941f7892211e422f8db482330a240fb8d4f079a142c2a58423081604641198e388a17015c02c94ef1bed04662118e530a9639fc75f83e30a164e0c14f81f71a9e0f3408c96f301fa579ca638db5054e539c711454baa460f320fbc1f71afa3afc0208423049a382ca9180ad02225892285c4231ca615647498381071e39acaef8d4e884704642cf842306fe07dc6b68d7c884704642cf8ebf04a235f402684231cd611761cc92628847046475f82511afa093470580ad0846164422e956f1b69133e160814688bb353c02d94a51c71108ea848ea528ba570475981bb08e236d208cc119079b0f34705433587b25da4add411982320a266be81f784a23afa08ccec308ba0acc08c95231cfe0cd42118595015a133c2a58e230b521dc40fb82890b4a142c17d95691bed16a6159803b0b2a1d2410285d50b52115c6fb45d58b2a0acc01d8749040a152c0f286f10aea16a46fb826105b608922d4c22f28b2353a2a5d51508fa3a92285c5570ab2169c735839906e9133e761845d0922394a22fd50d1d4911767618db52a463afc1288d7d015a01240dd80df081654349b38ea508de3aca1e6c24d1d7d046608c81170799108e3128623079b388ca8a8ea487730ee481d847920690ee6248847b22ed0d4e53a8b05026a2dea166c2e5050619ac35086f70c860b3440a8688859b1de43c282cc86974e7c35f43198a2e) (ReplayFast.packedGroup 6 0x414a06cc5830ae203644b8855d0a6e14ac32d89971116217c4c6488b934e03644b88c2b115a21d44c184c300520ce400b833d1116051409b8d691282135c4aa89ad1af6414c20c90509af711e41c09074935b0ce419d906308f2413a42fc9a701b225c461588ad10ea260c22a885f128204dc445494186760cf419f906720da1064830485f81b225c46158dce81b3269c43a89830b0615c419e833f0aba157c42f834312aa135c4c680d91a624e4c4cb865b075a1154900920b07e223f62488fd9037a419a06cc9a70abe217c1a1895509ae26344458875130600a400b833d067e22b40a2813701b2215cbc6899681b3217c1a18955111622b40f580d90aba0f5c19e833f135a151c3d8894102fe23f242fc85f132e34c470348fd934e21d44c1827b11fa03a4196855f0aa2135c445898d27ce1d9242fc9a70abe0f5c43a898306720cf419f83ad238a471c90d84551c1103664d388751306217c21c83d7004a005c19e833f01b237bc90083ad07ca265c6bd8fe281b3269c43a898310be10e41eb80250672005c19e91c5075a265c69888ad01b2030c7e34def8b0600a42b88017068611e423d89550abe135c4c68455132e215c9ca865b1687051483a49a7804a0ce400b833d168625c46f789ad2726269c06c8fde9c4311e47f549a79bde26b442b8997168625c44d3833906760cf419f97010abe260c21b83ad238a48041a1845512aa382626b898c9bdf2d0c4b889a70b0615c419c833b067a0cfc35c85eb0cb637bcb808983086e48948eb8479242d37be2c185710d72196c19f8b43067225c44d385eb2e9e1efc2ae8025002e217c06c84451a6206f494c4b438aba14dc4d6852b132e38241eb8def134e0ce419e85ed081e02f45a181eb1115385e0f581ef1089380e19d833f0cd2380a708cffb203e0aa48154ded867a0cfc3a294550d3e37b246ece1111ba0bc443348718b0615c42bf857906760cfc334866b10fe50a44384e119c16222c177886c9c170bb417982549a7f21d469f4d5d86760cfc334866b1ab9382637c86f7134d261e2a7854d130d220e19e833f1105381e1eb889b86720cf444d48d185e62342491c33b067e248ca1489769ac70cec19f815302a2358a701c66b1ac5353e19d833f0cd219ac6a7492589860cec19f94af2d76261ca1489249bff09f442d4dfbacaa0b5a6fcc32d1a6937b64c98de98f6224f2508c5f50bee25f469488f4898728446f48a111bda131c26188769bdb1314a7b8dec9a6b0b2c47a4a119bf2284469a88869bf3262c2c185710afe15e443f84d309a22634a7b894a9bef172413f4df5915214f44b44def915a14e44b84ded898e222a6f4c4c7110d379619c833b26820ea26f1c029003e009400b88630a721f0a69ac4c11a6a134c2af89a09bc319d434d4ddda19a45141258fc29bb309f4b424dcf8052005c0a24dc783c21bd2646c2c1191936de1288fbe9b6b00942bf824523b6361c6058111268136ce2cb963e9b5f19d416c4dab8702106464592a329c50cde2a7854d066d35fe19c833d1afe479a6d0c7b10a8d31fe63f91889b1f50846c791c907d63f2a6ced163055246c26ccc55f0a85363e1f18d8e9b2b0b2c4744d8f87fa3f6a6c3c339067646f46c3833d1ea20cec7a594250ae215e42e788752e623d5a6c3d1db284a361c461833b067a46648c9975f223234a496489489b0f230c2b8857906760cf411990e721c2173c87588752e61323601480171919360e2c795fc9aff3fcc1f2920e9afb17dc2fa88eb1a5225726bdcd3101b135deaed808a9ae71ba434d4d6b8b4e5c8a6b4c339067e41dc8f38d65a10211ec9144d63926250a44c74d598a6235124cac33b067a5c024b3c4c12f3924fe29c97c091375a8c7ef487586760cf468a465983d6246cbfe865890af14b46a242cb84ee0b2a42ac6fb127d0b2e42b82cb10aa21d444d832104f2259c18f88aa92cf34a44b3831f1141259e4b38995063e22424cac1ef00fa24fa4b3c6f9063e22ba49fc0e72711226e165885710ea24fc42b82cb10aa144c694831f114222bc13c88ab087e17d437c9585100a20041898d551135246619c833d081e22267ef896890eb215448c89951ab215c413c801724ba144c6948583005206fc18a829b10fa223443a886d10ce222410185ed0d421be42fa970512cd35666948571002e228444b827924ba2244455843f115622bc10185ed21d9265648c893f90c600a400f80250672005c19e853d01b63f7c3e1491990aa24649a08571002e49740148323112e050c448807d05da3b8477b82b30d9e3cd248cc9190ae2005c92e8855268224fc470897f840601f41768ef6927f246442a85131a524d0449f807d1196224413c831511b222fc21f86f90bea35646aa493f8ae2005c92e80250afe25fc448827903820c5449f88d892ff15c400b925d05da080c77b49198ae2005c92e8855004a15fc44b891b268222dc03e827903820c5448c893f848e17b477a48578596215c13c893e9107220c3d8887492670cf419f89330f62253249fc8550182067c012801701ae07b42898d29067a0cfc8ed8d6312fe039c6b281070e2e1cccbf89285030224fc3d889949acb0ce419e8439081e25b26b1c855018207b42898d291ad235946b589851ac6250a6b5c0c103da1be42f68c411a7a24da6b4c8cb1a7a23826b2c33f067a))) (q (ReplayFast.packedGroup 6 0x47b20edc2cf03b6160c2b8865b05f60f5c08a80d906720cf419f893d0f6214fc4d283470c820f648f542cf87ae045419e833f059e0d1449e87b1063a15021a2c2fb059e0ce419e84f30fd90b3e2ae864510ea35143fa81150052005c49e8345059e0c740a247f58a2614549b88d451325196623d81bd20d50d1e19c833d067e472c904847924250bee17d8339067a0cfc8e29201068e11ec239920720ca3234901434786720cf419f91c508f2480218cc33d240d0bee08a80d90b0600a42b88339002e0cf419f834705f61ec442b8d310cb6250c32091d9243211ec5a142fb868e191443a83d701b2160c2b886590cb61efc32082fb0aba0ce419f8547037a335a17dc33906320bea3dfc999075a261232cc89b068d13ce29d83d72d450d1e08a833d067e37a43228875068b264c1d6897c865f0cf419f920b07b2486218cc3e523b10bee19c833f11e9076e1eb89830a421964457411581b2076c2798319022a381c17d80290b060a7429086410ae2196c00f80250afe0cbc19c857906760cf419f82cb049208ac3df9213245647ac8ff917d22ba44c4313811b068a0d1c2d385db26bd045618c84f30a42036432085830ae2076c32d80290672005c19f87f5022a3464345c14526a504563fc87f506760cfca14831909e6148406c86f70d42045419487fd1a62228c2a7868b0e8a17cc19d833d085623e445088ab0bf6225413d884510c6209c44847fd86760cfca14831909e6036432083d70b0615c40ed865b0a92138c2618d7f037a35a23fcc7f501b204546a78d311ab91fd618c84f30a42036432085830ae2076c32d8339067a1fd490991eb07c648ca3fac31907ae076c2a387bf83821efa345c6410dee1a84b5a431981b213cc37b84c306760cfc34587f51a621fe44b286410ffa50a44b08669063258f43f447fd8ff213cc3fa80d912420b3418f890a8ff31a2c49f87f58052005c0a2811510c6160c2b881db0cb6036419c833f124e0bcc448468b8d160454454468b8fea346434547f592d214cc345c4f301b21a2c49482cd063e245a36cc7e700ee0c62345c33b067e50a44c380d909e61bdc35085830ae2076c32d8329067a19044c58d5d13260c6422a878d241647ec3fc841d142225f443a899c89e704540ed88af09e61b644ba44f383b60cec19f84f32852263c08a88af01b219643458999102211543f487df286e2232345c1db022a22bc69889a48cb3144c68c8d1689e704540ed88af134a34c43fa89751a2e076c08a88af134a34c44cc80d906521964498868b130a1fd44ba83ad1c06130c19c833d09e61fa43ef87e7131e59749dd89588feb076c08a88af0db324fc4d2468b8a9a380c261833b067a0cfc6948875120226ac34586fb0ff21f843f3811d131d196619e833f0d3a1a8ca758998822b076c32c811513491a2e2fd85f70b0f261443a89aa822b036419481db11121964345817f033e0bec2618029004a0cec19f85530fea161c36c86fb13560b2c43a855d1202261429580e9033a266408a898f285224c444682eb1ac607ac09b93f0822b130c00f8025022a053c6ec47f5867a0cfc34e86a3133214ac284458781b20ca40ed88890cb21a2c701833b067a0cfc3fa89851a5221d4ac38901135604744c389990bee161c4c747f581b2076c44486590d16380c2ae852b13321fd416589008feb15440bf832906760cfc2fd80e90ffa1fe43c68811131e50a4498888d03d628da345c5130aba269232cc19f0cb2144c2ae87f48cb3036437b86a1033e160c2b881db0cb600a400b86410d8220943c2943d050205144ca80d90c82076c37b86a10d8220bc39c882b103205fc261865928122374438868a8cb319644364995a3b60b124c6c11d130925c626b898e9113076c4b886a1111225d24b8c1db12e2260e291852512e925c60ed80d9111225d437b86410d8220943c282cb287223aa444c19f1c0d076e0ed88571ab20cfc92896a306720cf444449558cd2161eb58881086031bec4af42cf86720cf419f91cb241211ec83441db859e1574167939d0b0e062435181db12aa25b443a895d059623ac11d878906012556167889ba73a4e4c44d41db81b21bec28982cf273a4e4c2c386a30a9a0ca419d833d067e076c44f8d4f11f21fe4b5e878d1142204408e88a291f30cec19e85f30bea10ac45041db859e4e749c9858701b20ce419e82cb2d463f7c0ed48f59f8e21767108fe283b71bec289939d03121a8c2a683290052007c012801706760cf419f8d7d11d61b9c3c6881112c250a408e87c3124225740f581da8dcf1bec19d833f1afa1fe4334866b10ba25822c3c2cf004a0ce400b833d27264e744b280df1fbd0b3e4c98587059e25a428a82cb11ea21d44be93c31a7e37fa2c3c2cf067a0ce4205853d081e009400b827d01ad0b3e4ce86e71326161c19480d906760cfc2a686a31aba28443fc878d11f224a4a14898b08aa0b3a47cc54d0b0e284406c8d5d0e8a1c9c26188f9110e0bac0a892d4859f0b3c47cc3d71bea5f023f3c4552c251b9e4aa8969133a23e44be8d290b0e0ca406c89930a9a1a8c6ae88f51422216c37387fb0a2a0394222871b10121f9c30c8b7d07d6041c0f7888692ab26544be896911f30b2c4aa85f50bf623e24aac58713260ca406c8d5d2e31036606c89a0915b10644d6488b837a103a42fd07508f2) (q (ReplayFast.packedGroup 6 0xbec4d281db127e25d217dc33d06720bec289851708160d1a17dc0d90c820b3c2c185710cb6130c20d83190d3e0bec20e84d7243d10761a382cf0b0615c432d81151266127c0148339002e0cfc27843198b0615c432d82cf01b2190420d8e9906320cbc24f841d0dee15440ed80290672005c19d833f0d8220943a286670cd60beca1496971242135c48f84f1a446476490c853908f605146bd449f867647e220dc0d90c821bdc1978551022a0cf419f893d1bf235743d889930d3e1b044128ded0bf634d21a3c1db022a0cf419f89350f6225921a2c455039b127c0e69380865f0cbc16785830ae2196c08a84c306720cf419f8345068e476490c921f08e611ec911885f083624dc3d8888b0a85106e19d833d067e04742714347865e196406c434583b625a2197c1db01b20cec19e833f05f604741a2895d0a721b9a17dc2cf03b6045406c8029002e0cf419f82fb0c82250c4ba898f111a1ec449f8999028a5d9445742fb859e160c2b8865b03b600a419c8017067e476490c847b08e6217c9118145065e14e492142cf8b0615c432d80d9059e0bec20d84f30a261efc32284f108f60d1c295868b08320d143fa86fb0dee161a3fac11501b20cec19e87f512f2220cb808e1711a224923fac5830ae215fc2bc833b067a11544c78977114621fcb808e172ced1a2e23d8029002e0cec345434789e6106c08a833d067e0d1a345c14520c513c6279841b022a0cf419f834701b21a2c17d833b0f7e160c2b8865b067e47ec1678419083613cc322834509e119160ed8115067a0cfc32244f1867e00a400b814520f600f406c86f7067647ec1c084191d56144c0ed81150afe0ce419e852b0ff21a7c3fa84f10fca2094bf692ff081e1e443cd92652a5a526480b845722ad1fe6452813711051fd637b800106760cf40c0869f1142218c6a788a3085650dc2f9949a8d170cec3df85830ae2196c19f91fb059e106420d811501b20cf44a188af0f6226640c0868a8f7f106c06c8641115e0cfc19e811512861ec44cc818105f6124423c8029002e1a2c0a289408d1722bc000833b067a0d144c2898f1a525c04216890110c2038c19681ed111a358c3f144f388360bec2c185710cb600a419c8017067e13cc3df84730d151efe0148017067e48ac246814520f513ce0148017067e122c23c8491028a41e220dc41b0aba13ca373c1db2f822572279c1db08360ce419e840b12d1106e0cf80d9065e106c29c84f30cb319044d244f3833e0cbc20d8539059e160c2b8865b09860cec19e833f09e648a48fd841909c604744be44f3833e0cbc20d853905f60b3c2c185710cb611ec27987bf08aa1fd2279c33906760cf420c888b20c5106e16780010b0615c432d81db01b2130c19d833d067e25d429f89650dee190434f84f308aa2584a14811d124225746f1832b0cd60bac20d95c489e700040ed80d906760cf419f91fb1d5610644ae8875023a25b44b08de30dce1f84a1b432f83b6045419e833f09e50bee0ed8115067a0cfc197865909e6196419781db01b21fe432082fb12e91fe632c832f0b0615c432d81db06720cec19e833f264e47843df84550ff2257408e89608ff3160c2b8865b06720cfc8f0832f0cb20cf419d93270f7e115429c87f592fa0cec19e833f023a262a3dfc1db12ca14e44c94659865e0b3c2c185710cb6076c19c833f1a3219648f591e109da5f044b2465983b6036432097c112e90cbe16785830ae2196c06c833906760cf419f832f0cb21efc3fa8641115e510428c91dd237e115420c898d131d1fd619c833f23d6478427688a50a4a51023dfc5830ae2196c08a80d90672250c49c86410a2e47aa32cc5830ae2196c08a80d906720cec19e833f0f6213ac4a189370c824c9a197c1db022a0cf419f832f0c8b368449a432f8b0615c432d80d900520ce400b833f065e478432088af028a223409b9054865f045419e833f065e0d1e6f48542865f0ce42c185710cb60cbc19e833b264e045406c8029002e14ac1a2864508aa22940a283471105191619c8583005215c42bf8579002e228c0a2887f068f04dc82e434586760cf419f8499023a248c4c288a12d9221f2197c2cf0b0615c432d811501b200a400b833b067a0cfc320847d12861ec44cc8455131e04744c2814511590b3e2c185710cb6076c06c80290672005c19e833f059e471c8e7864108ea11f44ba834720a20bec0a242cf8b0615c432d81db022a0cf419f82cf065e482c2398347068a13ce29987b112690d162c185710cb60cfc19e832f241611cc1a3833b23de0e04261920f059e076c1a2853912ca251c22a84d712c10d162c185710cb60cf419782cf067e482c239834708f641ac0de8339081e14fa197c2cf0b0615c432d81db01b219042458975068e0bee29c89a4859f00a400b833d067e0b3c23c8491028a419a167c5830ae2196c0148017067a0cfc279920a83b7045406c8583005215c419c801706760cf419f864505f621d4167865b03b60d143d88d31128624dc320932707b20cbc279c47b028a41aa1a2c64505f6160c2b882cf0cb6076c2ae887507ae036419e833f0a8e157c1a284f307e21efc90586591fc11efe19e833f08f223f2279c339067a0cfc8e391cf0c8226144cc843508aa25c44ac4345859e191417d85830ae2196c43a80d906720f641ee87bf0c82) (ReplayFast.packedGroup 6 0xebe31e81ff03f2192c11e82c511c50d6e37c8d5482df07ac0b79362868f0c4c47183151126007c4788181004e005418b88ff0a3e1a7c4348143281204d439c882f11fe238c2c281ff03f215cc0fe86630c963844807824d0d89007e0cd801e867f1b1c36986c4839f08ec2fb81cf0c290cf600b97b1040d0cee1ad87b90fb6108437095ee850b04dc09c8b108437086c2b282848307165c1c7975482c718941c285a70b2600d4198805903ea0a941648d6b0eb21d5c3aa87a30e1e1e5c3b985692a5a529c04483492aee0a142fc83af0872039c0b581630306107a19cc4a327550cd654785ed15250c7634a86f4859706f40578fa6822b231446b85eb11bd036683b882312ce3592014d1bd01b200a41c683831e8d042600b86af0d66603a06cc0291e6e0e1c79d402987160e4c1c891b8804b14642928d1c803f07fc0fe86b50621005e19a80d9004a137400f8917022a00a419c8017067e1a645048926813342fc8608419218500962b8857924ce009204bd0c7235e093489f401f803e221c04c829f0052005c0a482ca803f0364a7b801f002e042404b801700520a7c0a48099063a0b2c43b431d88360c72084c0170abe026400f83470211026604c855f098602642b88017053e497419d833d07723794b8088d512fa080c870841921cd0ee61dc895082130cec19e9701053e036401480171a5a13742ae894b10ee25240a48109027219144a64099853e00a400b814901310ee61dc8024868f106c1a34099822a036419c833f01310ee622383b910b5106e08a833909e60e148c242cb82720454821410989c20a7c0128583005215c400b88570a56052443b89590cc6251c09c85eb2cdd026634c8926804b042420d810901320094165434781360c72165c2cb04fa213a165c01f002e09f41a34109918e0364a7b899c813303f49a080990836026406c84c31b0e13744ce409981fa009400f82cb002e0264084831d123d042600b801f01fa02640848025059615e41148115083a3c241098d94883b009400b801f01fa0d1e04c831c8213009416588d911761074424857f1186042421e83468213230c433811509860544a0681ef0e5a1c6c084927701c6349c465441d81b21074a7b88d4883b0cecade88cb003e005c04d841c804b130c0398d8701b2009426e841b133915fe06c85c911b100961658587118e0094279811506720e141c49184804b007c2bc822904f60454012857f1186247c474821323b60914774908a8b0f17ec433858710ed191622a89408bf717ec427807d118517ee041807f1091161e0408842863b045419c833b1e4e0c7479444f3822a0ce419d9181071e464220ec11506760cf47948f2b08323cb218ec3811e590b2e06c82cb066a19d42c18029004a15fc2bc8245083a4464b5c91db059e078cb2a84f304fa045406c80250672005c19e85c9093e0c7406d924709be30ec1c7894689e7476c88c811501b200a419c833d067e236413f89ab1e061a642f8896d0226102c0e0969b124d127eba28f32883b0cd400f801703890cd626182cb1b690cbe33687e6822b0454197837f118d045608a827d066a210a1a3c87511950cd61659119002e09f400f832f06fe026408a886723b621d4bab843d10f90cbe08a80d9065e53dc43b432f910e045606c811529ee15c42bc85cf04fa0cba08ac11501b2160c0148579068e0a6c19a867505965ae21a3c41d068e18444634347883a130c1a38d8706760cfc24f942909c113c613e85ce893f0cbc13e892d05ce236220ec1150052160c20e829d09860d1c6c380d9002e476c18f81450d320b1220ec32105960cbc1a3841b01b215c488c82cf2cea4abc46a8f03133a17b44d2441b8b9203621dcc33b067a10ecb80897c868f007c00b809b065e044406c94f712310cbe19780d9059637da19ac335116e0b8c45d433585da0b9c482432f804a04542bf82cb0492007c00b809706720cec19788bf1092230c459807f04763c6c78c838122990cbe16591db2232009408a857f0492007c00b809706720cf4781831d01b60cbc7ef8946865f005c01280db01063b2a18ec0250672005c19e840b2c1e103a18ccecb1de90bee3bf874a859f19d416e4115862a04520edc0e518925fc208ac313062e0b2c19f833d0f620cec08a942903b604e41768029002e05142c185710cc600942bf824524ba238419c833b067a0cfc325905d20d641ec831902b2eda217c2ed80a51af60cd20edc91b112e243c48681eb03024e343f7873b0ec904562c183170ae2198c0148017028a0b2c00f83390af20cfc14c822b202e045417182c9112e0ee409b902e822b160c0148299062e15c43318017028a24c444c89050c9604dc81d82a124ba403a018c54d0061036606c82cf022a0c5c49e4173806a35da06cc2cf03b600a400f8025002e03649ce87c281b30cec19f82fb28520b3c0ed811501b2130c9ce8935068e248418e815105d6227c0f581370a3206043a08172806304dc01842fb859e076c9ce939305f60c644ae81db113e00a400f8025002e1f0c0a2813712810c66167939d068e076c9c9889f03020bec4b08857130e0364014801f004a005c19d833d1a525c0421688eb10a6038c19681ed0f86054c3f142fb83b649041a342cf85f60c64457832f059e160c2b8865b00520ce400b888d028a04dc42f89408633)))) (q (q (ReplayFast.packedGroup 6 0x2ff2439c0171301001600b80048bd3005c2f4435d802e0d720c6c0170319062e00b818a90e3005cbef486f802e5ec2436c0172fcd21ae00b936a90d3005cbd94867802e603a431c0172e25218600b970690b7005cac44859802e50fa42bc0172639182e00b860a8527005c1494853802e4f822ffc0170bfd213e00b92fa81c3005c070484d802e494a424c01724a900ae00b802a8b13005c2c448438dc21a1a362d50f04a915febeb8f9088530e6c2e7427b849a09447c9409f813e2124260842904f604442bf855f083515fe08a81fb03fa213c42182031dd2084c481427b813e2124260842904fa157c20d857e813f10a408a801d03f2008c00a809510a609ec06b8315013e08ec362884d12fe21ca04fc1f903f607f404f908884f707e40fd8f0310a607f413d88430462212e7be824f21112126424842903fe07e42b981fb0af607f413e85cd1b5e15fc0e28c0a909310a40ff857303f615ec088827d0b9a36bc2bfc11503f207ec4298f030afe084c425908a8aff04540fc81fd120624ac43785ed05da24bc84e83170476247204fc1f903fa4274118809e885310a408a801d03f207f400a8313064215fc04a8111038a09f44218c0b0abe106c42b8849042608ec495892f0bda42aa2bfc31f06420c4c214811503fe07e42b981fb0af63c0c2bf827d0b9a36bc42b8213125617b44974857822a07e40fd81fd2116422411d88488aff04540fc802303f607f400a80d70afe09ec421823b04624222214c01d002a10a404a8852885310a4088885383f207ec0fe8f03049a214c11782331dd1214e0fd81fd1e2e08b4783442983f607f4214824d04a23e841168f92885307e40fe842903f607f4428d10704963e7a427c84b10de0bb4481484b85ce0b844354849923a0b9c4394845863e0c842c281ff004e07e42b980150cb65df2421c1f903fa4b5a363c6c7081d209e2c78daa904b48f4a48474584ca1d12411c635129d1ff60958a528a97055c2a547f9815a502a000c0011b4d1fd60008e448fcf00046a047e380023a423ebc0011be11f4e0008dd48f8f00046b847c380023a523dfc0011ce51eee0008e888f73000474d47b1800239723d1c0011d191dfe26887d68ee713443e94765818e598a3acc3411ea51d5e91f97348eab5d64519474b83d61d923a2c5df256d1d06179968c8e531bdcb1c47058c5a53fa373c2eb0e091b661268f1e8d8f105429983d4838b007400a81c48d8b045411d89068d1707fc0fd815102a622e462888cc8cdb000470e46599cde0452322c51f281117ee37c899e8bf31be44e845d783fe07ec6d74587847622f22bfc84d10e601f413d45798462424a20dc1ff03f631446d7978e8287403415190b8822b050c08a88d28287050c13c85790afe161c08a8859022a050c20d843f12f5161e08a81f9004607f400a8c3b01ae06ec18f891303fe07e41018583a16a430c15190048aff04544cd457984ee050a13dc1f903fa0c6208ac11504f6050a2b8c3a10abd09ee2b8827b29ee18fa2b8c27b0ad315cc2bd85ce8a7714ac1ea44f3802a15cc931427b883615cc0118581002a09ec61580d70aba14ac1ea84f324c6103a279c0230b02157429583d50abe130e1d0840e822b050c08a84c287473e547c0822f1d9d045608a841b074510a61168ef2874716042b9980d00460f4400a8428822b160420d802307a209ec07785d70dd60e8cb9c81112e364e4c08a84f30bde17c44d444f383f207ec78141158b02008c1e888d71192233c08a96ce8747157c08983a31fbd130e0a182770286130cc0688510836256c4a2843d03f207f461d44c390a2050c261970909e609e44b544f3913a13cc4b9802703f2005406083211212052c462820302763daa279c143083634f44ad44c390a2106c4ad8573002a1574297853b12c625cc930827912d617d421f84c309ba1be40fc81fd301a17b4ac284df1816201424288012fd9130e29d827912d625cc3e3896f0c82106c4ad843f083f17b4912441b81f218342eb407780ee20421dcc32b0cda1be4b5943af8cda1b621d6c3ad0f750d1e09a816f80fa05d20a1c8b110d2050c47283af068e239c01381f903fa0b9c20d841f11c60c7c449816f07725a6c6ee416f8286239443482e709860c7c449832111fe05441a388e703f60b0409b8525202208bc0b744c3863e224c43483af03f2433416081371ffd106e20d814311ca0d1c473841f11c5106e47d814311ca21a4190831f11fe5b24449414390d207fc0fd8c5111de054c1a388e7004e07e40fe80151b5e0b6416b88fb0cce1bbc0f184cd083623fc19183211126050c471817f026a0bc47ff93fb0496408220dc86911f613340a983af068e239c35086f7098623dc21088690a9e0d1c4738329105620943ef87452c9a17d41ac841a898721a41d7827d109622c40f7807d05e6590a210c6f90bda1afa20fc28308410ebe20f88e3075e23fc32188fb068e239c0ff81fb1b5e239414188b1084307fc0fc82e1040642ba1d7c3af0646224a20fc3af063e224a20dc43111d90ebe1d788ff08360c84471441d8e521cb4399871b26e5106e434841b11f6067c0138015053e0bc409a814303fe07e481682a91ffd106e31e83af11fe0c841a388e7033e009c00a886902860ee21d7c19f075d0ee60ff81f903f636bc16288e511c60b8c14181352059) (q (ReplayFast.packedGroup 6 0x23a40b682bf11d7052c2a98a8c91d34bd4a848d4708e234ba471c5770cc123460198059045e022a467d5151c4d052e0a588e31c7a233c6e282b311a1239e010824691c7052c47188e71c29238e47182ab0296079c0f281e11c7a542471983db11cb11c471a48e3829623466cb820f023206fcaa1414b8296233e14f814c9173003c970414b829623441ed88cf0296237c0a5950911c622e447588e9055a155c2ac88e5268e36b424d8d9e91d71564118822d1bb634cc24d95df1b99238e45c82ed2865234646f814b853e238c468812327aa052a474cddb093654e20a5c8e311a2048c45c829f041e046447581bf0296014447448eb855e08cc6ab48e9aa1a376c46acdeb08f2372245cc29f041e046445c937511c5234646888d51c4d22e61ed86f103ca22e416d88e78c5e0a7ca6c820f0d9e046245cc8b92a12155c2ac88df11ca4d1c99b88e71b6236b46cf8d2f093605b453748e79172237c47293372a12155c1568ddf1bb654e4267849b14dd23966c682ad1b7d22e614f820f023222e447186cf11ce0ab415088e51b25239e45c820f0232238c367829f1b120a8c6e188e58c5e5362471c8e31bd60ac46c448e3855a0abc6de48b98de2079410882dd053e237c46888b9055e389ca0083031d8e093470948b991be23441078119053e370c091940128ce0c0c45c48e18d36154c2ab935a91bf083ca9d81188993132471a48dd856e4b3246cce3d11b236f246dc2eb05d2529a46cc1651aad235e9588d8891ab0abc6e148d1854a0a846f546ed83ce07940f086ec919f377c1568db0870f0e1c6a583891d1d23362d885ce870f0e2c1c38d429197155c2ac84aa9193126c3d448c3893632ba45fc5570ab20e6c25546ed9a9636c40b28e3489db133c6cb816d1a5d133e0b381691a6d0f361d087bc841f1bb427685530aae083c23b846b117e133c1d083cc899f133c6d848bf841e11cc23b86ed09da133c6cd420f8dda5424276820f1c96123445f420f8dda5424276820f117f133c6d6420f8dda167c27688bf2a12083caae945d1a8e3a2c4618d75080a013473c926308320e5c73148c383ce154c05e81a10202044c4e946ed9186144c37686d0918713b42a98555004a230c28b8b56918715542a98025169d22fe45f85190aa615542ac8cf4917f154c2ac8b4089db232445f851303c213b40e1847711865424be98dda918722fc461955e91930c7c2a985551192145c61b820317a1232618f85530646310c1018bdc918f039c2fa85ed260122fe107851303c213b40e180d50aae15544648dad2f7e36f446388be919311d423584731b7a36c4a5b8d9a918713b4463848f08ee123475788c31cb5231e6de8475091636b46cd88c38742559245fc4811b6122f61288eb6916f1a6c9ad4623802200840a445158b361052276d50d0376083c289851508d611d42768d791d764bd475b825126711456a8681bb1aea145475084811d5e4bd475482511bb51456107851309db4d9c20a43db8aa6155c34c84e2841f154c1ed820f183e22dc1928514841f144c14f88bf09da083c28a44ed8aaa155c27692ed0aa60f6c66d8559117a4b9431148bf8a261bb445f44ed8a261bb427688bf8da222da276c5550aae5efc289829f0a2a083c2a9855507b6336c27688bd917e22f4a918e0f1bce23061278dc0917b552412888bc89db144c14f8515041e154c2aa83db19b6156497288bd118213b470f81bb054e36b2460ce1b03760a9c6d148bf9b02357c6ba824d09da3582107c1e125ea083c0e146238c4622f66e884ed1bb522ee19480e90f0f1e1c9db48b99bce37041278d5e916f0f6c2a9855519b6145c672462384062eca1fdc00f29890f9e31186251c96545470c43db87f60f6c1f983e71ce90f6e74183db1d2d0fee2aa855925ca545c1fd8e5707fe359a1fdc3f907f6360228ac5530aaa54cc59b8515169d22d6306855912ad182637786090c0a22ce447869a916320bc3c6882b0fbe0d12457d70505665bfa456cf7905663e3a455cff70496457a454c04127bd223e32b86510b11219653984d317b50de62d5859b073252ec1bc46778cee056425c4847880e57aa00fc09f003d1a2e3a4974a8c8b097436e93b68b0f50e49f99284803f007c2c388de803f007c19088b48b0f219400f88b50b0e0c7c4474587908e07bc345811501ca007c45a832d004600540cf80c101ae1f1c18996711179007e00f809f03fe07ec0fc82f105c6236c6d788b883f3027c432401f83f2027c00f8115062a161c32241f98046005406b809f003e07fc0fc8847111e0304452cf811f860aa47d848a3856640b2450c6a92c3d227e339869a9127426c12790b88cb3093c880464583fe07e40fe9133213a0aa48a245738302191200fc573022a07fc0fc81fd013e211c0728893047622f400f8317062a233c46f888f0302147c0f680c117cd15ce32c889f013e0a7c2c285730b921a6442388c10886234c4628c790cc5227e14f85850ae6198244ec09f11891e2611d87892871226e036959c9133171c2e08588912f147cbdb489581862812449d13521460a8489e489181ee00aa446c43f13d919de25b93ff0cee0a62445cf6323ca0e3c90e4889a24a3c3c1c7911a910f02acb7048838196044a43fc5ef08025cbc30c487d8b665f2a43bd26b1e4101de03b832e802f005c6524875802e) (ReplayFast.packedGroup 6 0x18c23dec0072fe51d0e00392388deb001c41e46f1800e604a376c0072b2d193600395aa840f001c1034633800e18ca310c0072845159e00388528acb001c9e34563800e4dfa139c00704e5156600388328aaf001c4054555800e4cca2a9c007109d150600392928a7f001c95344cf800e49ca264c00724e11036003883487b7001c37a41e9800e07a21e6c6f72d0d0ede0bf86a108190ed609b84d32e790c6e00386312bc50a1ebc48a72829742dc1649092827b0c7c1044119a4de4f6a004c6610636196a003c559001204f41e6814b2bbe046400384cf1b9a209c6e895231181001e09e80072a1a0a1c75b846d1d51083e2b183b4800f001c6dc4119800e052c08c82511b710466107811902960944a9d82872a1a48b409e42878012154c2ab82868297001c09e83410296356ca8695112a1635e41ed8d848297001c1e6813d0012156446595df0296368c6cf83d9070210641db95bb0f221e6c9329541293236346c8806302150ede00388d6850f0e9c270414b801201041078119022223bc1db4007800e11ec09e40078aaa156400495df099204f401e83cd0682052c97f87910f360a1c00395091cc639e4aa08df32b5a55cc29f4007850e04f401e84c9079a052c97f87910aaa15047438eaf000e233a143c14b0aaa0eac46582872af2093c6c242879196548c0a595091c0a093c6ba414b8aaa15947634007822e0f342aa85590012577c73884190992052c3cd877124ca55040038dfd0c420a1a2b2d5091d51001e2b38565000d188616393368a830f3409e83ef07b2150476395091cf11556248813c800f0ed400383608a8304f41e683f107de232c6c0453f9d76542475044cfab7e0022264c13d079a00242ab855906fe0e041c695011cce0f6c2488e70879b132474783cd09921ef474744c9899e132424d8e8b027a5424a868e9d092236a2267c0090ab2577c72f44c98aa6155c9ad84c10de2132434d8553041e04642aa865511c913260a585530aae30ba0f0ccc119c504f609e81e088bf09e41f3c31304850ece020811103cf4af406d41e1801207847278dbb03c2393c72383b31cae0f340f385530ab2359c2078251104a117c6e443cd874e00221d9c8cb1ace23dc72b43878aee15bc2e742c38b4e1d0a0f0c4c9027a078446f8d9a83c304f41ed95731c9d04f6a2c8009841e0464004813d1a76078416194811a5504f6004813d1a96154c2ab86f1116e002409e8d4b2a1211b46a342c3801223a416141e1801204f447d8d4a827b0f6c3de80091aae0e8469d813d2a1a1244697413d91d6002609e837f0f7a002209ec009027a51e409e8009076607841618233070e0f342a985570ab24cec27085c92f063a721e6c14b03c20b0c1198db30e9a1ffc2cb85550aa604f410781190a7e1ae400485570ab211e499d84e10d06172432697830c424cd474543878aaa154c09e820f023214fc35c80090766078416182330066052c2ab8e5b07ce1654102874d0ffe5414326413d83c20b0c119814b07ae4e0c09e80330766396c2ca82050e9e1c3c004820f02320e1c45f8e4100b6527c0e0870d1b36551407e87c4870f395c6b388f7081d04f61e6800983c20b0c119814b041e046400483d7027a0e1c9c18e4f2a5222f209ec6f107662382004c6f103c20ecc34d82c30466052c10781190aa6155c2aa935b0a823aec1c3819f0b2a133c3768db1288e002409e44cf841e06fc08c43b387660b0c107811911e2133ca4083db117923c62a9855706fe13841c344cf841e04640f082c30466052c2a98555099e4e0c1eb88d58d9e14fa267c3b307b6393a1d9c2c303c205b4119855314e50b0e0f082c31a6623546ef816d11e2133c2368dc90766373424d943291f7154c2ab86f1116d23c616188d51bbe23c42388dda91ab0b0c69981e1041e04640f38559267623540b288fb2ab654a4a8e8dcd1abe044c6e889bb1bad23ee6e48699092237aa46ad33b05863624267869926ce235247cc10107e2021a47bd523049e3802465c20f023215542ac952e917b22f46bc438786fe232c1c38e6691d309446a948d9875216bc2e644cf9bb654346c444c9aae6132472d8dbd08da543475744c9aae6121423795371b350796204939683c3079c0f281e11a6e13241bf87bd1c6a0e2c4658e2c8993079446c81e70aae078447487bd1c6a13242679509156238cc465953e91d323640f381e503c223a471583a11c6a23c42388e3291e3154c2ab86f12a1222da474c47b1c6654242488e3c91b3079c0f285530aae07846cb88d91c6a23a427148ef80321f12476c033045e5112474cd972a1a38cc34c93671c7a11e471548d9841e04642a985570de213049ad953b0d3513260f381e50aa6155c0f086f10d361322376c16d0dd913b615a814c858723a49aa82c311da23642ab855511d21674477855309c2497400984630742249c77184ed02ca11e46cd48ed8aae1554474859d11de154c270925d0026118c1d082c311da13b2477c8e90586154c2ab86f10d364d6c75d8db10922083472748eb9aae351c23c8d3a91d3154c10781190aaa0c84472c31f0a8513b67578dad0922392a161c1e703ca0784a8488e91c6613b416183db11ca365a276c8e903ce07940f083db1c6a23ac97a84ec91d30f6c15f88e92a123a8447692f50dd923b60a585570aaa2a2c22a8a8891d3))) (q (ReplayFast.packedGroup 6 0x36b643e8bf88a1f21cc103436f9292218446f436d86da0dbc2874dab83ba02ec4264da99d720df26d3c46501b1368e59f84e2832f06640cb86b692130d744844da1899205124a7c563129d367e43096749b371ef432d4d71974235c45f64d97a2723edc12590bc9b2b0c441934d938a861052042c0330109214642890969b2315ac2ba94ed0415322e20292de88a3322c1f884509b1b4d6c6054d8989925a6a6c3c123056e052245cc20924b215ac45c4d858ad615dc32d4d8187aa13f420a4d7f871e35f62cb822f2c2935ee49990729af3424c87080a521cd35de424884d12a5176e1b7802a814b176c0528419297a55026bacf1d049a3bf26b8c213189d35a61c084de9acf178c1214d65a31a3edc12791389ac744f47de824f234135862ea935a9abf34ec18c82330462212c7814d5d8b12264c31996b889633d8c11990f8889b1064a7184b10899356e875921d04a23f926acd7ab2e7d355e7678ef71aab09447994d5384a246326a7d0c31f7a352e12891a09a8f09044c0883c9a8b0c0c2a082c49a8715aca584d419e2e093c7994d3f9dfe094476a4d3d96fe29e41788be29a773bcc69d824f2f4d34ee7c0824d1f4134de8d78db7218d34d615a82da9a67003c61149538b5a1a0249bc953126e0abc83a4d319a620a9415890329a6341d4151917493bf5514aac49bb85e60bac4ef49a39376268a697d1d923a2414a696cee3071e3b8c1c491c3209e11f48dd40b5816a57c2695c9f100fe2eb2694c4150a565482693c303052e15f4abf42df93260b7a68ec2eb05e2301a68cc5e70b111ace32685ce8d5f1acc35788989a2f1bec3474cf38b26165cba491008cbb16643de865c99e326548424ced9e3e45241c79150910f01244434cd782ca41ca490c92107b524062f689009963165caee497592ea3cca4e8ccb12555222e2d798008a7f0f6c29f89d0871b222c66b8f43071a3d6a66bc3910726475a667c39107264612664c6e9199125e64bc883c861b0c3427f8cf2831b03240c6430b8bc60c2a664c5e71325331e0938930995f1ad4b0d4ca5881e10541e08542991b4a04056831504813146aff88a8930300644c04c49a5564eaa185c30b04852ff6318932c896b12d421281e897f3001c1bd48df91f6088a3a1c5550e850fa646f83e897cf1b341ed4b7d8dd20c1c16d4b4380ce08a2155d0cd215e0aac7ff4adb800e0dda565d25904120044a95418b819e062a4c5d0cb1316412a4b3d2590412003c4b34a538aaa08a251bc1ed13d919de93a86769447288c86c848f21b9288e246849121fd260e4c19232942312344744a0591d212449a949d18d5e162233dcadb0cf6162248eccc7123a5a4487d49cd92ca3bbc0b48f6293774c5c76481691da926b64748ee302ca249a4d5c47b09223fba4d4c631134f188499649a59ee23dec23c8f7493474c5c76749a18be2507a4cfc5491972103a4cdc99b133b2674246848f231d26768c584912369266e93d903d1333122c82449978922123c8f14995890e122424191ea932719f433c8588931f524c4e0450f90e60d74287498d8bc20f6a4c5c2a722c9261e44782c4930b1794991888f0359260e248848f23d12606010816092ff5514b2b497d8aba138a4bdc4c90362253a4bcc30903d125de31b86b692eb46341c791a0896b01b425a49739e2e44f41c7913892e302c407d496f818e03144e6496da046059489c4969a4fa3f7a4b3c56b045125960b6816520fd258e0b2902692c33ae49a3495d8cfe057c3e2885692b707a44268742831708a40c5884d03d12566bff824692af06dc0f44561806a01642b04953926e40122b0c0892bba1c2c2b094c892a328843208a22929f05840f4494d8f8a036a4a5c1230055252608681e8928f167c6644945928a26cc09d89ae928b04dc09c89ca81c30384368494390e624aa4a0cced04a924fe05b81e8927b0d74286450990e6142249cc12702c124de15682b121dd172e16782dd0b5a172a49ac305033924ce2ca803b2a0522b64568ff6926318cc14c492f9826309c21d8c3e9227244c4978fd50496453a497c24d04a23e92496c61f206124ae2f083d4925314146e3492590e6143a491c6a903392486439831a821304241ed491f86ba0f0c05d491d998e0acc153917a9237246c15682a12065246e82182a722c1246615382ad22c5245e7cd822d1f79244e7c290e3049e4282487d0a91f1a093c87e490d849a42fa0c9c197032600aa485c9ed087a2efa25ac4b527b1242605b83d2920f2164089490597b22ea421d89ed14662efa219c5e92d150f1e1e386b1134610ca481d34d081d24060c086f90a3e501c9d19380879b14941e648ff8c82149419f48fd84c22fea47dc06b00ce07a247bc0610122017c2ac48f18556571a477c1af03d123ae02184ce91d323a4475907b09164152475c47308ea4172474d7332109239605a81e891c3588464d85f11985237e1e883cf0bc2143246bc3171811226e44d88cf919e05b40b38ffe919f3bdc0b48eda91375d4477f4007800e226a465c00727bd22a600388a890fb001c43e433d800e0cf218ec00706392306003944c917f001c66748bd800e33c245bc00717f11c0e003870290a7001c9f1484f800e49fa41ec00712a520d60038aca8b53001c2d44833800e5cea405c0072b1d1ffe00397c88f8b001cb774631800e) (q (ReplayFast.packedGroup 6 0x40c41c38e670a813a2e7438a9a9d134c0c30b4e878d2609f42cc903107b60e1c733c6cb0cc52a6e54d8e671cfa32f47414e858baa088cb0c822502ba6002741c00b04124d74baf4e81956a01f45094e7f9cfe3bda73ed683236246bcb41800b0412431c1288fbf1cbe579c82382b316f12ae672f8ab89ccf2a6c65e8e671cfa382c5468ab99c160bbc73c8ab90102271273ecb791536399c65e8e791cf729cc1788d2a9cf33d9415782b11dfe4d547754e679cbe2a6e54d8e791e5e053486383691ae646bc73d827d0de20934128913f1f7e349c6ce8e669cf7002c3594e79953605346b986d11cf239f47408e8313ee2a1460c807d1cf53a0ec018f351e623ccc35d8c429d0335cc3688e7d0406433477b90c921961aecc028e7f8726430a73ecba91ae61b4453989ed17ba01fc73d4e799ae61b4454d8e7918262de413e8a8d010630fc9b78c429cf73cd479886bb1e6539e654d8e711ae61b440a68203219a432486586bb2b3139de2cd8e758b5e173a738cba9170f13445394a9b970e2a6c6b9814d0da239c45bc84b11cea08ccc0190fb21ee1aec60c4e759dfe36dc12682511e3e3b54739c26129de003c6464e719ae61b445c38a9b029a5b8c738820305da3bfc87d90f70d76271c0408aba9ce335cc1b486f1180939be53482e31701301653982e317112e1e1b48d73170e2de434d86f10ce6300454684cb05ce30125c3c3691ae61a6c37886731cda2ea453984cb05c62e1a736c2ed1cd70b8454c4a9b9ae62a6c368836904fa05346b98e6b0de209dc600932516f212c46db833501063bfa735c27d029a0da46b996e30de209dc9928e69040615e62bc8efe9cd339a417194309cd32e2c2f68b8e953735cc1b4827d0da2053454d869b0de209dc3398c01264a30fc5bc8f030bda0cd42658c34953709f40a683691ae61b4434d86f104ee19cc992828705da0b847818a9b0bda2a7a733cc1330062de2600cc01150a0b9c5b8429b82560a6a732d6172b9d38be70582ef1c5d109e4c683d10a06109c0f44e63888a2802730c85b085538e687d90b711e24022708ce111c720a9c1599136994332844ca490188aa240272fc27d0ba534a620a840f09f624aa63ccc79299d204e1f790ea884734a420743f59026108c1fa4cc1888a5c5a4c7ccc1131d0fd61fa91e907ee3f3272ed0072ecd281650285469cb744748a591c1014a4732691cd231cb328fc21f8cfe9caf136c9ff4e5589a629ba729c437184d3946bbc900721a6433c05290d09c9f43a423c90ee9c9704ec09c8a5099ab33542638ac28dcb57543724e49818e095a723c1e50ab914462168a330c0a56021aec35d0a2139160dd823c83cf01040f340df81be3ae4bc14e43836a07a2720c12b280538fe12a8a8304aa2db41758a628fbb1f742714e3d85365afc4054c758a8e1572508c2e718e9281643983da91d32814474848f142138ee41d8a6a9c7358a48564a8385e62a0a71bd5b70afa2d3271ac9291bbd38ceb81812b8256049c0f44e31931a0f4a717c2e115392e3670582e317191b9686986e51f0d38b642f906c9c57005c2a14e0986d23822714d6bf0f7926362ee898c8f1f5bc43c74e27ac122b9a712c85b1465118e27a846297632ec45da4e23987e60745004e218de2294a70fd26f111938762638c2e95070ba45414e079c0e2fea5e0c441086a2f023c7c78f07b5386e99680d89c33303c1ed421d80ba169c3a9821c90af19d442b4e178aea15b42be89029c2b138c9558c2d285131c61738c709c2715d42b685ce9c1f1f3ca674e09873e28ca703d41724f9343e57384c71a1d338650e8ccb087e338225ec4bd096e05645a84e05a58a54b2701cbfb081d14ee29d8414911b2f644468bbe9c03216c2184dff83d604dc29293ca9bfb4c2c2aa4df980264cf247bc01911ed0ed60f583b491f30e3c47c48b18a2e22c2684c6f71a1137661cf8dd8932f12244cb488381d6220a002c56b000918de29393bc852f18dc14b43c78c0a0f1a165c407059507c61cf81f09bef13d4201856d07a600842b7846683b707b40ed403183d600c2684c2eb1a11342e37d92b899df14646854ca39c16328a42bd6b710ad330621c8cc1159e13346774df3a5560884b4a4cf1a89203ea4b4c3d712d11b7e36f91e51fe20fc490e4cad99e20fbc6564cf1a3360f648d04ca188fe33c24cacdf3132a32826fad231092241fa6f9d1e323ce123c82b4df1a25a48348fe921d014a45626f1cdef207a11c48c348b39bc622ca29dc53b081d35e68538d7921d5346613e801f1a3133c62428cf09bdf11b424390449bdb24dca274deba08612448d14d819b02103a6f4c7fd0589379e1718b829bcb0b6cb5b884c942311dc50891e09bc7378c1f683f3231921aeb5b886a9bc746848c283f9233d22ce8d9918b07de467a43ac5bd10ea22ca166cb8917ba2de45ed82cd173112ee42484ba9a3317fc68c4b498cd22d22502d353140a4d844744ddf8c4222da6edc557002d376658d964103e119ee33d83da9baf0124a5a4d43844a350c1114dd58c065e2a14bc307052d374647d92e09b9f17142c44dcd8192033c0154dc987ba3ce26e2c7bd279d370e35483da828304fc0a0802a9b83034c0894dbf9b3e0b726dec2332bea0e3c6ddc389219d36e69788f269b6f08cc1168f0e9b6b155411246b78d6e081a6d8c1b51291) (ReplayFast.packedGroup 6 0x65637983350836005c0ca814d10ca171413e8a8d1382080c77b90c30202187c7c090cb11162b0c1f783dd217a48d4860488ba186270477b81011f02222c1cc840508560264567488b951a42f4323846d219a51a486246f3802e2ba419ac017066a382c37982f116f11bce19a80171c162f6a19ac3350c9f053420d827d002e1bcc30f91af049a094489f8fbf2bce193c5bc8e732ebd193e82382b3123246c431993ce866b106c00b83351c164d6c5bc82e504f2175219ac4d3066a106c0a6801704fa095410193491ded106e3278a8d029a106c00b8e0b1116002c9ac975e9117005c32784d304a9193e20d80170c9e222c70582ef15d9222e327841b0406005cb0886f28c9f005c20d864f05de382c574464f829a106c10186f30c9e233c4458fff064604ec52c48cf8836080c46780172256191c86648cf8836080c379864f002e233c48e832314ba080c09d8ffe923b222c467d81115e11bce0058209218d1036086840c8c9f106c10186f30c9e222e19181468c9f005c32f84d30c9d1bce0a688ce8c9f106c10180171a4a17b432793552635193e00b8d250c96433220dcb79002e2a6c19a8017001608242e6888b0c990cd600b886485cb0cd453b82e514c90cd61788b8c8507237469d4017866a2de420d8283032a053419a891d0de60c8c0a38a730b82226c15682a11dd640dc4b281ff0c9e093400b85df204d1bce0ca83350506106c48e8a730d26171c2e485c1029a36dcb5b89410d265adc2e385c90b820534375815b0c5e226430585df181609fc08689d10de623744308e65139936de73490f9139a0a849249178923b17240a68d7306d21bc46db8323062e23040a3891c9b6f39a4b71441b8506053419a8b79218e106c602d0c7111646bc2a08251049a3efc89f8b87815a175e13296e8883735cc1b48b8685070cd45bc8283032a0cd42eb828708363012141c33505062de255ccab920411abe89e91a1049a430a141c33511a629cc3578693032a17042e3814d05060c8c00b8553028e177c09c889b26262ae6126904a85070cd40ca85c917b229cc3578bdd0bda3ccc0b3904b050e106c9248b8922ca0a0c5cc8315028d1abe19a85d79d2a1a6a19ac5d7032a36dc19a86af1cd62a32357c2ed15710cd62eb814d032a36dc2bc81fb0b8217242e386750d36274413f821f04d209841338e210aa61ef435784b118161b6477f95e705364024ba890b705460cd236cc2330db136de2e085c9029a5d7c8638db710524c94b15806704c244fc1258fbf1c86399e13b95189b6f05346f08db704d2274413f4db7911615022bccdb70af1274633a827713a124b679a88c3a22a43322ebc1950b92230c2eb892d17dd37ce2f68f02925b175c5468195125a106c2eb8e1c98af08b476e464f8b82171c4a045d791860b841768a9911860bb44968693032a17042e385d718ae193c43880170de2182c0ad83172caa21e46cec157059d315e2eb81950b8e053462b86eb02b618bc44c860b0bbe3674577827f0bae58cc6ed82cf1e06357c2f888611589376e47d8c229b3b053457585ed1e06308cb1988fa98af06542e385d70b82250243ccc23003621e2496c8c31ae60da4378892d17df2a3455cc2e7180d230e0ca85c911862a3455c93d1118606545f78323162e051c70e81371136106c77085c11803284c117901097df30fc62185ed27a21a4c2e08f331e0601f45008277264a274661196b911f618bcb19441b8b8e106cb2085d52556274494a8df32a3e181c35785409573230c546869b0ce63872509d24f2c56023a461c1950b92065446193d1142609fc101809f0b8e17044a082650c1618b469d90c508e2579c7ff4a138406230c9e8809f032a171c2e082771282284c7ff84710906121c86290c9217a1b3c4a34a13828e0c540dd96d31a7525063498e8e9187080c6b98369029a43341ed866f0ce611bc24490c526623ffa315c79b0f52422a0cac8c316f2065446196830c56250473c8a1304fa39ea509c1950ba525060ca88c30c5639f2461c1951186250412a8e8305e62a32461c62b032a230c55c8e829187065465e462b832a230ca5f86cf26ed06565098b79142629cc315819514260da46b982e30de22e22509c62b032a284c1b48d73151a0b9c3788c06942718ac1b48d73032a24b63788e6c8c573a1c31544f1980239bc17082ed15290656509800b041206542788f2f1cfe35cc4968a6300fe277413e86b289e3431c0058f2f2ebe080c2d884f1300524b60058209218e24b47498d73170f46c46ce86f1056618cc14c8123208d284e5098b870329284e0ca814d1ccd06565d48c13156a06540a682031dee01f40a6820306d235cc50982770de24c945f792a518ad2a6e53982f117b5230e6ed8a9b297e4f3a445ce91218d06569e881951752198c1018c128cc709f47408ef6832b4f44749859920620e1c2e785b117523a343268e97156a16bc85f88cf032a4f2446190c4832b16bc34985991116072c0ac94570cc622f40ca4e979d2e0944126822f07461fe48814e979dee127c12887f91d9d3a5633982869cff4f447498b8727a2399e73382031cfd3a4e2cc90c7125a1504748d1af04a209347df87f9227d3a3e2a987bd29b13a362cc8e8b8b9e16c47814e6789a22a326edca9b1d1618ae349801f1cce16f46ed85990cc618ac1034e678b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1132265c01709960afc002827d003e005c26586570caa198c3498875111617246b685bd04fa007c103898d10e60c7c667c54308160372445c5c918de0c6461d816d07262ad2265c69b0cde19cc265930d24be51ac44544cb800a172434d8673099619bc1b48d730de216f400b831f199e39e646c8313024d333e13c8e73062639e2331c0170cc60afc986869b24be51ac33786731117004c70d4663800a005c13e801f10ea222c34986570b92333c5d485bd0ca217fc15c866304f25ae2667c5c918de34ec24f8d6d199d198e34985bd0b9209f41ed8c6f1a76127c73d8f03221a3a5c1c986629cf708a4b15822504ce39de7219518911700142e4869b0ce6132c33783691ae61bc400b83212b32222c73b831f062609e40938e799a8e357a445c5c90996170c2de888b13a23c0c9a685f119aa2474046840e9117294c007888b036223ea265cba914e6132c5e44e778de216f4739c279044939c600c819d11f539be1148219801e08624b0c1fb056e012426492ab12c200aa093c2c51bd20a740098021024e252406b4e6d93260b62735d4ef04c2570a733c8291cce4c9254dd2b1058a0da46b9831f1c42019c035951912920c143198a9a9cd30c4c13b94649cb3194472c85410c9a177c4474e598b3607f42f1940b11324a72635c2bf1ae60ad46354e57ad724c9232ccf910cb242b2707d41704fd37ce6f98f01045a3c426f9c233046242526f7c485090e41326dbcac50bda2b226cbc5990b99343e1348a8304fd31ce18f95b898df177c2f1854098d7056c9b24a139cae284a600c1bf2a89116e0dd804908b64a025c6c26106262a76185948f2da6492c1ed82d512f12a6e3788a9982560a72541c2772c320ea24e8cd3b123b06ec46cc04913be051408684c8910b0144be648558626090203ac07d03de2152002c0750ba6001437ed30d0b3a2362327c2e91531001603a80051c1e01d400285990b9a16bc2d687cf26b6594c354864c809f0d340688054800b01d4027864f15ce2ba419a800515d617b437e86851ed208cc88046f384c23a12327c075066a0014b08864f0bda1bf40b68f69090a3d0a327c4d31a49001603a863f0f9e174c027859b073217349ac85ad1e06443497b834d26b65844b29968b0bda00144418e5888b704346c44075809e0cd403a8ae715d617b422d8ab50c9e0e3222dc07508b60cd45758ae7009e005c48e8885063e17b4379848709123d0c8f682bf12bb08cc86d48858b82171c57585ed002e4c341cc8f03063e2bac37c85ed110a2964292895d0c7a1a4c328888f067e26344168e61101250bc567495d9ae60da434d82c506261bc4710866f2b652476573801702660c7c379ca590a4a1bcc48cc313154d222eaa281450036215c11446f38df217b435081cf27962a040f682771381193e986859b1d15176e37c85ed018e149c0d587370e72202441793a088b70cd403a8aeb15ce17b400b8f3308b622142e385c10bb61a4c328888f131a466c160904b090e46341cc91951cc2468420c8ace8c3b52e423280130042006c6f288288bb71bf48db848908de412c8d480510c9d116e55a83910716463473b919480eb0cd4027801700ea566430e85ed08b627342ed86f3113d116e19a80752b3218742f6804f08b619cc98d869b0de74bd4746461d89a232ea22dc88b1e66020caba4075866a013c00b85c108b60b9c2ed889f0c3a273403a8c730bda31ba30ed2f505764aac5098c731be631ba2edc2e7111627341608d7306d21bc430e445b8b820cd402780170de618f4349891d2636027c97b888b12320c7c22d85ed16a604dc93d8ee100ea300444d445b96ae04dc770903d00fa37bc23f8a3f2092267c2a183a90196034422d85da923b005c16086f3866a1bcc98d889f111524669868399069a226c128824d13464c4c056968a9117343c2f684c71a251bce19a86f3113e343c2638d130bda1bf68db848523191bce2e3833500a2498444f8d0f098e344c2f691b7090211bc8d991a90dfa541a327c31f29a518762638c6a866b0c8400b404f809e21920cac5ed0df2225a027c04f14e605a40b68bd9002e0a1c339972917ba17b434d82c11ddd013e7388bd9009e03f40ca8bb30bde1ebc8d04195809e03f45ec88d314e6005c0ca8399069a0a1c33997292d162f74ad885ed111a46820cac0fd0752065430e8f2c832b0ea41eb80fd0b8e0dfc00b829f02ce06549c183350c3b22341b38286866b430caa39042832b03f48c292f9111a040413f926f1f6e0c7c1df93ec809f2f64469801713da013c5d985ef066a0e640ca841b8c1228ca19acbd907520a1c1b38195aac24682027c9ed11a6171c1bf8017053e0f5c19a81951e4e4e0c77b820b009e121c770433587320d34143867311065a2a0caca7302ce0f5c4f685c706fe005c0ca820b255e013cb3a92f9066a40449b286751a690cd602c95dd0b2649ea0cac3a907ae27b4539837f002e065444d90bd066a422c13b9618866b0164aee8593058243320cac3a907ae27b4469837f053e4e0c0ca83352216372c927806f268e365c068895c866b5d4c8c641958c3a0a1a00bc3350de6065400b82ef1519005e00b864e832b0cd453940178836005c0ca888b04f224641778a830baa1b1248cd35b16f2175417248cf84f25862445c017066a065412a8a7705c22a7420d82791ac1) (q (ReplayFast.packedGroup 6 0x45243a4911b2a9e55fc3a9805904b60c0c10b82c922d51b6614f92b10af236cc3a687810e9e1c3c1c7837f1c26093436c80fd11124544a6086fd015a375c83746fda562034c06588d90bae502c6a282468db31a0c14f831f06260be44ef957f12c5022e2bc829f01163bfc7b18f3f02964e0a045c29f0116435c8f2911b0b22093402c97532292529407e80ad2ab2415a045c579053e022c2cb938307ae052c896975511da03f44b28637837603720a5c3d706423992045d0f91026424c02c858f006a15e43fb96f30f221e6407e87530e2209fc045825b1136085c15b814a8bab4ac4b0e44b1853e3cbc8d791890baa12c469b946b208e0afc24891b08963443c79792b12ebe12c486345d580160dfc1c285cf0b5e464a258d3832ea60f5c1fc80fd2bd646b216ec99305b9117e70f827e875359041ba95a50b6e0b72146c0c7018a272208cc5ed0962226c53c40df8052174c37e80290232166c9ac850b0c7e1f3c324800501be302c6ad93691c0234dc2bc81131119037e01481190b365abc9ac85d30a160dfc3248005002e0a7c026845f0af20ea407e8a331916175414684b1063e48746f883d701bd17560868029000a438487390eb2f0610646e08a6d11b2226a1d4c0051cf2005a08cc0290ba60dfc0028017053e04646058b8d075215e42b0c56101fa175431b8f63225a47942cb97548c6f09442c88ed52eaa3e722eaceff21ae43e47c590930b1e0ff4b0a456198160a7c13f825b063e0c4c9918d8f0ac24e0c8f282511f9515866c78eff21ae3e2c849856101822c0a1d4d0c72d3e4624baf9382823300a42e9837f0c92001400b829f08be046407e828d07522a0c2588f63225a47940c1921c8963093488297531e3d0ea607e85d306fe3bfc86b90f921d60fbc1d485792e8e424a1d4ca830ba50a3613b954e8233005c002802908be174c1bf829f02320a3418f80dd07ae3a0419ac6d909610a363248334823300a400b800508be174c1bf8eff21ae43e42c78119063e03741eb87f70f221dc4014827f0ba6001400b90eb075216bc2e68599051a15e444685058c1a39fa146c3a9063e5464189827f249e099c68782c712c238e414682d105a6159406c87c507b614140ce41198c9249a49b48579015a435c2e990eb07521ebc5d9888d0b5e04642e684070b3243dc24590fa88bf192404b8335862655fa014c45f066a09f400f8005002e17242e188750c3e1754014930d181631bc2f1808d0de235141629563106917565c68c0b26ca0afc6b986f080530cd400b827d003e21d42e185bd0b92117c002829f131e497ca35800f0c6e1754014837b0ce60afc34d45d58dbe17242ea8e851d0608c47438a688bab09f400f88750afa170c2de85c912062ab42ea89a28c6f3cbc8c486371cf5263e36f857d139a302c2bc8c6488bf0cd400b85bd131e0cd42e485c31ada4ac419a801704fa007c43a85c30b7a1724002829f18fe15e474580292c3a0e341268ced0afa31bc9a6869b08be3a36339837a9d170cd42e48ba890ab09e442a4e7d9cfa29a2743d31712ca059412790269b230bac5c1498f84fa09e418f951925c10cd619a925f001e12bc0028335261a4ac436f859d04fa005c4c785d10b5e193401482791b223a14bfa83130642103c20a84fb2615263e0028335261a4ac4a35801706fe39ec4c78e831d0a08c402c82bf1d0e3a2c6facdf523c93a2e127915122920404bb54e879f963ddc2488ff29d0b3d8c76a824f1e3d3a0e882912d049e3e724c7c335002e09e44c74e7ba5621844797919d1f7e46bc8c481010b1e114219ac005002e0cd45c68c0b066a39ec00b4e81a706479412691489cf709f413c831f2a32308a19ac017000a0cd473d8e80939b462496189cc9d0309e4bff83e7181539fe07c827498ff31fc4e64e7b866a5f3c00b8005066a39ea73ecb8105d62eb273dc29f04fa0c7c06e83d7139a15e430f83131cf652fca8c85af06f653ec2e896411d7216649f681269cf700a45d449cd9e5e431cbaf9189270618de1c7919c866b001400b829f0c6e15e413e83350a1639e40028c0b002e09e418f8313048229cc0088021028a268c44d8251139939e618f8d79809a0dfc00f829f2b72546494080dd07ae35e46f8813f049a164481391051e3e0594476445f801e5464ae9840b036e001a19ac3a90b7e17140028017053e18dc2bc83351cf21b7c605845f0afa319273cc31f0b7e187c13e95191cf20df475c93ed1b4e0b1273cc27d063e546406e861f003e5904189813f197b198c3198126866b187c19a4c6592062eca31bcf2f218e443cbaf803300160dfc8d7919d04a25d2c7df87490e9e1e6c3cb92ff2312142c91a91932a8246622eac27d04f20c7c5fd840f2641143e11d863689970b9c63244af84f2308a002c4cb26b600142ea925f002651ac2ce930d099639e465e85bf0752036430f827d003e22dc257850e9cf3175415f8016931f0c4ca36497f862651922eac0050996187c2ea83358b320cd46cd488b815e24aa432c07d1439193e179864e8de7263ca4b45d58de6001430f84cb002e4d6c331863304f2175418f8e788de70014265801710ca4d6c44586f32c820c7c13c831308be20f4120857d02b225fa445cd5f04f23a12331c91d058904fe02488d9027e0334015444d87464434781825107ee3bdc86090bf0202) (ReplayFast.packedGroup 6 0x9f400f85750ada15f4bff8a052cba254a2f3c00506421574258861f04f209f400f86fd12e659042a584e517fa0dfc2df85c5073635742f389bba8d6249a2f3c61101be3c0c1eb827d12fe211c2f38e97014925ce002861f0642157437e852b06260c7c13c889b01ab497ca35801301a9104613e801f0aea15f4bff965d0821226e331840f17f6357a36ccb8916f20b8c53946718ce23a322a9d32d124d0a361468afd018227922a2c27d003e0424405413d8d3212c2066c3811e99001600284b10b92226c36c80050c3e09f400f84b10d2e04241ed82791ace172409e814d09e2250c2a280050c3e09f400f84b10d2e04f41ed82790b8616f443986992bce07040da80cd298e25ca2a2c0050c3e09f400f84b10d2e042409e85c30b7a154c193413d800a187c13e801f09621a5c1ed85c30b7a21cc2a98699063e26b409e925f28d6004c6c9854512e722dc474413d800a12c44d6831f0c3e09f400f869702120f6c13c8d670b8616f443985530b9227342a283f51876357c09e8ba0928704f461d46d9800a12c42e486d91137590427046d9800a187c13e801f09621a5c08483db04f2359c36c814d1a76001430f827d003e12c434b81090db209e42e185bd07b621cc2a98699064e579c0e081b5019a531c06ac8b7124d033634b83db0b92170c2de827d003e0354066840b12862634433863109c2212444d80a68db309e4002827d0c3e12c434b83db0b920c7c4d68fc1061635944dd86d912ea25cc6b1824f071e3b3a4ddc27d0b86007c2de861f137612c24e6c5c304fa007c2de89bb8d2e0f6c43985531b2526b618f861f0d2e09f400f81090d324ac4331499d8022497a43bc8772a5926664ce903d13324132059c0b307a5268e22189ec933701fc45f49939c06302a09ec4df071e0c62002c13d09d20012485c90b1751263e4f882f1136126160f18daa92cb2c1c1758af692c72bcc11d8af892c30af49ba483b907638ec54382ef158d24eeb2084e2917f26ec4f8489b800e1f140f488bf01b61094205413d896204f42718029ac8200a4358ca730d622f6a014c02905e631c2444c1ed13811ace37b86b310eb205434346b38fca1acc526941314ad1ace3f28785274a29fca1c8aa48d630bac5c442e585ca38bc71f466391b232f2315c6b117650b3628f8d1a827b12c427182cd256251ac2e282090c3e04f4ab683211336171413e801f0d661524652867a871b24ec8d442cd8962187c13e801f059a21a41908323040e138c6e28147094a249a166c27909620e6c2e285bf0c3e0dfc13e801f09c6366cb20862b071a34ec43a85e90b1214fc3198663059921d66cd89d11a7612c42718875062a0c7c16648758afa12c413e8a7310ea263442384a5135921d613e801f1a3221cc667438d97f621d4207838c8c57126413c827d0c223c0c6dc80df221a5d241f78875093e193c3fb824d0f2218ac85f487597f6106ca328c8d085612b4184800f117d204eba1918c814b42fc84e90c32116029486047af9e6a0acc77047838c62118237ec7bd299d0b961728e3e8db35fd46b88f088d6716fc2e2827d003e21a443985428d6332144f6465784aa134c5464651995a46348c191848c9f4274881822f1e2d1876927822102be36a442645d5803639c22bcc64124990bee17c82fb040915861748a968a1b51b418992b28a1315546e844b38966269a258c55f00090ea6c0383a8853304ac14c445f8582197a226c6cf0a91106e18583da882316244a9898c871b353c6ac8bb2866b16bc5fc423fa14a3e2412790f283fb08fc13a414b861604661ed864d0c1d037e6af8bfb0899025e3068d1101f25f0a045ce3503d101c621880f7184500a63278ae8802f37bc81e8489231d0016045930d01be00a400280170b3601c40fd8b8d0b62025c60585cf029631cc1cc86550d26520415c82c114260c7c30e85091cce5ae413b8119066a117cb7d8a728233226ca8990f680e3022c2cd930d01be00a400280170232302c1c68d730d66037c00b800501164c3408c8c0b071a35cc0fe84b1005217041cc8d5b0ac259d420d93a7059e01c4bc1831f06420d342bc94d30822100c2869520882358b4208457983fa0b144c281ad28ea1044a1685428ac309fca0b888c871b07f472c41278c9a162208cc0df02320da46b9808b261a005c18f83130d361bc4337812682330014045930d096201342cd80df0052005c14f8655180a0b0491a8d6d24c20dfc1cc831f07ae35e45ec80fd071a04646f8438d83fa0e32258c5792ebd0e362cd865118de22646b6412791b2049a045c01701162e3406f8005071a31ac605438d802e022c5c685b103f6037c014814b0caa195c349888f0b9e263418f8d0f0bce1ac45418cce8297247454d4097a5524ac404b408b81be1a0c0148005002e12c4045946b0b3a0afc15a8d731b5e052c1bf86b2829737d41c685610296446c82b977722d5052e14f858f02961fdc3cc878305f20bd40b29019059240da1c6c38d0462158679f8eeb09223d921c6d11b20321244897408b802e001401484b1011615e42b0838d1a7e58741288fcb071e356a2b0c29f0ac1022e00b80050052037c25892b101160dfc70985d50db23d8c1268f1f0ff2553cabf82650a820c0c33146d9802e00a406f800509624ac404585d506fe384c2bc829f00660e34126974b0db2))) (q (ReplayFast.packedGroup 6 0x187c08446b79696210412a46b3934a26ac7e48fd08d03077c6d646678a4a2c0a331c9a31765179e45897ec8a7f28740608b368a1f33ec67244118b5e07da1e3c0b111c90ebe126902486e3004caf2433d867a36ec77c433d87020e3c77d42f58246202a0ccc96f264104f65db8d9114d5037e06f84791eaa0e047a440df819a3d7206ac3f1242e11ec83940a7894a22f203bc3811dc90016002827d003e09e430f855d096201dc0a69375014e172409e84d90d2e213c19e81090836208c19385390382357c69d84df1286401c5b88ba1055e1dda053c0050aba12c403b9375029a187c13c930f01aa029c19185390a5e070406f8783124e20ec69e96730eed029e06a8005096201dc2ae930f26ea053430f827904fa007c05395eb01be13941bf85bf0b8a0e6c0cc82e5107635747ef86e50eee15f45fd94ab055e10420ccc27d124e34ec31894ab17fa269c058842b2cbd037eb2082e5124e34ec252841a814f09f400280770aba12c49ba930f01aa053430f827907ae4e7429580a7081e2fec09f964109ca1e0c1bf89271dc634f461d83af2ce6037c4c7813902023dea09fc2e51a75029e0028077273a0c9c2ae852b07ae09f42589375261e03540a6861f04f2007ca8c8847014e13943c1837f0b7e17144938ee30a7e0b9469e8cc92ce60c0c06f8165201e40ec82e82a12705037e53b8a4714e233bc53740d5800a12c403b855d261e4dd430f80df06460c5429780d50c621e0c26b84a52ffe1ada06fc005096201dc2ae930f26ea187c06a863101be13942328bfd104616fca018681040d037e002861f0aba12c403b9375261e03540a68f0304f209f4b2084a7094a0b94103841b17ce022c27b864f0a8e22dca24801301ae093c1d140d58af2249a053d64105ca249c6ef84a3085633c203bc00509621574289861f04f209f400f829f06420c7c18980d5014e1a0c2de85c30b9204f426c8697109e281420d882307ae037c03b82c71b5e0b3c6ae82f5056a0adcb05898d0efa103c3a9813f202e34b46b58d2f23f2124482f40778b7a09f400f85c30c3e12c44278873027a172414f84c1135a066492f946b001e0dec1b88ee302ca269435980771a5a38b203bcb81174a01dc5d3419992860eba06fc0050962029c30f855d09b2213c411813d01aa037c6d782b70af1037e002855d0962029c26c861f109e208c2de827d003e170c18f83210d2e281409e80d504f226ec28740a781aa0014189831f06420a7c258855d0c3e09e413e801f0dfa179c05395eb0a8e037cb20854b09ca2ff41bf85bf0b8a0e6c50288731aba19e40cc83c7051a1044a3589a51dc626ac0b28fc714d626c421c8a6c88230a341d784df082230ea06fc55d0a8e1bf413c827d12a60a3412180df0b3a497ca3580130cc62ff44d28ee302ca26ac53b8a790c823f42331c01f0cf6135c27b84fb1cfa3b8c7ef899b14d5037e13e828d003e037c26f8c3b128616fc2e285890c620ebc208c77707de11e47f640a78bce001430f855d09620c8437e80d506260c7c260851304f209f400f852b014e590427287830b7e17141cd8d5d08224ac4a35850d056a103c16b82d907560ef40a786671dc6198c0b2816b00022694359889b1612258c8158641160d226e0608b9713e6276c4f386a111751ace57c80c113c1198e53b8a790c821aca208c00504f209f400f8d5d0afa12c4b2084e506fe1574295878307ae0a7c09f8903075f137c9c1889b0cb104fe002855d0a5659043c183d7063e0a7c13c827d003e25fca8c813f108e3b8c80b8e512706163469788ed1cb609344b640a7800a157429585e70c3e12c419086fd01aa0c4c18f84c104fa007c33192b10b3a497ca35840f0822004400983d5116e3b8c0538371117e25940b280c113490dc653c8a6514ce29c41d78a6e814f17a4053837109ae1742331c00501aa179c2ae852b07ae187c19086fd06260c7c14f82790cc6103c5fd84df12864e0c73e86592cba1e0c44dc479047d179e002861f0aba12c419086fd01aa0c7c13c827d003e179caf58547113659042a584e517fa16fc2e28a0510e619e40cc89bb1abd066642a8bfb033259fa44dc005063e157419085e70a8e09f4af5861f0dfa03541898279003e254c1218d5f0b3a51ac4b985788bcf001430f855d09620c8437e80d504f214ac2f3964109ca1e0c2df85c5113626eea3585789137001413c827d003e35742be96410aba14ac3c1831f1136240c6af489b84fa007ca8c813f0af1179e287925f28d6004c45b85799dc608c480b450f86260c7c44d40df92862d7c5c889e3175e2e842878afa81ab0014258855d0c3e09e406a813d09b21a5c427841b1046037c4dd8d3a81bf00142ae84b101aa136430f884f10461a5c13e801f063e0c842de85c3140a04f42f340d5800a0c4c18f83210aba144c13c827d01be0354af58fc117262ee45b08afd176e08ec2bc40d5800a187c25883210dfa0c7c13c827d003e0354b20854b09ca2ff42df85c51aba26ec2be827d0bce240c69d45e7803e546409f892681ab1574295861f06421bf413c80d506260c7c3318e031a75037e002861f0aba12c419086fd04f209f430885e72bd62734b20854b09ca2ff41bf839b1376037a4e6c31f0aba0c842a3827d2bd6187c37e831304f2007c4a982431a761674a35892712e718c427b812692a7) (q (ReplayFast.packedGroup 6 0xc8409f43c38f2a218c49c83c309ea072c25c88eb096d24e6a2c8111081d218ea2c8111081e56fc43187950a621b8c234828b021e09f41e183c109fa158c0f4827717f65e8c1ed897b11d61bc449c82c51b2923ae13e85d30f9e18fc475497b8a821bf2475c0931aed218e3ca9459022213ec2074795a8b2044420a46e3a8b2044420a853d04ee2c6cadf8111062a0a2ca2c827d063e1b8c67d87952c82227c09f479584ee04442349459062a1b8c58d95bf0abe302c1438d3a8e0f0da4b5746e3a646103a234c4690086043c2648a088bf3580c70983d488d35164087811111d606fc20a428ba8b2043c088827d282e10c4b8097272b622c6c37785ab0c0a0a2c1d380930122157c43584690b325abc37185f911d6515c516897a8dc71b8c44745f98abe49742fc802b0dc7027c46945f98dde157c01386212d161b8c5fd8993050f0a1c26f84870b1617e4806824f1ff517e611682512035162e7b68f79049a3daa234d4171636043c21886ef012621ac0488863074e157c2d5827d1c1218fc789968b00561324162935b05ca31b2145c707008600b40889459021e10c413e90310b32162cbc383872f4a174cb8086ef282e2c6c20b869b1b2659041458469273a1382234d72708d2105428984310be65c04a0b827d17f617e469d8e5d0d660ab4157824b205517e66b48c19182217e460a428b9b5e0a2ca4e83d701fa35a461d879509bd364e3838043021e10c413e90310b325e1c1c38d93058a0c4c7d44d93821e10c413e811128b25e1cb8094171b232fec6c84707822251640878431082a09f481885992f0e0e1ca0b95b1013601842b189d10e0e37a42eb8d919a7613c46b4cc3b1ad2244a345c7530d15363e1628313153135461fc8d508f0f0ca407287869af302742584d7184c22e349594c939936283421f8c928ef71b9c3bd96509acb034c46c4d639fbe2fec26f4d59983e110461f4d45a9ee391a69fc0ad27b51d16185874507b5314e7719755202d2ac6877922504a23faa36ac6d519d617b467349a184fa268413e8db6952b129c4d3415598a62ac40aa8a949a7b228449586d09a5f26345f94d218d32343a68dc48b20e1346612891269a1f1f3c9e74cfb9c525362679c8710da133c636d86888dc7378c371487d90fa0dea676c96d0466248a640d7811a4121066408bb287a7191c42040b7816e0f4c6e348c7918e3972672c465058933864939017045a3972667c08710251636679858c99930e84be74cc183f601bc0154cbda282432412691b2995b455412690ee9957167c0464ca5adea40c2650c6990ba50f4e28383d291c715ac47149839306420a646d6fd16a5246e1c2905e8b07246c2c14c8b9226302c1c184de8487090c2ba960a84eb4eac13a85052ded22b6125824d1159321660f8e53187d3206bcd8ba8912317c472443dd87ba5262098c1e302622242444c1eb1111074e1268fae8207074c0814c7f87de3b62639cdc91e8519de9ff867698e30d9c7304a2394464002635cf871fd60acc7b945e78cd2179a632c45517a929963208d2286bb3794374835c8cf717a4532867a8ccf199c5ee40bb8176023a602c6032ee108ae2aa822a97f319d44c24bb98d421a7c64049718dee1af2136c26d12e12e5e37d86f916b5231e1198ee28a2f310c28b8c3686ab0e5c1aa44598df2231a19ec33d2be909262608ca08243048422c41fd8bca0922079c0f303f909c62ef8270929707fc4a5496b803e09f44b5487f888221fa1f4c3d707d1076e19681da86df07ec1b7495b83f6256a463c43f118d295e1c7976a908f175c4234031865600c24e6c9cd0ade4cc2166c2cd16a90dae1b58a5682df0bcc0b74b9392ca291a05dc1dd03c602ea5c4c0c1162d2d862eb83da95ef0dc491b493b927658646d14af3a48a463a4c2c98505b5211e42383da95b705a40b68ee6939703144e5427184e25a0233cc5770cf25ae20b1c23102c525b64b68f5e954b04ac14a4a9b95362f342638a769537131472a4a4d83da1114061930092132934609474383be24242164297852e5bac3a140f7a4de586407b44a1899a19a40a9942709412a0e80290e908fa43ba4e6d5070322273253fc1b10ac5289e009963a886b110421a8443144d022e25384a50115299631a84b694af22442184a4d987e111c50044bbaa8a534c25d437791022b6a003c00706ed28962ea92e0942713144de49df84e6376a166c2cd1a490f967b983e520c9276e01a803d1db50d8e24c836293a306cc10c40f7885a10ac07b9770939b4cc4a838577124926b64d68ce093772704567843f15cd26b66608a25086e28ea4cdc99b07b5224607a8890935704ac41a49a58bee17d45b1468190461a046d684f9106506ce0d981e8934730544fb84451819266e2aa860e931f434c88b822f1e75212637d95d71a2d02ee05d884892e72864661843f195525be6fe92e0924725bc491897286ef137426c837692ff18c49984973a1aa43724b7d0ff21e243624b6cf611e7a11d47a2496396ae145c5a74953a1ba3d14117911e9247122c23990f4920700e47c348e796a6274c21f8b4091cb505c9278504917f5e949ea430f861e307a45ece1d15190c3e7318c3e849302e418782489177057c33f808b2851226e2f092de8d5708942aa86ab044a088c46f85550032006c49148478bc60c3c47388348efb) (ReplayFast.packedGroup 6 0x10443dc87b1f6923ae20b94fa8f2f40ec8bf916710da42ec2c88457221245c402e803b22ea08b4ab5874f0f2e23ac792945922da0e0497f48eb87125292470c24d22fd115e22b8261226e45fc436824d217522762068af688af21b485d888f1f6a45fc611806b0b6208942d1889d0c92115c1269136913b223c7da8c2300ce01ac13e8e76911f21b485d887b84a245fa436c14d10da4c348b6486d8b3a21b49588fb52b7e3c948bf91670b1e21ecaa3903a90f7059447c917490db56fc79292b11f6a45fc02c9109049e2e3489b486380164a1a401c05914ad1e5698680048e870e840294703af7245c2371d45922d919ce005809c8cab166434c8127299d1826b209619167d17e636486550bd319342e641278d921ef409345819dc6397411790168ad702740024563a27624348ca44b980fe2792254c4a91b5912de2cd88cc896755fc05a81c288d32a540f443e7875250a21ced40b04e20f6a1b9c595055e51fc102433b896607a217fc1ed01824e120cec31303390b8608888a88517060496941cb837a36220e2c27d0139052e2ae85990d9e366a09fcf5d09223b9a094c6110ba502ee073927706761c5204dc69f25c502460de88d8804f33441ed400b804e0e7c0f8827d0ba619ccb019459022202ec00583f51fbe303cbca83da8017002c05d80270122493c1cf95df03e20dcc04d804304fa5eb42cc95570ba619cc62a8e13070e16bca2c811104ee581434d960b073a220443d8de9187621046ac82ed05c22a5a005c027073e577c0f883730136010c13e97ad0b32555c2d794590222043c6f7800b073a249a05dc027073e07c413e85d32f5a166405d889e821f0a2c85e40bb84fa009c1cf85d30b5e582ca2c8111081e5e5420a95df03e20dcc04d884f061a2202048c02704ee3762013d5bf022204a40e28091004e04fc9ff855f19aa34da048c129038a04fc2af81cb19aa072cadf814b053e04a40e2889d027e02442af810f04fa023c0ac867703ba0bfc2cc84b91c0202ecb0187570ace160a05dc0910ce604a40e2889d113231bc05d42ff812204fc44f41cbab7e009c09f81111a6d052e094813f0abe009c087811104fa052c69d8e07085a32146a7414b8252071444e813f0122009c0878111039634ec13e827702960c4c44f8d468517354c7db41cb8c1210c20e2c02728b204447e04091804e51640888fc10121024e88b8c8922390246013813f04fa02442b58c6d027e04a40494091825204fc049827d0b9a16b4b5795bf027e044413b841b1815009e09f8129022209f401380910c9220ec13b95bf07ce302c049c55f278102460488129004e04fc2af8093113e3352049c13f01220da45198d730abe04a4a2c810f04ee024c3398675051649f44bc8d4703ba0184b668315062e1c0c31082ff11d1024e09f869b012309dc2cc8129004e09f4048883b0b9a0c846c24091963616640948027113a04fc087827d0d26071423484312e02380437585ab0c0a40c43168287012602440e58743127a253c0108e3088d311a409f855f0b3204a4013889d021e09f425c8e01029612da25cc62d0396335225bc129027e009c2af95bf0d262274088827d1c52335405d8757187502ee09f8111012622644c680ba838b04fc2af802702525164088827d038a12dc71486cf19aa072c4cf831f29b1052e3498c6f029512de0e284698252009c44e827d1c5211a42a0828b18de2264b018cd0851704fc088828a88d304fc088827d2f46177c145d5bf18150716349813f0abe04a4013889d021e044421897010c1212f441f8bfb19aa302a013c13f02525164087811107ea3f7c36f81c50b3209dc58d828b0abe1a4c25e8469086214442d58605050e2fec0134287ad6e0b643178588804f043c2b186050b565164088894f0e06009c447883f050d11a6349827d178e04664c681188517166413e87cf0c7e1734b578e010b5a2f1c1ed41c584ee516409f81110dbe0fd4094828b0abe35840e282e4878b28b49ad428b822251647ef83f5027e04a42af8369146649f414595bf18750a2e13e9783145e0bb464281c5863e0c842a4413f82525164088827d038a0e9c2e997a52c06384c34c86972b7e0f0c145813f07ea3f7c1e895812b6e505c2b38d6318760fc4359428b874e0a2a1e1d40b16c10a2eadf827d1c26580c0888277048a34ea09fc27d074e384c094813f28b256fcb01811104ee091413e8d69155a2fb44708c9b1742327c2fb86f905da1854606831f10060c4c5918785287231da09fc27d074e174c34b86992c0604a4a2c810f022204fca0b84312e0255f419097871c6213d4c0c84e12852364209fc11102520e9cb01827d0ba61a64adf828b0d2e04fc5f3428b84fa15743688757281630ea094c12904fa0e9c2e99603051651640888d29109e04fe13b8ca482535164088840f05160f0ca9087950dc60444adf8129027e36649ce8d8c827f0a2c1e18581096e1e54371827d0abe171c2e0813f078a21b471585c7097104fe14583c3096e02442c0809308d2516408795a1125600ac2a0862101b104a614583c3096e1e54371813f0abe04a22c0c58100460f52094c5c7011e072c0948b510ce609f425cc5430e0e2f9a25bc27d0bf104fe14583c304fa1f3c32483d50042119c14583c304fa192431f93ff2a421e5437181110abe12dc2f4859d0a86)))) (q (q (ReplayFast.packedGroup 6 0x9b6033826c8c0f002c44140f38c0e03ca213c6ef084d18760fd861c831707ec0c5491f8b32250243cc879264912eeb5b8984847b08f425d40a7814e2ff2475c6990df903561fe80d491c3006448f436b801e0daa1a3c2ed068d14460ef851081eb180421584310aba03d42af8631111f38c425294aa8873111421c8ca68d531aa4b874803878e09123ccc05124b50f661f783ed07b24842388ce5d0396248a384c6f911c1067618f819c8c535d7413e8bd8895332b4912439391c22a8a1c0c24d2289035e98682c4805f0e042589075210e00bc82e8c110f324bfc3c8879b0e1241ac06b8711201e09441268f7b20560e4c1cd90632a82200c80e80fd24d10e4e017905d20ea304484383811de21c44807839304a23dec126902b015a175c3fc884f07de4e0c06b8629209a12a4abf4711a0ea421c017905d18221e6497f879124ca1c2483592b10e22497c7bd9063001e538c1cd88ea8f3300bc82e803517d91c2683a80d70f320e6c2d787092f0a4134843802f20ba0fbc608900f270609345e34799a0c641d4447900f0e23421c017905d07de163c60883811de21fdc3cc871100b600d42ce92b104123dec080824f011240ac93d8b8d15ed223e843802f20ba0fbc608824d20562e3c47e901c9007421c017905d07de30441c08ef100b64ac4807888f20991c261c08ef101ae0e4c2e7859d201d105e1c28f210e121fda1c9c233209900be1c0802f03fb0e84258402f87023bc483a802f21020e4c029900f125629a40b6904c805f41d42cd80d718521a5c0178e7520c500be826841728ee0f5c1c08ef10b36016c1c481fd20d600bc6b68f7a882f0e04778859b01ae08c440141fd87023bc4a3b84051ef60404843838900b6035cc10824f0e1640ac3cd875303fa12dc80e41fdaa5a35ac79084170592096c0c181fd023130a606b85d292570e04778859b01ae08bc401c8cd203900be051802f0202083cb0344a985420c0c0c140d781ae40ac6448f7b09524ac480740d781ae4174495908707023bc483a84a9201e4ac46b88f7b203a040440144a98702035c82e908704a23dec6148c6c81af421c06b8f7b261a094480740d784fa326c815804d2ba602b4495840520d6502c06b95ff20ea30ac2eb82070952418c2168419177d12a632683990a165eec254889e9937421c9868c9a9257421c1c08ef1209a08cc80792b1046240744958d712055326e126900e9913093c8434c6f8b364a5a636c341000930a6126810b205530461c78bed87023bc25f3c84f09612f1e150902b29f2060a5b0c111013924ae1278f7a87030e04adf900e8703516482e907500160e041eb83f107b23dec050906a8703002c4958b61082e516482e8597007e41d4831941707022c6c1a48e0520392d86a2c905d20ea2d84843945920ba41d4aef906307022e3c80e806329de40ac127954d1ef52e3e826803f0b2e0d243c88753045a4e0c6b58251049a0a7c15082c71ef640ac693818296c30fbc84340a1808202825a8c2a103052bde118901c95e70404b0a4361940210f461341c383be070a107d2650f36016c20c820f06c11c960f182db168509d69d585050e4a09d254fcc23000925be13c896e85b34d1c16c4a97a9fa001223ac47515e646d223ac475234e11e48c54475a48a11d48c34a11a6b219247364a09941229e45c782eb17c528265048a1115e1282617982e9153d23be513970b2d36018402f88ee873b02c41ce442d885609c421649e5ac4e103a3bec6970ef9264e8ef91ed08fa416a4c0c2652f4525e60ee897892f7299c11d8a6092ab0a7cab3493f83f604ac168893f005524f6325942a921b04dc09c8af4839f1be42f686a1039d23862fb85ed03ad1a8e19486a2851f0a3c33c48c98b3a2332447c233196121b613e80c513b91e5e4c083c68d471a8c2a6895482170984085806700d625e2381c59929651b8e0058457a74e5dec6ed42cb8ba64d7400242058b2a00cc15782330409060e3cb82cb01fa060c8b684570e0645c222bc86d21761b8c792803308ae442411782cb01fa01648ba8797030645b49b3917b07260224385879b0b362384aa087a9119245cc24c9177024a4cc491a8585120d0b2e165888f22e1060e43690bb08ae44248ba86e31e4a21ec7da838f0b2e016411787970306577414f83d707da537c8be48e18dc63c943cb917508ae442443690bb009201447da916d10f70fc40808d7e8597115c88486e31e4a016443690bb045e00cc8ba8389059645b42cd88e101121c2c3cd954122e648d443d48e18f2e0b2c8b6936722f6166c3718f2522ea0e2443690bb0066115c88481011f6a459c614870b0f36550491a917285971b8c79291750712115c884886d217608bc3cb82cb11c235f2447c45722121b8c792805910da42ec117879722ea223c8b68597071e0b2caee88e1a706040414f95531f691c0e2cd839901191b8e3718457221221b485d8703045a459a381c79700160b2c43690bb0e0656ec3c887530f36010c8ba8457221223e48b895411e4245cc12d8bfb11c244da47cc00b073e5ee2381c04322ea0dfc1c08702859745d41f683d907e245f48b982cb1f691e5e3cb88f91e4a24348b6888f8732166c4478d6d1f6924e6005892b873e0272486c4572212016443690bb207645d42cb838f294a459a47cc79710da42ec005839f2f72) (q (ReplayFast.packedGroup 6 0xd6400a854d006a0e146b1879b0f221a64a3d87c30b1e360c1a487bf07f202bc3f186c909ea1ffc65a80f5079d068608e87f503421f9c01a83851ac61e6c3c881d8834301943cf87ad023a1fd400a81a100021f0c24687450fc6101c3df4215874e085215dc0a10f7d08561bf81bd02361eec316811d0fea00543f380351ac61e6c3c881d90f86163c6c183490f7e0fe405787e309ea223a0ecc3d70692163c3e1411d823a06f42cf8d6d002904761bf83a5002a01340de859f0fce11bc3e692350f3e1f0c1eb84810f7d046e08d87a3002a047402681bd28ba4ee410a87e706fe1eac380846e823b04743fa411b88d611c400082bb0236076210ac1bd002a52043f1859f0aa248d410a87c285771f2c3d6811d002a06f42a887f52902167c3e187e3246a0856a9287be823b11b43d1847308f6085408d87c90e02047210ac00103b300540de866d0fc60aecb6141a1802a0e9c0b3c00b11dd04761b28015037a36441d395ad001623bc6c5406586ca06f4ad687d6802b1f0c00a80010f8e06f497a8d98802b0054032848d0fc501960de80650f7600542cc84870f461a64367947a80cb11ec00ac7c30fea00541bf82150f8d011e32685d0802b01943e381bd0fea00040ec80150fc6068408e83b10f8e1f8c0d0811d008e1f1c3f181a10a9e597459983ff0f85011e0d081bd0b3e296493080470fce059c1d087a2823b06f42cf85510a9a153c08e834d066e2d044538b4f168e0eec1b684ea866f1f8c0de859f2fa24e74a3d84770f7504762a68b2b2b0e2ca200ac0150f86047410ac0531b3104763e181bd0002154410a811d168204ec6138251057e1f4a08ec403037a167c19b939906ce03c4215811d003e18b442d43378002153c1e542158a9a153c295965d168a04dc56a4015837a167c00087cd28f20ec400980150f4611c43dd862d11c232a4a5c87bf18e20cdc10a8c5528f50cde2a88ccb07d61f0a0ecc31f033e00040de87990f4607643f1833707420ec219bc1bd28ba1f9c1eb83370fe21e6c23787b10d32142a19bc1bd0a9a14a435c8477066d07660de947903b2100c299853d072e251c29c85510a9a153c67a811d1a0d1e6600087c7037a15343cc87e308e21eec47089470f7e1f0cb32853d27260fac66d479989060002032c7c7037a0194313c7f5073232aa032c7b10fea06f49bd83d726ce51643d187e708de1e843cf87f30f5a01943df84030fc60b04313819f0f3211ac3dd4627837a1534294846b0d720cde4a387ba8237189c08d833689031eb4756446f8aa2153cc1441bd88de1ee43e38481037a1eec63787f5092236320dec47908fa1fd4000804d081206f4b6b4c6f890211bc63787c689031f8c3dc848b0902123c6ca87f488df1ee43e1846f0fc6122c3fa848f000209449df87d288df1f0c6cc87b90f8636a43d1846f09221d0c3fa446f8f7211bc3dd8da3000136a623787bb04a21f4c6d184890001368e09295b49b3309443e9446f88f21fd423e846f1b2b00049b387a286cb15442a783649b2713e423446318c6225fc9a184a509ee0f6a6c8cd630fcd3636a6a8000807300e42c794e09ac715442a7805b070a0d7a3a2c3e31d59086e16482a104351586431855e8127354404944cb89960bcc2b044cb89962b1a363c00b09621b1c6b18277264a59d418f82e5029a1a5c3a28d5e8d8f358c13e82770962044c9799675274e03ac6ed82cf29061924363831f07a23f7c41d4d639ac6033c069827d24be0c7c1918f031afe0bb44d04d7fad9630842f88c469ad30c7c1724d638192033c069810d013e57e4721884d04ee237a1efc5990d321732107d5f721b9028e05183df041d303e3758c0f0eb5358647d896e9ab30e6c1d08071074e00126a9c23504225902027c00b009d228e37c94348557162c12782511ff50a9e15588a3005e0a9c0c148a38552228a6a8cd5107e20ff48934d519f3e0fbc7cd48bb9176138a4b1c8290009009601289629937123464d4d47a65a349eb5f86309a370abc0174cfb81822cb256dc1ef2769209656d96fa8eaf1d5c13e88248a8b187c2a24a1b888e10ec50d4cf18b4620a2658c19f028e32b440b865f005d32b60cf81371c962a1a382c4a30e0924ae2428487005d0f86495920507c24882216d41717f610b2038c601282e01c2432c8651765329e1bf8672993f01cc2584c9b891600ba644c59b0b5e0e642e7471b84c20c2c4a08508820707b40d587350e6e1cac38d810302e131b60288049082930a60608b0492f325e435f4a5585e621221d6c51d07591f6639d87d884e32954bb0402784e2009a608ca470276298a476c59111d9238620188e097db09f400285c901392f1e2d88e56978307ec2ff86030cf237525d8c0631723002c9ab4b8f8742163257bd7f50102020c4dc4aa184fa29d24cbc995132e0924246922e812b002c04a491b86fe027203bc077071e246a03bc0771dcd0cce68d905285870ccc1614a7b9dde3da42488f4294ab2f045d843afa0e60ebc80248af975e2e445d1878915f522b653d8aaf1576293c3c48aa08aff384445686590afe093c4574985819206bc4c0c84d1291084e17382130469155e33f855692f31b4c67848e19bee498400880131c6d008e01188e09283077c4bc45df8bbe2602145c519051524ae1f78d5086d700741b543558b360d52441c06714a9) (ReplayFast.packedGroup 6 0x3320ecc39b0e05071e02484c919810626955837d0b6e0b62026c31f009904c6892822d21d503ee27184b0809b0134172831504f203ec4678b1b0b62374459f84b1037225f207dc04d04f20b94191861f0cba09f400f964101f6500c33c82d703ba04c40a7886328b20a242b38e1a829f12c41d08004826309f400a809d1af20a1400240fb862a09f4319880b0536008400d8df901f612c40028d59050a0052026c61f0b7a076413e801f0212170c1ed8873063e097434e85c9013a35e40a6869904f21474002936705025ae42788285029e04c40e3857f009a0d52098cd79013a007c0c4975706c2357c026ce43036a07040268471026106265ae8a6316ee27745b78b6d03de0544000414f9af202740a781e32c16071c2188361221a2d745318b7713ba2dbc0f7800183120002142c55d0a7251e2140c61f04fa007c08488c11b3a151212ec3db04f2359a10ac55d09c1076613e85c9013a187c3748be683ab054caf041bd836e033c064898082f705fc11d864482eb4f5c0ec40bb89ca157a041cb37017605d40de827d139e29440f780831666133457e807d18661cac39387db286e114c397881d02a619a413c8b0b065a039410a96a508aa05ec59e81d5166906f60418b330176131405d8afd1672020c59981bd139e353452841bd967205d405d8083166619a468b881d0fc22944a1b8b37017605d40418b330cd209dc22a8b0b166a17dcc0c88490bda2cf20bac6190175020e0ba8b1d050a2c8c05d861914a2189c40f876115fa020c6a94175850a294405d8b23037a2ce418089cf02ea2c8c05d82eb037a2ce426a866b1a2e20543bc876d0d4a2bf20dec0bb02a20cac13e89cf0dce07bc3bd872705021db430586d70dee2cf413c8b0b01ca09740de8239047605ecbf78b208c1702ec13e895f139d0a16b2e8b3682eb09dc58540bb96762cdc0ba855f14a209f44e785c9164601fc0f784c109b22ccc0a980bb166251dc5f693ab00e108de437884e817710f405d417596762cdc59c8afd02ea3154599417594a2182c59e832116220bb414284c729ee2c8c1018083046e5e840ba434b8df20d2c40c89790d1220b4370972a86971be4403882b0695182e57e8a510bda1be4329860b0aba273c2898277161617dc3848615164220141898801127a2c42329c5ed29ee2c8c04186731eb5189e26a868d0c4e1ca459e46278c8e0c84588461994a20bcc57e460b888e2c8ca7b8b368bff56fc25845fd88ca590493a413b826e04ec5424559826e04e458744b581ee13ec27e850884eb49bc13a80b907864c8c18484b48aab017c03089d08aa311b480582b121fd153e4d380d88a9b129c270453396e617bc5bd4529921a304228ec22510f2357227ac21f10ad0de6300837889d7402424890fa891b1654042448387b621cc71844818afa19ea097c27d003e04bcb4a85fd08dd11de019974c871347648e183891e8911c6ab1846f814e2ff445b8925094a24a2236c2ad1a3511ae16a81e886c30d84609445d801e166c22e444f86be202c010826302550ffe056941087a7025c13f41d7a7262dfc1e98b7b0be2075c4ee827916ba03944368a630aba157c289852f16ee10ac5b894f707fe0952215c44315b61c7cb3443d3a7262dfc0eb89dd088a1be42f5842b0c321b7406283d30e2e1ecc400844f2cd22dc2227d39316fe53dc12a96730a4225c2215c80d0e3a0f4e9c98b7f0bd6075c4ee844514c60314082807f16e253dc12a865f07a648920ebc3d704fa2dec215939316fe399437c827716ba15742fb851303ae0c545b7442b889e09dc2158b5c889f60645bb827716ba09f45bd8af50302147406385ef14c607ac0d487370ece095c11d831716dd10ae13e8b7b0bee2bd45bf852704fa2dec37c8a63018e243443f876516e253dcb3944118e6607621ffc4c10d3e1ae426b8b7507a619a4458897087f3323459b43cf8c5e0ae49e78653079e1b2c31781ff0a821a4c103860b07d712c41f1c00b04fd0f3e31782b91a3d0f2e31782b90cc10ec62aa92e084c7098c120438b85a616e4114801b10690db613e801f0bfd0d9608884b086bf0994b69433b801612c2000c0010f0d076e00081da866f00049f842bb80025152124c0010e7908f60008746842b000439041d980021cfa0dec0010e250686000872282bb00043fd411d8d960f6a08dc94b1bc902a647d822880cb09244ca8997193641f200ac4e71af1000e2cc87bd0b11000600087a300060e6c20881bc8003000424387f5000200540de948109061f8a000c00100ca000c31381bc8007000c3d8406580ca000408d8015037a18b499880f5003e04940248003015200ac03487b0823700540de862d266203d408d81dd0156156208dc015037a18b4998804909820cec0dd823c81eb049402494d31c8a06bc6e6885902ba07a2032c46d0f75000e07a8065023a00543fa87a30f860e0c00187bf080e11fc3f140f58f8603d4032811d0fea1e8c1c180030f7e113c00a40f581ea019408e811b037a1fd43d187bb0fce163c001862d1ac61efc3cd87910fee121c1fc800129b61f8a07ac065023a03d4726838b1a7103d6032838507063522001c5510a9e163c1f18745000649941af87912c5d01960de859901ea1f9c032879f0f5a068408e87f5002a002c3e18745057503d60d08215037a046c3dd811d0fea))) (q (ReplayFast.packedGroup 6 0x1be413b8313072629f22f3c1c9159210842928082884307245648665158a17b41ad8aad0df253dc2af965d272a2b1c2608abf158219042f3435b83922b2421080830a4a199456285ed0c2a2014400833f06b6192c5518313150d18563328ac503922b242f686f90c2910863328ac503922b242f686f9063e2a1c3258421100a18569d48615088e17dc4dc827714f910860e48ac90cca2b1440084210d420c5455142538106051c3a841c986422a1c535831706462a8c04181c9017a03044dc827714fa08ec0a6825305fb090441e801100320254b3a42538106080c6568ffb001620dc6118d5e83930c8c0418317039209dc06e814d01062a1c5358203195a051c7b541c9954605fc5438a6b040629f411d82530ed21d8c39c876d0f0a05ecb9b82fd03922af40d18b27054642740258fa08ccb09f44dc8665150e1a2418b83231546020c060827914fa29ac072823b040605ec3b182528d132b243328a8704fa09e438a8689013a12e43258a6b0cca2a1c3bc8005040622e4782468995862b24332855f29ee59742608ac71076157455f88171962144c33480830d120c549ca8bb88e2b2b0c332871529ee197a38ac7150cca2a1c13e8a6b27a2027425c82031dee1a6441d471584fa35e2332cac30cca157428994f7158e09f44dc8321063e0c4c56480831546030437b86412fee0eda332c27d137209e453e80e509720c7c0418313154619940bd87148f0f016ca23477b847232ba3bcc1fd28ed1d8618c8d3b02ca0aaa3aece0f13591d4665680a08e8f379c5b947458b361cf430f80468e7f4a74a05473d874e053a2c8c5950b224892394c5eb11451c9e16a848701411c8e15882af20191c8688b8d6b23711c7e7fa824b22b51c766248dae8dd31494a0242f5854a3dfa16dc6e916fa0b6c15b82f48e274dd42ae47038b7e373a00bc01705a9000e30f8002806f1c0c01f80371f8d1c0e48190d282f71db43c2817a8e03002c97946e7800a3c9c13e8f331e5a1b9c3808d411d9d1c06799827d1e4e001479686e72562127a373c8fd1b9653bc7958f292a32209c76746d78812546454f45e98b3a17a2365c67510d51b266498a1b199a10f450f46c18c061804b3046a58d32533a34ec279062a1822344c6f7271e1b0233dd6192f1610c21dec3bd1cc119162aa80948c6b518c2bb864528c201a44e843758b5e128c1cd946106ea006c996856f0c6a52fc3a8884e8cf31a641d0947703ee36149ce84e88cdb16bc322466180164d1200ec00f003a006cb6d89068cbb2f9c324465383021044b9646279396020a2a9c65f2ce600ba16ac5ff1a6e327c1a48f2e823f01ac257811f0bfe01ac0ee94ef0962002c4548d3a823f01ac2a9859d10524c349ac815f05aa308c1348699023e02840f185b103f624848d5455380d653bc2d88645023e189c03586530d321974a0b822902be055c16882c50d5e09dc71184dd096e0e1c2a9465d80d6308a329c5d3074216c408f806b0452365c3e7815f02ae154a08fc06b184616c41148bb109624d9ca3586530c8a53bc08f81fb282e34ec024809100561574057840b0d5e26b44c288d88ca701ac2d8822902be2ec4258946b29de194c2e48d3b01220852329c4e30aba024469d46458736582a313c5b100d608a41688c23053e09a43228627029a0a9a322c5b103f6247c6e246278b6201ac1148157053e4b2c0358c2304c20a7c9aa8d3a8c3311d41d289228c1706c40f445cf807e276a01ec03d007657ca25cd7f515ee12e453540cd819a5c322c5c5cf26161932023c84f008d120e34b848285570aac2c5900d049640a22efd803301516de1e388468aff111c673456781922134721412d825a5a22183c3db060e202a2acc43709ab2f145ca870916c511c65d984518a422f72214cdb112990f7615b95ec8493039c12443a5855e2d420fec3a503f90df63a98771299a503a13dc5d50451084ebf5875d042508be13d885081473dcc82983fd20e5028682180a1207a028c7b7810ba8b2040666484b08147412c11780a1261a40f2050d04b07de0284770838f0b1e1fdc3c8879b020218441a0810b1ffe497c958859d0bfe003c0088f6f0602093c81f9021014653bc21685df2082404470387a9084634a424c8be709c5042e77083410215028608083ef0c22002c65395bf04fe3ffcadd87910f3649941be8f6f008223e481f941701424104aa0841920220f7413090208143184405080af080e50442ae83230bda348a1bed5bf045d04060808f6f06824ac47ff810b1dc20d26020811118a104061a48ee1068204040858ffe82030d247708101071e167410482bf005e164c2284349ab7e412c117c2511ffd042e55c810b0e364044117837d0692412a1c4c303054d0df681e838f20850d26100903d04a23dbc1c4837c821701cc08580052096093438d902082171664039903d09621a643e796af0c9218fc9ac90430caa404443d90491ede01cc258903d2fa63ffc2cb80350b321a64165904306fe0e6c1f68349207e1e443a98ab900e6042c8088005045e1924ae68f2086fb3ffc81e9383049a0df4810438987de410a1bec2a7053e0a6e181957f015a15f4131829a86ab0a7c32f8b4b028e00ba180c5af08510bae11288df19be36d216cc693131a000a12ec25d08da1eba12ecef72b4e3b6a09dc5590276293a066c389071e) (q (ReplayFast.packedGroup 6 0x13641458bca85530bf41898b7b15422c1438a8be10ae62f4cac38bd8850709dc5b3871517c20bf45828aa1173605fca1c878b0e721d2a11cc27716ce2a8417e8b0503d61c545f08bb51cca108406382390626161c5cd423988421c545f082fd160a2a845bd83530dfe1cdc39c8767105e22444c4833f0472080415482af22ca0a0c05042fd862a2e6c38a827716ce08ec17e80d3038251945da8e650842456a17ec315173609dc5b3823b0e2a0c7c5bd82fd0e3e2ed4732842122a6450c7d6915b07e206fc8a59029041a0ab4855471f98562f6238acbd906422dec5509393273a15745828bb504ee60642898b6717a61bfc39883170f0a305c5cd4709823e33c231dc66f0c7510760078019043e21aa1a3c07d068e04d420e45db8b3234842fc83b0852b0a542ed8aa48daf586403846d387e22bca360c9c1088e2b9a35ad33f09611a26a5c8ce48ccb010c04a8a7f106d074e32c825103a5198e021809511ee2d82313cedb09223c122a3c8cd2219148e9798270892b2f745b2870917310ec634c8d8507bd0a9e091941484eb3b4463f92be83b7149c44a41ab90c60b52094c627025206aa0c1c2a703060abc24a4021804200440058906837309d4a0b41a58c8e32720bdd5bf016101fe03f95bf04f201fc058d30d000a34cc92f407f8ac201fc9c983150aba14bc0dc8d610162001203fc55d096209e403f9819062e1b340bd8745000905ee2ea83b080ff12c403f827902f606941939479000a076c30f8ddb11d613fc162838b040d076e002821918450696258807f04f21ad40cd850928f200120bdc54700ff12c4260827904fa4e742ae85130dae14ac03f88cf0e36148c18981db028e0f240bd86630ec2291c4d88a7114c629bc60881ed018206043258455034905ee2ae852b00fe09e49ce871b04fa1b5c0bd84b0892f01f4081417b9a760c64119861f184623ac00d82190cb222dc155847d047d01fe13c827d0aba1b5c258800500fe125c6af407f829e157400283410a5609e413e86d70a264e74258817b13922bec523807f0632125e185874482f7130413e817b14e227ac5d381370d5505ee13e801f0302125c4d88a6114f25fc4072869f0e621ce40bd882f14ce0f343be8000892f060426081eb026e069c39a87310fbe1f543f2849705161a2435589e90cca27ca355c0c100fe040a344cbaf174a199632084d90001198e53c89f316122dac5e78bd703d6054c060832d01ca06040ba45238baa25ba263c8af16bd1146106883f11720012061c1ed01861ca2210c42106464dc422842f185e20002210c52326e22c0a145c28b0db607520d2c421034908f640c823c874b19a445842a5874a0bac32c82a511250df6487871f049a09447d5415d9002057208bc11705920df21f0c34909610f662ce930d05950a16204929083ab131c0ea40b1850a157a013c0b1004d0b0e1ec83e083eb07d41614439888610e2329c261153902de4c680b68c3b044496840238022008a30ac5c90ce5098e058826283b316bc0ec4477807e11da2f3c59d26b1177e0f18a9486d7006c1b545db84fa1b022aace290b1101b6036861c893b18fc508418b8192062a093c599024d022e04589a885a724c41698306892b0a941588ffc885729fc10c4183805e060c15182a6875b155499543938cc62ea217ad48527560012175c8a5074a0bd47c841db8d560baa0d5c0c113f104a6063862681d3031406389d6800329dc0748bb703b62f7c2f78001175a11040948b07018e148c20081370f6e1cec0d541db82522c1c13e89f101d22edc0638001175a110c06e8a77013a34ac769412981d22edc0008bad17b64e4c53b8be30be204a45ef827d04f227c45b480c501ca10aa094c001025103a65ed80e918562c1a074cbdb033e03a41c98bde81d32f6c9ce8be30df217b42ae85130a562f540c09407105e1ce43a58a7680032f6c0008b6904f22f7c13b89f101d22f8c0ed8bb718562c1c2ae81950bcd076e5ed800116d209e45ef80e917c617b413b89f1018a11140ed8b0714ee07bc22c8bc301f21834b2e89a9272a2f34632921683b703a40008b6904f20f5c13b89f117be11140628be30bda067cb6a40e997b660645ed939d176e00045b4827917be09dc4f88445272603742f78b07018e2f540748bc3116a59742ef8fe281d311142fa80e7075a1b4c526400197b60cb400089f10aba002cb2e8a770a262f3454d815303b62f8c9c9939d30322c1c5db8bd5018e07ac0c084550c2a5cb407180e90e6a044c5e187df0eaa0d6424e41db97b600044f8965d179a09f45ef81db176e30acac38b0712022f520edcbdb000227c42ae851304fa2f7c3848b9d0d7229dc1eb81db0a5e2c1c09b85da83b70c5463a4001865a2f6c07292b517be597424a8bcd14ee2edc2ae815303de0314289861517c6076c583939517aa1a7c18a80011739076e53b819f026e076c1aa817f04aa0c4c5ce461597b61574289939330322c1c3298bd48bcf14ac5ea45df88aa2f3224acc2b07274dc458383930302561c5ea44218fb212521c9cb0714ee04dc13e89f104f2157c5b484c10182076c08181531a5659745e6435b8bbe60245b841c99586108404183932fee0724332835b155a26e42f38ac515921be42f680c118822a8c18994f719610e4e210808306b62ab4a7b81c91962179c3328ac51592) (ReplayFast.packedGroup 6 0xa24109804d28221ef463c801f0e06017c1e0951b0829084e05885ff04fa007c30f87bd050e1c0c1a984b103ce018602f85e5069234ea02fc27d0512102c207954b00c2017c15441e783ce0d4c1e58fdf0c3e1ef413e801f0b320a1c05884b1073e398408a85ff0762157c109813d899604f21efc2c10cc9084e5d981c904fa01cc6a78c61143a332c1098586876302c40f3835307963f7c14384b1073e04549ff83b107be0b542af949687bf09f4144885510750ec605885ff03ce0f2c30f87bd04fa007c2cc828709620e7c73081150abe0ec21e5c287016212c42df83cb04f22a421e5c0b10bfe09f400f861f0f7a0a1c38185e5131a079c258839f022a16641e58d3b05ca0c8432d43cb87be0f2c16b43df8cfe078c2af84310763302c3798c3a83cf02c4258827d03cd0d4e0fe828784fa02c46bc411581620d4c08a8286864b5b7c09b8139162d0b660e482cb8e8e0bb41738c02850f02c41f5411581620b0c1658693083a0a1c08a80b1008a12c2143c0b12a9612c208ac1fd0b82103c12d81150d26166416c898d04d20a1a165c59903ee5eb4a0b804528b202c419d8df905121a4c1a48d29082a103c2a0898d097a09ac6c0894e858719cc25841f7816212c20a5ca59154e2bac3c48a80800716646c294d10006173201ec03d200102c633c82c30736052c05886990b320b2c2ed83df076216b42058415015e07da165c2c30d32187c37e814b003e16fc00186a701620b2c2ab939d09c50b2e431800504f236d2161c8630d32166416541f7803e0764434820683b35abc324827f282e370c1ea414b84fa076405886990b32052c1d085db07be5abc3248415081616b451980cb07aa370c6c2414b84fa3282058c0b103ee1a642d5857b2ffe15dc32a855d0f3a02c6058814b064a0b0c46a43258162052c22642c38162176c2df82c3003e1a6429a864e816302c41d885bf01620b0c00f86990c9d02c6161853d003e0e8405883f50b7e0374192856b0005052e34c855d0bb6187c0a542c3858609f42ed855c89a3335c7ad42c384fa02c41d3839b07421a642cc93592d5e19242ed8a3307ea4b7c26882c3255e4bc4210978323a902c6308869901620476190883a8163184434c8599016209f408e40b18c220e9c1d083230a7a001413c80b101ba1c6c69d46118d320ec430885bf12d6193ea6880028bf30934327458784f227d22b9d7571e76434c88b916900660b24150868b0e4115ae34c93d2801312c42b585730b0e19e40044587896215ac30f85868ae7187c2b985878d9e23aa2b9c27d1e5a1a6426085990c7a1de416580051ab21574108862b03c208d4c0b868c8ad712c434c87cf0d4a12c429ec6990b3204761ef85ad2d5e0472004c4150012102c25885db0c3e1b9c29e88ea80134ac42cc84b1093e1a6447e93230596053c3e780088ac3493cacf86f0895f5464257455384f2308c36b80191a5113de026811e89a33d3c3ac8c72887309f4a3b856a8867124403b442b8bee5fa21ffc0f10396368402192f287e3051c58c80a0878b5464b8543b7925633721d9c4390d910e7635b8529005d0e4e23c8f5487030e4c13e884086db1ae42a943558f122ffa107c25d08da083c1589003070a40021a9c61509610cde5d189e3087e2eaa147d35d264a0a3c1b686f08447088c033867a8553255ca08424b85724c3a098c4f7040d023e1c091b680c704441ff40458ac20ecc49c8045001651cc7ef80631c264a7c0474063a8e601147ef800b00c615f4144808f9c1e0f42031d4730496018c0228fdf011e171c2e0934d1875023e0229473074e1b7c1fa8fdf0016192414495b7078a0f42031c3a70bfd01160058131008a0254030886311f20aa40478cd500c62eca154c04500160a246fc82a90b32218c47c801f28e61f3c32493c11a1e196c21985f929724852031c06305a90aa6154804508560252154c00b008a218c17e82a911f251ccadf82c502560cdc9ff8da6866f0c4c1629659106a15bc38342fd83be232a154c83f008a218c47c9473001654f460f94e50cee369a022c1c9008a01040218d4f055205a48398f7304a24012154c863008a01046ad42959a96430a125c00b02630d5c1cf875c80c7018c04a8041008a3f94875822d224a094412594ef22a5018e03195bf02610856b20821485174c34207415182a20cda141c2951181075e0eb8b7284730aa453a83531716054417e8b7b05c62f6411c89ef03de04e4684800105062c141458539176a1dcca7b8baa86a72f641a994f705522f641418b05062a2e6c35082fd16f61ae453a8bab18562ed4732877e86a72f641418b0505520bf45bd864b14ea04e435c823913de07bc0008ca30cbe1bdcb4e802f1796057c33f81bb0c164d541ce8ddc85fb0c7c17e433f8a4a0304b3342a997c20aa417ecb0505062f62154d39317b10a0e17e8001033e08e44f78c2903da0aa45f086f70a4a19041db8b9b14ea0bf4189828285530bf40cf823913de30a49ce8bb50842157c26082a91756135c53a8bcb026e054c7b3832119450aa62108239055227ba17ec23913de0cfc9ce8bb508420bf219fcbe1047227bc29282fda9ee2eac154ca75026e1344355428396f604d40cf835484730a0c11c428b8aba2f62141c2fd05060c4c1a98b7b0e2a2c1455082a90e6a1cc43ef87e517b2561c2af835517a6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc13c8b1b0c2a05ec0fa845d0d0a0abc00083e3045a35420d5c24d28b200cc13c8b1b02f607d40d5845d055e0f8c96d8bfb18751176001817b15610f8e9c1822d07c50936001861502f609e413e81f521da43bc12790a308ba43ac1d3929f04991176a2c848500650f8e68c909087073434992417b84f205ea0fac58707063b4c31e84a51f0e0be40fa8341090a124424588f51fca3dcc7f38fbd097a176a1c1cfbd10c63f9434284a51f0e00dc30a8001122e09e458d403780063fac1c181f5094a3e1c2cb8341006e0be41f18ed308ba3ef425e8233040a3f4c3a796190e1e3e6c468837f0ba61a0c17d445d80063fac2528f87055e3ef21f1c3e3070707d422e8fe50706121c7b9438388ba12c422e85a51fa6096c5d88fe5094a3e1c7cd891703ea0e0cafd849909363f8c9e484851fd5169622e8939096111762d280b106ea11722d2cfd3094a3e1c17c81f501623fac7de84bd10c63b4a25ec3850f0d12960018feb03ea51ac2488f728913010c322444d80fe13a217cc44d05f2218c7f2444d85f23b4c7de81651ee63ef40fa8fe501623fac2268fb3091611247f3445d90ba07d2226c0b11fd607d41a08d6f091623d47f386350c623f4c0b18f9b037e0864bb742f98b0e12140fac1f51fca11347b9800309123faa0fac0b11f8e07d43a18f8683eb3fac7e381f51fc64d9c23e8f7283eb3f1c7f5836526ce0e84a2c97cd1ee63b4c00989330e921d4c0fa84652e2218e425282f9097a11747cd85a50b56503c16392a105390be67e3936704023fac1b28f73126631ac3a694591da61e043418fbd02ca0be20fac3a12f9a003ca308fd30ee24d9c7b985951f6618944788fe9091e0b1c7f388e11fae17640fa88291f35176e31a8fd28ba3166c1d0873f24c6213c00889588b9b04dc08144199f7210647dd44eb8d822ad2111d417044510ce248847920d90fae21980cc85fb218c09f4131813a001413e8ce105fa08b41f583a7144e13ac0988a2289d7326c275813121fd13aebfd81318c3e2ff445b84a502610fae1f584eb21ad0bf604e800505fa0e9c9b642fd838a001204ecce10ba20da417e809d0bb619cc2e685e5045a3c2c2488edc8bcb189c77c45cd8bb617344a945db846608c484645cd8c4e16061168f14813b33842e8836905fa02842d9809d0b010bf617e80a10b9a12443084369ac8211946d742fd99c2176c2e88ce1058a060c17e84dd17dd0bf61b484b1113e2ff400982fc8bb70ec42fe45d199c2174c3e785db0bca1744308c017074e36e22f2cce10bb6174405084910b99176eb20846528064cb22e8c3b105c9173600b88c3074e3cd22d9c0a1001616066dc8491125910be95884b1016210bcb8080f70dde16cc1cd960b10d6174c1c3894909b237a43fe81830b0216e611c8b7716ea2dfc4808af48b5b044c07592f30a56103c29d8d292b4219722d0c365068201cc6de963488e700cc239848b19364864a3180cc8b3347c423c91f88b170d0400192ee8b0f000c7f5457b828e0c940504577839204dc041403980721fdc76745739b5e12722b5c7970785153e2cd858a88cf364c233454180061632117cced08e903e6428822f109501a607c854100d203c499440f9ab5e03e44679367000903e62a0806904fe03e499445418cda182a29ec1bf0ab914d644280328a1716e444144bd8b364d7222ec59b0ba11136226803287330e64285444da8b24d9c258436580664c34019945906ca00cc2cd827903fa151a1b2c03328b200cc226836482db000c0b6444d8b36308c007927909610d96019930d22190bde13f82452a9e0082126d7ff048905b68778f5d0466468a019c24d228e00cc22690d323ae09447e38b870ff2213c0b683652ae105b61269147089a434c8eb82511f8e2e1c01987f9109e000c1ce4033800647640b6803323a646141269147089a434c1578685045a09545c691168067218c019416d8066000400191d9230a1a1443191d28067113400191d9006615d42d785b1131e11748c2403380660014126871b228d00ce1269147089a17342b68e6b131e17342b68f3b049a451c73591170ade1134869800323b2461401982af040a474c3a6868502da1e0417b94d7058e45a41ee839c80673cec8c280330ba5117688b8f3b089a434c10287490ea6475c1269147237215cc790825b17e900ce22690d300064764102874f0e1e1d243a9803306fe0e6c00091b911b61c82126d1d7089a0934869444d897a13b48b4845d01fa4614ab691d9089a445c16488f10eea1c3ca6095bf1e75113627692b108ba113433096750bce168c9b244bda8d6414a22ed2b11f8e113413f925f029a56fc008831323ae093c8a38265048e502c32e444da562475c7e3824f228e35c4adf879487330e6422e86710d350fae495900109124372121c24310790f2e3de85a08287050c86543b7855a0a8481c43b1858a0c4ca3a42fd8d3619bc44f800b05fa153a1ceccdd076e4764244905286a751e42af42a9aeea230a143c9091c460e6ca0b4213828e0e720f3ca13138907662fb8876824f44448d988ed2191025600c80110129045632880af1f81017e8d090c30d5e09440568fbc8007017c08a863f0006017c05884b1008a002c14481150b3217342d785ad0ba607f432496af0c7e049c0ec840a80bf0454058861f06a6079c13e82870962) (q (ReplayFast.packedGroup 6 0x2c413b80351846376c00793a7035e0484a698922806b07e400584b1016243bc08b80331dfa00d46e9808700be03f4848805905360dd419e90df0112169c0b1870b216a1e6c1b18464853707e40058117006612c40588e4e810f07e4005910d0536017c363821900ef07e4042805f00ee021c0b283ce810f07e402f800b200a08cc7734077810a017c03b8087054101de199800b0962045c0198077061202c4017837508650c2604281170066017c0058165092211ec7ae8f550c5a1c142ef84a303be0dda03bc00b00ee02c424880cc810f045c019858f010e0f5c13b81f9010a017c07e813f09360594b0a80cb01a2043418490148667021c1eb827703f2021408b803300be03f41bf813f0a820a840b296f32c2a015c6119014810f07e4042805f04fa0ccc1508e650642021c2994333801609dc0fc805f0d8e443416ec01d184507e692f800f03f20a6e13b8c2283f3002c25880b104fa167418092b128d6045c019805f01fa07e47738da520be00bc80a80772e82164c11881632bba40cc1f281ab185a0cca0fcc00b096202c402f808502ca3d7408b84910065063600583212ada4964025820900224bcc20788a12f8d02160fc818d010a045c005827d09620a6c4d096370b3a0c0214dc085022e0a6c13b81f9010a04445758a81039e24640a6429b801609f42ae92b10b59063608b80330b1607e4005818d0962017c3638085022e497c958814d0022004c13b831325e622b422e800b25e609dc9d3827d090e136ca7b81c90a92351c1f441f9810a0c840a640a3814612443bb418d810a045c019818d053600cc13e803707fa07e41fa429ba56202120fcc96120e6124423d92251932485a0c6c0fd25d604fa043c2dd126d021608b803300be002c07e8003096207e414d810d02da021c36383e71eb643b49128541097a02148fb80570b5e0e6c0c6837a810f000c14d816d022e002c13b83af221a1504b0c8c2300ae00741eb8087079f002c88682458e360912043c117006603f42d08086875f09dc0888a6114c60c8453c88210626299a14dc3af04fa00dc00593a72cea12c408b803300be044407e83230d8e4bcc3768a7926521504ac985ed053658dc97543af84fa00dc00593a7022e09dc6ed910d148e031c53981c90b5a157214dc9691875045e00584b1079e166c14d834106ca017c005827d01fa0e8405888cd261a24dc24683af1dfa4244a60870b022e42d46b696750b962a0c1d89274875f0d041b280b1074209f42cd88cd261a24dc24683af074209f42cd88cd01620d041b280fd095e44a402c8591010912be07e8595010a015c02c974108fa1296a309122891b002c07e8ee7200a4054017805909190f3e986827d00be0a6c2cd800b104a0e842528d6d079e00da252c3a10b3605941d7cd6d00165652184c3af2a9e51942ba830912b5126e150800b04fa00dcaca82512d4d0f9e19180d313410f3e802825120e50b761e785828543002c268429b868207f429a416d853e554c6f6405f82da017c9868033000651ac6f5405f801612c413e86af00be175ca05884f0ba505b60058f2d03fa00cc258839b2322016c00191a106fe468c08880fd0bde5bcc0b6946b092202820b6c16d0d5d0806100855d001612c408980ed2ef659d413e85d30c92000c1cd863f18460bdc16e82d70b3a30ec6af858d001603f469d84df01f20c64b0a86d31f3211243bb86e50ec2511a100c27d06fe174c33a96b70402002c258829b016209f41bf838709c259040af87c5021a252444382a1025a022cb6d976e8543057cb208675097e0f9c4748c0f0ac10a6e058827d06fe0e1c2ae8c55053600cc0868091134e06aa14dc37f04fa0e1c1bf800b021a269c0e581bd1a5a5b6ca2f4201801659d437182ce827f002c09f84b104024d9c77342019e5a04fc9868efd055a565412282011cd22dc2100c1fd027f002c1008efd04ee3d6c01981110bde04fc959849a8403002c7968f5b006604442f79383053e080209fc29f27063bf415f82bd027d080610093832b2a0914150829b1e45126e7ad8f1d048a093c02581f487c7261444e42459aea3d6a088c49b04fa08e40888c3b02db1c6c1f14111893609f411c8365048a04440b6910d09621c6c34b8277178e237424ec491075d126e13b824504fa08e41b283410a1a4ac401b800b0bfe13b492f811325e61a5c6868011078a121c69792db03920b9c63144878d2e09f42078d290231091613e8239013e09dc1228313063e002c32485d309620bdc1cd845d221a30ec61193250b620434b6d85d52b0e5c9c30788ba88bb09f42e98277001612c41cd809f0c920bdc3e783650682167495884a5056a17a4712802102260f1424e8d2917e64b6c265424584fa09dc11c800b000619240a687cf221a09146118ddb0d8e328c41b963303062a3a1f1c00b22190f16bd491a0848b017c12286ae869304441e24283862a0a0a18ec183063a32da144c04d063e20fc13e8279062a0a241a482411a7504561eb827d022a57447e0424d8606113a116c757029d06ae2198cd282f743b49128fc51af5053e0bd822d049a09e40d5814f18750936116824d0529053e1858005029e12c430f859b008d0a56002814f2f9d08b6116817b04fa1c6c357804d095d09361a481aa845b05ec38d8c3a835709f448d817b03ea06ac14a824d28b2) (ReplayFast.packedGroup 6 0x3acbbd92f30062009c003827d05ca08e4000855d06420c4c4228513141209042ac84d50c8204f421d80cd010e167ca688d850aa9021e00592f301fa108c2a084df01f2585418c403f8062009c05e803f04fa08e400082e50aba09dc18f83210626144c5c98a090c8217b4a15882f105a1ce43b3808712f6095a01fc03f19920cea01fc003007e043400b403f8286034c001803f09ae04346c481450a5626620a2cd891066249a00bc55b0396005a04cc00b01325d1402d85628287002c001858d0062009c13e82390962000431f864909821bec0a1803903922e0c13b82f701325d1402c881a82871944459948901c70244493406d802e2664493862108cd00fe72f80318abe130462a94f7004e001c005827d0472050c97981132ef601b407189a51856561c9ce8145087629a45c0803f02aa2e9c0188afa828b2e145dd8aff178a0ee45de4143804e050cac3855d01a64e746a28c5529ee02440868541106605142558151053e000c0b0c007001603f43888d2d18a50546005827d0a5216e405084f10006083a0a2cc550286561c08688330aba024420380cb01a603449ce8d4504fa002c21741438aba3154a7b800704fa09c40788a39181e050c29781b71b5a1d520a1c00b003a53740b0887d0a22252209fc00b1b7d0266003800b01fa5d0c52b849e8073002c4ba8036804f09f401c94f7070e3154013810d134e000c2ae81e503963382013c00b00720cec34b81132ef6009c6af403984fa002c19d8003000e03f42e9864929060dfc1cd858d1e0604fc6dc83ef02864bcc08983a3007203ac3c9853b0f822fcc22582510131050e13e85d30676520c26b87cf000604344d38143038206ec474414384fa0cec3e785d309ae04344d3948300062364670413f84fa0ceca4180030d8e04fc46c8130827f09f4005864904ee027c17b8d5e8273000c09c8f350b023c1209cd1150551030e11c8b7316fe277457a80c316dd04864c583b70285045eb2082cf09cd044600180ef864201fc191861f04f20c5c13e801f01de08dc088893b2649044613e801f046e1cf427440ef829a024c13e84b128b2025412084df26f203b606684910555033632c81d31155024e13c827d019a54640769555012603742048a9e81db024c13e80cd01ba14c4204853706e254642e285c90c3a03b41cd896309c609f400f942902be155c3ee88b7180a0b7a076c0cd0c3a12c2066c1c10127024c13e832301b9024e06680030da22d8425888a11992001404988cf00e1033613e801f10d2000c36840bfaa260bcc16640938816222c20a40898126022418f8b2c8113024c0448cc3156e067c09b81eb0a4a0c4c63d86e904762fc413b8a15047235e467d807d0982040a049cab7182a04e465d80bf012614f405040938126305205fcc1501260fc2044cab719764e4c1908c1501120fc2049cab701130bb411c40878a4a599a042c397282d01e6195815080db001c005827d0a45017e958800b022601b402f800706420c8c1068209031a15b45f987ed05b2094a036c05f001609dc190804b0412496445c96750ade004c6fd405fa562002c13b800704fa59d49d3811309624c34a35956d029a0ad418f831300be157403682d700f2497c2d68013010a1fb45f98d2f0d2e1922042c00b0aba09f42d692f304ee001c09e8c5529ee351c2bc827080f302847e08078806f00dc8c640798aba002c13e85ad0aed01b66a18dd10cfa34d202fc00b261a044c07592f304ee01b402f407784fa125411c406d9a5209f424385e880bf002c08980ed25e659d413b800704fa5e0c51783f918460b5c02f82e700da031c049823104e901b66338c4d18ba1e245f5405f8016001c13e92f3145e04dc050403f80164bcc13b827d09e20c7c1908313115a131c1738be918b2316c0e78c4a806f002c07e8f332c2a444a01ac049099226140a24007822e00cc00584b100ee001c01b80b100be024401f8035070a01e48fa405f8dc6001a01ac0070b62220c00584b1016200dc08b8033006a165c043807703f203f40b6870d00ae062c46c403fac3203bc1138049038e01b43e24037800e002c0fc8244800f045c0198035007e021c03b800b0962017c088827d000e3c3409f837f010a3d64048967501123d741578db30e921d4c3b885d3070e1a0c16780bf1e8e017401b83dd1e4502fe00586350725022600581f6810b001c043813f001612c40588079801612c408b8162800f045c0198089070a021c03b800700f2024446c8d6523ea1574191847080f300d402f81170016001c04484b10162033410287490ee21d4c13e837f0ba61a0c1c3812100660e140428079007e021c03b81112cea0b3c01b83dd22dd00de10d862505920dcc4108216800f045c0198087006a002c258807700d209f446c8037028e0a7c6d9874f274e59d4042808900f2017c0b5803f03e604cc198811104a2185c15b82c1101a0b5c39c8163017e2594581855d07fe001a05fc0bf02fa069a0b1c37f001609f41c384728243045c0198089070a002c258912101620dd489484792245022608b8033006a165c043800b0962017c07e8089016244a4157870d08f2015c25297408113045c01980350b2e00fc0438077001612c4042805f022203f46be80592eaa022414f82e30bde1c2c0a3875300d235ac8fb403583f2002c03b84b1022e))) (q (ReplayFast.packedGroup 6 0x13c0478491102500e600584b1003a0e6c0fe837f007202942fc8098809f005cabf8389035a2c5a01cc00b096202c400e81fd0b1a3c0c01c4035823a088a00ec05f003a002c258827d0ba61a5c2b48031002e001c07e804f096e166c644909f26ce00d448280371c4e09dc6f981650836079418c404f803a002c258827d0ba61a5c7098017000e0324713804f0eae0bb436380cb125e16c413b83210626220c0898bc7013e0dbc4cd84ff12ed0326070801d01d61b1c06780f701e209f42e98701019202bcb6d8c0f2ede3882070c0cf04fa03842e940eb802e09f42e980cf000e2104070c00b2af603dc078827725e6101c04f40cf81e2007400584b104fa174c34b83870ad202c400b80070196210409f8701019e363c36c40cf801609dcabd827d047200c400b840d06420c4c24a40cb803a002c258827d0ba61a5c01886c7019637ccaa280910786357a065c00b096202c413e809c806f00dc11882331ff100de62b8eda803b09f4018800b096202c400b800700be09dc01b85ab213e329407892f31a7e32f4047809103820284067801d07024b8406540cf801612c413e85d304ee00dc65292f301e234fc02f8031197a024405080b1011e16ac944909f070e005c068840701ee5c04365866d11021ff46f4818316f2032e00584911b7100de00584b104fa174c34b82770836017c1c38031016234ec65e81e5021a0244036403181d6043401880370196001c00b827d2f06034c19086668197001c00b827d2f06034c5818a7301964ac400584b101622de4aa98183026a07fc05080e105e100de00584b101624ac408680cb03fa16341cd837f084209f411c8513002e28ccb8094172afa03d43338dc1019e36c446981c92c2e159c8f982cb006d03d6210831f2ec60eec5d940cbaf9e005c027827d0ba6001c42080d3070e15a4289840b01962de41dd83212ec5013e0278ba88197002c258869701a64ac4058829f113a060c13b8299013e04fa018c0eb0062144c064c10d001612c413e85d3070e4ac405880172f9e138411780f508d2022c4cc8131025a09a404f40bf8b620434005818b1b82033c0358428811f023c866409f801612c434b827d0706376c6119619060a00742ea840b2e4e141c08c403181d64ac40fe80c9021a027c01880d301c202fc28981fd01d64ac406480310816032c00584b1073602c409e957d146634f209ec27704fa192428981fd0816032c09e83d501a2027c00584b10162052c08c85010285052e005827d0f9e12c405881fd0a2635dc4a4850308e9050e2898474827b034c00584b10736043400b9727004902fe28981fd01d64ac406480310816034c04f800b09620e6c08680b1002e038409e9727146655f405f413d84fa19240658513001612c405883d51a7a005c13b80d304fa050c0cd813d029605441798ace82a32fdc64381cf1a01052e68282f315a504f600b814b05e604f46924143813e4ac400589491bb6218409c8f030d762822070c51303fa102c00584b1073602c400b827d0d2e17042e380e1131a162401286ad2e4e09dc08c413d96aa0d54647411d801612c41cd9727282e28cc51286ef060a3792064c513000e002c1f983ed116625747a14031813e03ac0fe92b10a26002c25880b1002e001c13e811d028603240a8813d0062136c34b85c10b8e1e3c11789cd133104f613e86830c92033c08692b1001612c40588017000e09f413b97a31b62159c18f81bb198e04f20a8c00b09620e6c95880b10eaa10b4a0b8191093e376c0dd88c3091e02820a1c09f023a0724075810d017a020a09ec18319090476289800b096202c400b86c70a1e33cc08e40eb81d6017c010c00b013e4e9cb3a827d04ee00846ed8d5f100633442eb865c81d7144c210800b0962005c4698bb301d62ea40278515006903ae0fe841481c7138425840bd826e362405040878b462df41828508809f18a4003403584fa0e1c1808e24806332046714019a17a0acc8c7401780be005c00584570062006472f4031821a00c4303800b09623594001803501a64e7426b8019002e157413b958704260c9c142836f10660c140c18255124e382c5498a89151633bc524403581a2005c0fd82c5025600ac47d9587033900c600b800b0aba09dc0e082dc804f038c23a40198aba005c0fd800b004e220c0898277044a4b846e88675037a5ae42d48019003a561c49a40278b62005e018800b002e59d42ae855f05ae07fc04394f7004e092c22480350a96241c027947900a900d6000800b049a03343b0864714c5005e0188087002e0dfc075810d0a8202f401a8003017500d60868e45006902f6b2089a708ca15f42b785851cd902ee00580fd0e223b8c80b846d2ea9021e00b80312c82002c05d80bd03ba078cb3a8003066a15042af964109ca08541b480910e2211b40b04017806204f40438003001602ecb3a81e32c82005c272821506d2038a043c031010e050c0868e41027a1504b20802704fa08e40a88039118a1574b0b81bd0642094a0a8c651116617bc04884630719050e043813d00625904069855d0a5604340018144810f53dc1bf813d0062009c7e08087040104f62b880bc81d70cec94884090ab902f6018800b09e602ecb3a8d9f272d02eeb20803f859e02ea018c0bd001600fcbbd803104fa18fc32482f71a7502f6005803f0226) (q (ReplayFast.packedGroup 6 0x366c0fe806483a707f43008d590b8a12c41cf8d15000606dc0d981d317fa03620e9ca2d04fa2d320d9c60101de0dac5c884b0835f05f4103412f9fbe52ac1fa40ef81de1724431936704f2001403f8c2309c60864a5041259576046e5d7807d01a503be4319367000a113434b80ef11b201242d881af09ee02a43e288fb023503be22685c30d2e218c9b380050b6203bc207898d02b204942a9884e824b37543018bc105a25a4ca5092e081df03bc22684490b861a5c4319367000a16c45e08725046e074c27b81b281df4d9c077844d0b86218c00285b1016210540fb896d024a04bc5e08274843316c415b92ab105258ac5a1860b043103be05880ef07ea0f5c7e0807f009a1522157d09b049e3dfa01ec5cf08ee00f2065c2af04a210dc06540c3888611040564007800e030a16bc00709d50b3600389fa850f001c14341e7800e079a165c00706b50b260038434855f001c1d942a9800e0cda150c0070c6d0a6e00386c08533001c35a40e9800e03a200bc0170e050a3600b83bc850b001cb30427f802e120a094c007025109f600b848084ef001c1e94237802e08da13ac01708dd09ce003886484e3005c28e426d800e0d8200ac0070029095e00b89868283005c0a04251800e1b220c9c0170325092e00396ec848b001c5324241800e222211dc01706b908c600b8bf8845f001c1364227800e2422112c00706ad086e0038972842f001c4d14215800e0c3a107c00713750836003828c8333001c0cc4209800e0dc2102c0070a7d0806003895083ff001c1fd41fb800e242a0f0c00703c107e6003862a83ef001c25c41f3800e54620e9c0171409073e0038d228397001c4d641c7800e388a0dec00711cd06de0038df8835b001c51b41a7802e24920cfc0072ab1066e003888c8323001c4a24109802e04220c6c0171131062e00395d282fb005c439416d800e531a0b5c01710e1058e00397f682c3001c37a4159802e219a0aac0072bfd054600395a28297001ca294145800e28a20a1c007283104fe003931881b7001c06d40dd800e037209ec00704fd04d600389c28263001c503412d800e27da093c00713f9047e0038a00823b001c4d9402b802e00aa08cc00713b9044e0038a0a821b001c4f040fd800e26d207ac00713cd03c60038a2a81d7001c4e340e1800e28f2069c0071431034600389b6819f001c50640cb800e283a064c007146102fe0038a3a817b001c50e40bb800e2882056c0071405029600389ec813f001c50b4099800e27e2048c0071381021e00389bc80ef001c4e2406d800e27ca02fc0071489016e00389d480af001c4d7404f800e275a01cc00713a500d60038a408063001c5214027800e2762012c007147d00860038a34803f001c4ff401d800e26fa00bc007003d002e012854306f9001e02f800b096200741cd8031002e001cb80842d0e02008465e8091080e0704050854906420c92010c00b096200741cd80070e025c0407881fd006202c401080d32e4e101c0138df3006a136c6c4883311d100d6013800b096200741cd8a330dde005c13e863f027e1ac2013c01d001612c41cd870101a2034cb8080af146616aca0b80f1006a256a010c00b0962005c01084e304fa00843e7801d001612c41cd80070e0228ccb8080af1bae1d5437780b1004e5c74a1481592cb20b92013c4a7084d008600e800b09620e6c003870114665c040578dd70b561814a0b80f1006202c400b84db0b8e0084adb86212d2a1a242a883831be62de2010c00b096200741cd80070e025c040578dd7016207f4474801d001612c41cd80070e025c040578dd70eaa505c07880b103fa16341bf84b50175001e013800b096202c400e81fd0b1a0e6c1bf8017000e09f407e80212f060f5c207827717f6244c26f95e9063100860108027804e00e46b28057009e009c005810d096200741cd80b1002e09f402d82c5025609dc992806d0c925e8c45d406d801612c4058801d03fa136c34488c680b7015c02780270072002c25880b1002e09f413b836f03ba016c3e78e0b151a58cc0c1405b84ee308c00d932504fa0e0c0438e3c80af013c0fd802700720344005810d1b820f5c25880b1003a07f42c6837f002e03f4581827700da308c992805700b60f8c5bc846d04ba5774800404f804e00e4005810d1b820f5c00b804f160601b46b2800b096200741cd81fd06fe02c400b80fd005e016c5bc846d04ba1c8c800908f2de5016e13b8031002e016a036c277002e29cc018813516f2016e190831300ed013e013800b096200740fe8031016237cc0488130807300c40058017000e09f4517978305da1b1c13b8c852db60c8461185491be5009e013800704fa005cbc1805b007228bc08680bf017a0fe201cc01d03fa1944027803880b7002c13e92df11365b7432e404f801600740fe84b1016202b46eb85b2804f043400e837f0062002c1eb8dc101a2013c02d8027099e024414f8b8d024e3cc2013c10d003a07f400584b1016209f401387cf00d9016e00584b1016200740fe858d07360dfc07e849f0ac6016c6674027802e013c539800b021a370400e81fd096202c413e869709b601b4013809d133205144118d27023e13e4139404f801604346e080bd001604346e0801d096236240fe80b1009e15f4036404f801604346e0801d0962362405081fd0162) (ReplayFast.packedGroup 6 0x9f40ac40bd838a12c40468005029e4d9c986869701620134088807f00e2011c30f8109064e0a0406b8d150862100c0e1408d838a09e425886970706308c00d854504f2308c2e185bd063e0c4c147817d0ba9013630a88cf000a0de498680050006170c0268111073219b434b808d059e042419382c50c6602f414e404d808e0c54339831f04f212c416f8243009a34ea06bc0d7030609b205ec0132f9901c60388047029e03bc05e81fd0fd902f607781b3029e01fc0fc80bd022e078417981c8817b01fc05e800904e6072205ec0ef0366053c03f8071008e0a24aef80bd0206106466541178b9203be038843901ee01fc116407180e2267403880ef261a0f442ba856d04162a5c007827925c103be0d986730c0201c498684b1000a043c16e4071822e011c25880ef00e202e493e8e0726462fec0d994790b5e001402a82f503a60a4c9554071896203bc0a78047063234ec1558129036601fc1c08d5f046601c4a3c833909be11ec11f4129896201fc02380ef016208b40fe80ec822f053c0238673036649f430a83a70006302c0668d3b00fe1a140f0410f8b62497c2ce801104fd03ee3938018808f011c144861c81270e9c2af404781f6024c03f84b10b92170c2de80b101de1a5c30f804702124ac40be82951106043c08582c512ee17843ad822d13ca07cc146410f8212170c13c827081f7043c958809304f201fc18f83150376519408b800901f61a74141865f030609540808641011d045e18f807f096235a434e84e2821f07cc13c8c2305290406549813100fa2dfa071c7bd0521018e11788fb08d608aa020c189249d00fe33980088033038c01f8009102600cc001810f0cc601040c58063014223e41448019085a30ac18f81c681c756fc004403fa8b200260048f2701c600fc00481011e4d038e9868ef6807f35547674009801200fc958845b093d00fe004946b1aad00261a0800901421244793400980123cd200ac2c3007e0054116860101c6045c0f1866d0861038e00a803f0469005600a82c3016200fc112813d008a174c1c38e130cea1074071871b096e2324bb782671bda2f9c2d4808102520b141658d7f1eb504a61698565063e065c06e805509e9038e01f813d0ba619d420e8015008a096c1c38225058602c41639641022e36bca2f815709da59548868e6502f6449c8fb821d0e9100fe00a807f01c6590401f831f01ba0b0c2e980031b5e1194a3c86b3056a3384106403f81c6590409481e3007d04a607186731c82590425884e500fe04f40719641002a19d46d7830708ca1834065800328f20452071c07f02be038c09483052b1609a409e412980fe038c168817881c701fc07184b70251038e03f813d043e057c07180150ce601fc09e826904ce12dc2e980030e12053411081d71352231a094c07f027a09a413380e3002a0374094800313521aca094c15f002a04a4110c003029a060a0afc07f002a09d4110815f05a2174c70988c904ad057e03f815f0cea174a0afc27504ce07a4134831f01ba0c4c19080e3275601fc69a83db016e3444065855d03ea0c3427f820d2a6a4c242a340e38cfe057c13a82c304ce09a411b81e9075202dc9374015802a19fc0af92ab2c82048c14c82b713be08641828608802b0a8403f8015054201fc30a80e2854319cc150835128d60cac33a813d083a0c3c18f82b7058255146d7871d07865dbc1728e19282e3f7c065832f83ee5652187c713061d0cae27282c2861f174c270830980063782180c4e9058508d613c86d7045905e60f48267027905be26986fb05e601f40b7874102f21cb439786410ebe202440e82350d1e0844370861b088e0c04b208cd90642306a180cc5f18c25974627409f888a191c04f41a5818611042218647006902ee0d282ff0c8e15fc05d42ff8132111c61041a5834a085a172c0cd06fa122c26f42658dee19a40ea87db10e905d62cd82e4820b037406281f4820703141024081864203fc609832101fe04441138317064613040018b17023e30245bc81ed018205fc04082ff020a04cc38c87170f4e1ccc1ca8c9b035103b607684de81ff0c8426d84c10646099408f80ff0a2605aa07fcb17048203041928c2f151a235c0818153065205fc07f817484cb09940b5c00302d61b42132c11100060c8c09e81470d9a0e84427814d0066099424e84a885ef301c61b832f185d0b969ce834e85c732b404142df88a204f216ec67307b10b6e1918b2484fb15b413e42d98dde0e2a138c5b104e10b364aa818285931334b6842998dd60b6a146c11112dd09f62be828c84eb01fc09e4251a686128c0d541b7836e0c7ca0e4237811650a2111c2cd04460644017864b01e303c4018843d1a0503c6223843b01e1064658c84470321088e166813b0436192c01740cb84a20b240658088843309a416941ab812a06aa103c8e5029503a60748083018202ea0e9d24f044506be2368cf7056240020d5c3eb0065037e2cc838501bd06860a3819106d904560d58032812b000c43194590739018619680e50341005e00b83a1074e00141cd85c50b7e39cc1e4867f035d005e2e285c9036607f425885ff036e0e7c144861f00064ffc13e801700c20b9414c965880c312c414480952b8201fc2ff814f022a01840418ccb017a34ec060927d083106ce2e28d590366172430081d30222)))) (q (q (ReplayFast.packedGroup 6 0x72c1dd8c370756078400f825500f6020426d8c43185e145c04d407b803e095403c81b303960eec61b83ab03c2026428b80790366072c1dd8c370756007c12a81e10132310c34f807b09dd02660b588d70a26504a03dc45308aa01ec6174083985e2a3445e977e80ff047c03cc01f000e095200fc09900f201fc0938083000a04c434180a309820474b3982652b0e007a04cc07900fe049c0418005026202642f580b30d0659cc26296c681670014098868309820474b398265003e4e540d0407f810601e403f809901865974096407f80f2020c00281310d06028c26b8c2b00fe051c1b640a38abe020a04ec7db0fca0732041c11f00f3020c03c81cb036631140264079810606cc0f0809d2fba2f942fb832d186e1bec3418a8d0cae01e41918c430d3e028c68e8c070cd608f4b5240a38106078404e81b306ce0f2203cc6830106027432b8a8d03660784bee8be501ca0d9c61b8b1703da060419283c91a3a01e4603409d810630bc61b86fb0d061b1422a809d2ce6310c1918317162e302428c86a30be617dc309878317ca08b4913409d810630dc61786830d8a115433486fb0d0e20743f094371519020e04e8005088a1a0c0518c251836157c2ae84c10392205c6588265010614bc60e40a3ab0e02742af8c2b0982051c0028683014602cc61e8b15026e0db2059c005016630d46a68b7e81671a0c1b69673026e099458940a3800a2a2c5248195152502763418005088e1114b2e8c0d007e30ac0a3813b06d900f60cb85b11106269a00dc21b06da040a009c0a1231a12448db40078abe1a5c003855f09ba004c0bc83da80270014003855d0abe258426e805318aa56fc375882300263b8c958925f009a033c00881b91a5207da009c2bf0795001ea7b855f0146157462a8673037a001c48e8c01009a06e429d83d101963f7c19740078d2e070c05880a30aba3154002803d104611949968461134e193412182c502b6004c00d852b0a5e220c2b58193013a001a01ec0a30ce600f4058858d18aa1a0c4938e5d1dc6231c23682fb02ca09d40dc80f51c59028e2af93670aba000c051852b06a5028e2ae81e5000a02cc6f681f50ce6564c05182ca816731542ae804d0372001406585390446028e189822a813f09a40af407f832204ea019c505009900be002820111e607bc03e80330c8201fc0178d4d058e0c7c2bb816e8067001467580d70df20c4c18f8c83010608846ff402f99d601fc63386fb09a605da002d39d0abe51e4017800506424e4c0a380d50176000c35480dd01661ddc26b8089013e073a017c00328f20c849c98147017603740518032800b035405d832127260dfc1a1800528ee00ca002c147000a0644058802e81ab03541909393028e000c35484d90176037405940d589ba05d2059cfdf019e04bc419857d0165033e35980d500660fdc4c940bb817613741909393044d02ee1909393028e020c0b1855d023607242968045016202ec36682530c9a033c6068c97192a074418b8c76819f51dc10580cf10be41b434081aa819f08dc0d7838f04b902ee058802f28ee126426c80cf297e02ec1288114819f020c0448c0d193a033c37d8647076a08e207dc65f2ce648ca00cc07300320e9c16a80fb090a11fc1388489236909c603983a707be03ea0c9c193062106de0db866484df34ec15682aa84db096c02642279076094a07ac225044e111c21d80f483370c842ae831f0335095ea0b804c848b03ac2f6813482e300fc2f68088824b2e2408f411b8a6e0b8a01fc03f1575034e07392d91a1500fe01f80d30626046a069c03f175e0b0c1798cc5197e31546598153048a2cbc260813718fa0914597817f01a607bc06081a30e6a1cac0928170848b00fc18f811b98320bb45d7403f823600fa121c0b10305066e0cd8525038907662fa81d8847305bc5d041a5a4de0132002c005034908de00282fe8177001405d40c3800a030a111c005044506460028190840f00141034089800a0222003c005000d0276002809c846b001416b422f800a15ca116c005050d08ae002854e808b00140224227800a0aa2112c0050471088600286d4843b001414d421b800a2c6210bc00504ed08560028d7e841f00142f340cb800a032a105c0052f0907ee00284b683f3001412241e1800a089a0e9c0050449073e00282168397001410a41c7800a083a0e2c005039d070e0028386837b001470941bb800a072a0d9c005038d066e00281bc832f00143e7418b800a066a0bec0050c9105ee002826e82f30014bc34151800a05420a5c005029505160028144828700140a14167800a174a0afc0050c1d04d6002813482b300145544157800a2bb20a7c00516a504f60028ae68193001406440bf800a02fa056c0050159016e002805a825300146184117800a30fa088c00515b104260028a5a806b001401a4031800a00c2081c005188d03c60028ae081df00145ac40d7800a339a05ec005184102360028aee80ff00146744071800a30e2026c0050279011e002821b000a03c200bc005008a0e9c1d6816708290016038800504f21724023807f03fa005c2078bfb09c64d6c2ff8c0a800b001403f8300800b01340e284b1016209e40468005261a4d9c05e8313058a035c30f84b1000a053c03f80470ba210c46af81fa81af0c4c03881e3059e187c41a8633050a) (q (ReplayFast.packedGroup 6 0x13f42ea404180560c8415a831f2b7e12c400a930d082a012c02682690a864aec27d804114a6388470a404b805600f6003820e805700f4aa684b1009a09a401e8015080e10140158003008e082405388e8808f0c7c025403d80d623f461d802b1a76011c3b08319002a006c00e843f088e013403884df00aa505c55781c714da135c26e8233000600f4803405591fa005401580470ec230ec035804d00e20154133806f249e24fc0c492ab073606e2038c4030aba071c042823480d712c4023c8fd1a7600ac155804d1876218c605855f02d219cc63481c68057011c00a83bf00c200ac305806b00ed00ae00a8047077e01c448e806109920eec0a38313064217540158051257501de0df84c9028231b40a4407180ee01c41cd855e80ef005402383bf077601c42dd84250abe1324b058713033a07a2038c257008f23f4038807702960014023891d000e117c0a28641019901de61d80af033d01c6038800300f2005447e891d082a30ec0df807300ee001caa2817d0a7501ce48e8d3b001a01cc09182a480f317742da809e80ef23f448e81bf019a005415b83211972150c0fc84fb0782050c31d818c80e3000c00a88fd069a100c202837d1a7630ec6c382a50336003200ac003002a013413485ff021e083a024c00d1c160bc200ac015015e036c02481ff01ba05b4bb7807080e701dc69d401580e623f469d85b1009a220c13484c9002a01de00682d305490056026826911fa16c4441804509620c7c189807702ce005442780a90a0e09ea03bc39b187610c40dd84dd2a8a05f41e8407391fa34ec06682ab0562003416285b1009a220c1898269025620d416c80b70ac901c618f800d05a6060a00cc0190391012e0588cc90382247401b800d0096060c41c88e880c3099c0264037806e0c5446c4037806e0c4c0254059800e059a01bc061062a0164058803680b30e9c1a4403780c23324189800d009a0c5418b82cd0412060c10c85050b1a096c06e83d703e6097401b805925e2124409c40598b1a0164409808f0566422c20b93290ac501660b2846d035e0ac484c8059082e05cc872837f29f500de12e80a108da06bc01b8ff9082e4ca4801406180c2063c05595c10961018617084b080af0c4c006401d80360074046805700c2042409e807101e21a7c0c097f1000e1ce40ab882f079901c600c81c92b0e04f2030c13d003230ac0e44057a6e204f200ec0050279006600e813d0036007406283d7000a02342f8800702ae1bdc00c810901ba07b42938c41112e056407888ff0c8220b43b28ff70ece086c15c877b1121006600e800702ae001404685f10036031400c80f10a361a7c3208971105620bc3ef878d0f6a015c08880612cba0222030c4430801015e33484c5068900fe22286f90a4e076c406882f1dad007600d8445003a17bc00d80c5088a00fc02b800514f2185c407876b2faa0c7c006405780ae00fe01f85ef0036111403080190c2e20144008315154e14844c840198d0614bc18f86b90031018601f85ef00361114030851b0d3e1904744897080c3018401f86fb0bde006c56697e5100a2004b23406187ae00fc341801b018a1114026926f03ea05f4967403f807e01c400086f90bde006c062831f00c101c601f86f90bde006c0628007063e29cc030c00d040609643b3882d2cd900fe01f800700af0c8c575403f95e20014574401d87ae041200dc0910036015c01f801d026a001400380eb048a01dc37c851f280e20ac40c855f0982190442185fa807f0244ac38091000a03ac00d80570392037412280c7000e01dc32080031fed006e048803f000e001418f865f001a03ac03b8643003604d437c8c2b039217ac29086bd246614bc00e965d010e079c1d2403f800e001418f865f001a03ac03b8643026a03442ae8539039217ac22092248037001407586a1062a03f200cc52101f5003600680190aba001c0028079007e02f429c801a807f0064003800500f2040cb39855d0a26157c260825501860224b2e8129003619a49ca80710d3e11544588971013a0fbc3e88492801b01840398019000a001c615881704aa190454981d700320014081800704aa00341b28d4d068630d4b2e803e80e700646158005000e197c10a922480c30064002800700c2006c00c8005000e197c0399673083d01ce1b28019000a157c003865f028e040417e40618032017600280070cbe084a016c669098a5a92006c019000e0034289855d0031003612a80ad0232006400281310df200342f693a9023a2014400855f0d86130436d86dd14a9006e0a3801a803301740168b7900320c245f7402d90c6045c0068061188600b42f68f5a80c3045c006811f06462c5c09281ed11ae05fc02e8081000612c46b986d100e6144c9c3405d96f200647058a8c80330064004802d823e2a3403e8b788033006401688bf014100b608b800d0266025200fc0190011003603c81b3034a007c12a80790366072c03f843f088e0efc1dd807b0fd21fac3f787df0ede0034016801f04aa01fc223843f00f2072c0d983bf077601ec3f787e90fbe1fac3b7800d03c25f74bcf8be516f210ac603402d917a0c2417b400d986e244448a81b303c2130426d82f7185e2a340a981d503de1154370808306b2505c5f2825f00c20844a96805d030e061436587a5005a003203dc0790366) (ReplayFast.packedGroup 6 0x7ca57807d019100160038001000a0084112803105e6003a010c00703d600040028023002e008402e8bcf026e054c002806d018201341898015173e2f14194817f0346039c20840218df607ac179813705920084007c07d003d001e00080050046130400d801d003203040f686fb0aba144c295800715ba29e4572818103521cd439888190fca2d2440882ef00ae2aaa003c01d0036065456a8669001d00060038005009a005c000801b003a2bc400c813f03da065422c8ae3188a2b42000c007000a005c0f58001006a017c0d081370df214942f693cb0626044a000c007000201f426080c10aba144c2e64009805200ac00380050046005c1d3837f001200ec5ad4009800e00140058009044a291c580805d16122e5c334802d062619042f6881515f2128488981d90575002600480370066297c03e8026806f007403e805a8057001c0028023002e0e9c015803b0072190401b8b008077002c1d3800101de013c52e85ed00fa3c0c1d0800328d629ea01cc007002e0014015804d0cd21bdc3208037044a01742f6831315f2005419486a115fe1afc2fa815c806f002c17782e905e604e40068a4b056a16741174029802e00a452c40338bda190400191b68053005c01c814f00462d1c58183a700fa35345aa801f002e053c581800b05da0b9c0408b1f16ae36bc2f684ed1e05008e00b84db09ae008c52c814f00722d541368b0d160601d4bee8b408047135c26d82410046006c0608ae9003a006c02697dd038e034c567402389ae136c09b8023002e02842bd891d2a8a51ac1898d3b02fa091a011c4d709b6002c014401780220c7c18a801715960d7c227800d0646008c2f1831d002e002c026802301e60f0c2b68575063e0c54565826306be113c991800d037e06c430584c9282a069c256831b05b61862011c315063e005c56582470c46113c006800b030612cc98784db0d2a36bc2b54017863e05340268011074e096c001831f001a011c0058d5f1a7603e401180cd06320ac41558b8f00d206fc153891306fa137c2108416802b002cbf04011802251ac0198011123a059c00a803709be000c00b889f1816322c1c881f10631005e01b80330022247400a8017128500de0018033002224740b38007002a00dc258869707860f1c05c854d0cda300420981d301be14d201bc0450086385c05a816080672214008c03300a600cc0b380370022012c181826306be26ac2e88de0802300dc339803302ce12c434a93b900220f0a01bc6730066059c00a810b000e1d8410e8c3a8067000c0b38007002a002c0198313006e56fc92f92b102f2082c27685ff009a06f4008884f0b5e36bc04b82471a52081c00c9637229a093c17c403782ce001c00580372c8213846f04037809600cc189803b03c600da01dc16700660ec406c86970076012c18f8313000e07a42db804d04d6081c41a8209187500ee025816700660c4c00581dd03be0b3c01bc1c3153100ce0b3814d001a060c126800b002a001c01981511bd9005602c80150ce60c8c18f814d02e200bc5d4401582ce0054190814d002a0c84001800d009a002c706804b049a14140a58dec802b19cc5d48171001600bc986814d24be4ac40bc820b17ce00442d78313042e34a400a402f80163c0a011c2a51a7500560e9819903e9003e37d86410d2250aa005c71b007a00dc00a80230986002c0118007007600dc69d800f002a0064a3c80491fbe00ba011c023096100f602c800a804719cc049800a801f00ec01b800f004600ec0058005006e00f40038b8d001a197c175400f8076002c01b800f0e3603341608005000e197a007c03b006e003c01e80cd0c5e0ae4b19804d04d2099c2b28e32807b0c0c329400f807a00ec01b871b001e0aac1518d3a807b00ec025800d00160014026800704d2038c5c6803b006e34ec18f800b000e00f410680e905e6006201ec03700a100ee01e800b806e0054020828b0e36010401b80151a76002c01d805518161a140114055874e5544207403b808200dc00a84b10076103a005c00b009a09a41338055011612c202ad7af006e0104028c015081d00ee1d081fa801700dc38d8023006e1c6c00582ab1a76014414f863d08fa03b411f803b0b2a015417d823328b20c6202ac00b0e3600dcbd7876080a30034005871b006e01444b38d3b05560a8c158800f019a0a5c1338e3280a30534006800b0e3600dc69d82ab05460ac400780cd0c5e0b44b19806103d1008e00180cc801f09bc15781208017002c38d8037002a003c01180511b0e08c44144051808200dc00a80508047002c0208037002a1c6c01180511b0e12ec2858852801f003c03388528047002c4b38023168608a400788528047002c38d85b511c601ca005c2b7057a1c6c0208037002a0c8418f8055255601341348267043e25fc005802304760146028840e80ab0c7c2d88e6e808301546e580150081015600a80550083010407b81ba808300dc00a8c3b03ea4c34ab6946b078a01347ef80411a62003418f820480ab0984216830b128205ec031841a806f000c9588015009a1c6c48e803704d2099c02582d907b604ac41a82d10aca06d43e2805501ba092c2054055861a0552025c2c503060032015ccf91611005601592b10029010613382b50256086200ac02b029a00ac18f8015261a1054189804111f6))) (q (ReplayFast.packedGroup 3 0x5400d801901c2323c0a18cfd02fe039c559810680330024000802302d62b5c00c8aa70a62074456f401b8182006a007c007001200040268023002e130400f8347001a0c4c00a800e803f038401280ff06420bb42bd400f81820d1c00683211a2632440e28cff02a6003a002c0090002013401180a5179206b400280c117ba29cc0a98317002a2e640c58bbf001f0ca40bf8248800f1a0c00480010046138a002c5ed009a0294060803f032a11645d98bd1188a2efa000c023002e00040038005001e17b400f805d004223fc418833e80431bdc6ff83130219007e2f682f30c820d2a007c6f703d6089409b864105e6) (q (ReplayFast.packedGroup 2 0x114002800307c2103a001c1b700060e9cadf80050096019461680d8800b07f40084001898200240008241000a02fc11280c1000e00742928137092d0016004800104820e9c00280070bda00bc98692b128d60e9c00186b9002e002c29280130af2267c4c14007800e0024000804d001e2bac1908317001a) (ReplayFast.packedGroup 0 0x4400084b1074e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40743 : (runProg 6 (evenMask 217) (s40743,get4 s40743 0) p40743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s40743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7043,(R u1 Z3 1)⟩,⟨Z864,(R Z4822 u48 48),(R Z7797 u104 104),Z864⟩,⟨Z1950,Z5511,Z1950,Z1950⟩,⟨(R u127 Z2840 127),Z6312,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z160,(R Z4100 u76 76),Z7166,Z160⟩,⟨Z1235,(R (R Z4962 u48 48) u76 76),Z1235,Z1235⟩,⟨(R u42 Z2148 42),Z5675,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3068,(R Z6623 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z366,Z4368,(R Z7292 u118 118),Z366⟩,⟨(R Z1471 u30 30),(R Z5067 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2338,Z5835,Z2338,Z2338⟩,⟨Z3320,Z6760,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),Z4642,(R Z7643 u92 92),(R u15 Z622 15)⟩,⟨Z1819,(R Z5237 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2536 113),(R Z6096 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3585,(R Z6905 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7070 u92 92),(R u65 Z28 65)⟩,⟨Z961,Z4874,(R (R Z7828 u104 104) u118 118),Z961⟩,⟨Z2002,Z5556,Z2002,Z2002⟩,⟨Z2912,Z6431,Z2912,Z2912⟩⟩,⟨⟨Z194,Z4160,Z7193,Z194⟩,⟨Z1290,(R Z4992 u76 76),Z1290,Z1290⟩,⟨Z2214,Z5762,Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z6656,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4436,(R Z7363 u104 104),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5129,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u42 Z2365 42),(R Z5869 u48 48),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3401,(R Z6791 u118 118),Z3401,Z3401⟩⟩,⟨⟨Z689,(R Z4716 u48 48),(R (R (R Z7671 u92 92) u104 104) u118 118),Z689⟩,⟨(R u116 Z1858 116),(R Z5268 u84 84),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2576 113),Z6139,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3647,(R Z6934 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3959 u48 48),(R Z7110 u92 92),(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),Z4901,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2042,(R Z5582 u48 48),Z2042,Z2042⟩,⟨(R u42 Z2977 42),Z6536,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4214 u84 84),(R Z7230 u92 92),(R u22 Z261 22)⟩,⟨(R u94 Z1333 94),(R Z5024 u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,⟨(R Z3200 u30 30),Z6699,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z502,Z4508,(R Z7430 u92 92),Z502⟩,⟨Z1712,(R Z5168 u48 48),Z1712,Z1712⟩,⟨(R Z2396 u106 106),(R Z6003 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3463,Z6844,Z3463,Z3463⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4747 u48 48) u76 76),(R Z7739 u118 118),(R u94 Z717 94)⟩,⟨Z1905,(R Z5289 u84 84),Z1905,Z1905⟩,⟨(R u116 Z2681 116),Z6176,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3690,(R (R Z6980 u92 92) u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,Z7139,(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z4922 u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R Z5621 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),Z6579,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4252 u84 84),Z7260,(R Z299 u86 86)⟩,⟨Z1396,(R Z5048 u76 76),Z1396,Z1396⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5811 u48 48),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3241 63),(R Z6736 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4600,(R (R Z7571 u92 92) u104 104),(R Z562 u76 76)⟩,⟨Z1788,(R Z5213 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2509 49),Z6044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3515,Z6873,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z750 79),(R Z4772 u84 84),Z7758,(R u79 Z750 79)⟩,⟨Z1929,(R Z5311 u84 84),Z1929,Z1929⟩,⟨(R u113 Z2743 113),Z6219,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3722,Z7015,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7048,(R u1 Z9 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4845 u48 48),Z7804,(R (R Z912 u84 84) u86 86)⟩,⟨Z1968,(R Z5528 u48 48),Z1968,Z1968⟩,⟨(R u127 Z2849 127),Z6335,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z164,(R Z4112 u76 76),Z7173,Z164⟩,⟨Z1260,(R Z4973 u76 76),Z1260,Z1260⟩,⟨(R u42 Z2152 42),Z5693,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3093 u52 52),(R Z6631 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z378 u24 24),Z4386,Z7331,(R Z378 u24 24)⟩,⟨(R u94 Z1481 94),(R Z5072 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3328,(R Z6767 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z4678 u48 48),(R Z7647 u92 92),(R u15 Z634 15)⟩,⟨Z1825,(R (R Z5243 u48 48) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2540 113),Z6104,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3594,Z6911,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7080 u118 118),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4881,Z7836,(R Z967 u84 84)⟩,⟨Z2022,Z5563,Z2022,Z2022⟩,⟨(R u113 Z2940 113),(R Z6455 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4176 u48 48),Z7198,(R u65 Z221 65)⟩,⟨Z1297,(R Z4999 u76 76),Z1297,Z1297⟩,⟨Z2223,Z5766,Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R Z6668 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4456 u48 48),(R Z7382 u104 104),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5152,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2372 u48 48),Z5955,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3433,(R Z6820 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z695 u30 30),Z4726,(R (R Z7676 u92 92) u118 118),(R Z695 u30 30)⟩,⟨(R Z1866 u104 104),(R (R Z5273 u48 48) u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2619 u52 52),(R Z6144 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3661,Z6941,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3984 u84 84),(R Z7114 u92 92),(R u65 Z66 65)⟩,⟨Z1075,(R Z4907 u76 76),Z1075,Z1075⟩,⟨(R Z2051 u48 48),Z5586,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u42 Z2982 42),Z6547,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z275,(R Z4222 u84 84),(R Z7234 u92 92),Z275⟩,⟨Z1343,(R Z5028 u76 76),Z1343,Z1343⟩,⟨Z2250,Z5791,Z2250,Z2250⟩,⟨Z3209,Z6713,Z3209,Z3209⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4560,Z7448,(R (R Z509 u76 76) u106 106)⟩,⟨Z1735,Z5180,Z1735,Z1735⟩,⟨(R Z2400 u106 106),Z6011,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3488,Z6850,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z4751 u84 84),Z7743,(R u15 Z728 15)⟩,⟨Z1912,(R (R Z5299 u48 48) u84 84),Z1912,Z1912⟩,⟨(R u116 Z2690 116),Z6196,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3699,Z6995,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4062 u76 76),Z7148,(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z4927 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5628 u48 48),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6587,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4332,(R Z7272 u104 104),(R u15 Z320 15)⟩,⟨Z1403,(R (R Z5052 u48 48) u76 76),Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u106 106),Z5815,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),Z6742,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z581,(R Z4608 u48 48),(R Z7590 u104 104),Z581⟩,⟨Z1797,(R Z5220 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2524 49),Z6067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,(R Z6883 u118 118),Z3533,Z3533⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4778 u84 84),(R Z7764 u118 118),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1933,Z5433,Z1933,Z1933⟩,⟨(R u22 Z2757 22),Z6231,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3737,(R (R Z7020 u104 104) u118 118),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R Z7056 u92 92),(R u65 Z20 65)⟩,⟨Z917,Z4863,(R Z7813 u118 118),Z917⟩,⟨(R (R Z1974 u104 104) u118 118),Z5546,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2859,Z6347,Z2859,Z2859⟩⟩,⟨⟨Z174,(R Z4124 u84 84),(R Z7181 u104 104),Z174⟩,⟨Z1268,(R Z4977 u76 76),Z1268,Z1268⟩,⟨(R u42 Z2156 42),(R Z5704 u48 48),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3097 u52 52),(R Z6639 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4405 u48 48),(R Z7339 u92 92),(R u88 Z391 88)⟩,⟨(R Z1499 u95 95),Z5106,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2347,(R Z5858 u48 48),Z2347,Z2347⟩,⟨Z3359,Z6775,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),(R Z4694 u48 48),(R (R Z7653 u92 92) u104 104),(R u79 Z648 79)⟩,⟨Z1833,(R Z5248 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2548 49),Z6112,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3632,Z6916,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7098,(R u1 Z37 1)⟩,⟨Z978,Z4891,(R Z7848 u118 118),Z978⟩,⟨(R Z2028 u104 104),Z5574,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6471 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4194 u84 84),Z7217,(R u65 Z232 65)⟩,⟨Z1304,(R Z5015 u76 76),Z1304,Z1304⟩,⟨Z2230,Z5777,Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z6675,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,Z4468,Z7394,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5157,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z5963,Z2382,Z2382⟩,⟨Z3451,(R Z6825 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4734 u76 76) u84 84),(R Z7681 u92 92),(R u94 Z703 94)⟩,⟨Z1892,(R Z5277 u84 84),Z1892,Z1892⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6152,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3670,(R Z6959 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,Z7129,(R u65 Z70 65)⟩,⟨(R u22 Z1095 22),(R Z4912 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2056 u48 48),Z5609,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2995,Z6555,Z2995,Z2995⟩⟩,⟨⟨Z286,(R Z4236 u84 84),Z7249,Z286⟩,⟨Z1381,(R Z5034 u76 76),Z1381,Z1381⟩,⟨(R u42 Z2257 42),Z5795,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R Z3224 u118 118) u128 128),Z6721,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4576 u48 48),(R Z7469 u104 104),(R u15 Z518 15)⟩,⟨(R Z1760 u106 106),Z5185,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,Z6858,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z734 15),Z4762,(R Z7748 u104 104),(R u15 Z734 15)⟩,⟨Z1920,(R (R Z5303 u48 48) u84 84),Z1920,Z1920⟩,⟨(R u116 (R Z2697 u84 84) 116),Z6204,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3707,Z7000,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),(R Z7154 u104 104),Z139⟩,⟨Z1171,(R (R Z4932 u76 76) u84 84),Z1171,Z1171⟩,⟨(R u42 Z2140 42),(R Z5648 u48 48),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3049 127),Z6600,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4350,Z7279,(R u79 Z335 79)⟩,⟨Z1410,(R Z5056 u76 76),Z1410,Z1410⟩,⟨Z2318,Z5826,Z2318,Z2318⟩,⟨(R u127 Z3258 127),Z6747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z587,Z4616,Z7604,Z587⟩,⟨Z1808,(R Z5225 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2528 113),(R Z6075 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,Z6891,Z3553,Z3553⟩⟩,⟨⟨Z811,(R Z4782 u84 84),(R Z7776 u104 104),Z811⟩,⟨Z1937,Z5470,Z1937,Z1937⟩,⟨(R u22 Z2773 22),(R Z6267 u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3742,(R Z7029 u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7063,(R u65 Z24 65)⟩,⟨Z940,Z4867,(R Z7822 u104 104),Z940⟩,⟨Z1978,Z5550,Z1978,Z1978⟩,⟨(R Z2883 u24 24),Z6412,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z190 u84 84),Z4140,Z7187,(R Z190 u84 84)⟩,⟨Z1285,(R (R Z4987 u48 48) u76 76),Z1285,Z1285⟩,⟨Z2189,(R Z5757 u48 48),Z2189,Z2189⟩,⟨(R u116 Z3111 116),(R Z6649 u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4412,Z7356,(R u1 Z415 1)⟩,⟨(R u94 Z1532 94),Z5112,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u42 Z2355 42),(R Z5863 u48 48),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3394,Z6783,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z659 79),Z4708,(R Z7662 u92 92),(R u79 Z659 79)⟩,⟨(R u116 Z1847 116),(R (R Z5254 u48 48) u84 84),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6131,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3641,Z6923,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7105 u118 118),(R u1 Z42 1)⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨Z2034,Z5578,Z2034,Z2034⟩,⟨(R u113 Z2958 113),(R Z6480 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4202 u84 84),(R Z7225 u118 118),(R u65 Z239 65)⟩,⟨(R u94 Z1321 94),(R Z5019 u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2237,Z5782,Z2237,Z2237⟩,⟨Z3177,Z6687,Z3177,Z3177⟩⟩,⟨⟨(R u42 Z475 42),Z4496,(R Z7424 u92 92),(R u42 Z475 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2389,Z5991,Z2389,Z2389⟩,⟨Z3456,Z6840,Z3456,Z3456⟩⟩,⟨⟨(R u94 Z707 94),(R Z4742 u76 76),(R Z7734 u104 104),(R u94 Z707 94)⟩,⟨Z1897,(R Z5284 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2635 113),(R Z6164 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3680,(R Z6973 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4034 u48 48),Z7133,(R u1 Z91 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R Z4917 u48 48) u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2121,Z5614,Z2121,Z2121⟩,⟨Z3009,Z6567,Z3009,Z3009⟩⟩,⟨⟨Z295,(R Z4244 u84 84),Z7253,Z295⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5044 u76 76),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2274,Z5806,Z2274,Z2274⟩,⟨(R u63 Z3235 63),(R Z6729 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4588,(R Z7481 u118 118),(R u79 Z551 79)⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6031,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3505,(R Z6865 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z739 15),Z4767,(R Z7753 u104 104),(R u15 Z739 15)⟩,⟨Z1925,(R (R Z5307 u48 48) u84 84),Z1925,Z1925⟩,⟨(R u49 Z2706 49),Z6211,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3715,Z7010,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z150,(R Z4086 u76 76),Z7159,Z150⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z4936 u76 76) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u42 Z2144 42),(R Z5668 u48 48),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4360,(R Z7285 u118 118),(R u79 Z346 79)⟩,⟨(R Z1420 u32 32),(R Z5061 u84 84),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z6754,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z591,Z4632,(R Z7625 u118 118),Z591⟩,⟨Z1814,(R (R Z5231 u48 48) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2532 113),Z6084,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3572,(R Z6899 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4817,(R Z7781 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1941,Z5494,Z1941,Z1941⟩,⟨(R u63 Z2820 63),(R Z6287 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3765,Z7037,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,Z7044,(R u1 Z4 1)⟩,⟨(R u22 Z875 22),Z4823,(R Z7799 u104 104),(R u22 Z875 22)⟩,⟨Z1955,Z5512,Z1955,Z1955⟩,⟨(R u127 Z2841 127),Z6319,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z161,(R Z4104 u76 76),(R Z7168 u118 118),Z161⟩,⟨Z1236,(R Z4966 u76 76),Z1236,Z1236⟩,⟨(R u42 Z2149 42),Z5678,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3071,(R Z6624 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),Z4370,(R Z7295 u92 92),(R Z374 u24 24)⟩,⟨(R u94 Z1478 94),(R (R Z5069 u48 48) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2339,Z5836,Z2339,Z2339⟩,⟨Z3324,(R Z6762 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z630 15),Z4644,(R Z7644 u92 92),(R u15 Z630 15)⟩,⟨Z1820,(R Z5238 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2537 113),Z6099,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3587,Z6907,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7072,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4875,(R Z7829 u104 104),(R Z964 u84 84)⟩,⟨Z2015,Z5557,Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6436,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4168,(R Z7195 u104 104),(R u1 Z201 1)⟩,⟨Z1291,(R Z4993 u76 76),Z1291,Z1291⟩,⟨Z2217,Z5763,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z6659,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4440,(R Z7377 u104 104),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5148,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u42 Z2366 42),(R Z5870 u48 48),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3405,(R Z6811 u104 104),Z3405,Z3405⟩⟩,⟨⟨(R Z692 u30 30),(R Z4718 u48 48),(R (R Z7672 u92 92) u104 104),(R Z692 u30 30)⟩,⟨Z1859,(R Z5269 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2577 113),Z6140,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3649,Z6936,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R (R Z7111 u92 92) u104 104),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),Z4902,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2043,(R Z5583 u48 48),Z2043,Z2043⟩,⟨Z2978,Z6539,Z2978,Z2978⟩⟩,⟨⟨Z262,(R Z4216 u84 84),(R (R Z7231 u92 92) u104 104),Z262⟩,⟨Z1334,(R (R Z5025 u48 48) u76 76),Z1334,Z1334⟩,⟨(R u42 Z2244 42),Z5787,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3201 u30 30),Z6700,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),Z4512,(R (R Z7432 u92 92) u118 118),(R Z506 u76 76)⟩,⟨(R u42 Z1723 42),Z5170,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2397 u106 106),(R Z6004 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3464,(R Z6846 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z719 u80 80),(R Z4748 u76 76),Z7740,(R Z719 u80 80)⟩,⟨Z1906,(R Z5290 u84 84),Z1906,Z1906⟩,⟨(R u116 Z2684 116),Z6184,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3691,(R Z6981 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u76 76),Z7144,(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R (R Z4923 u76 76) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z5622,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),Z6580,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,Z4314,(R Z7263 u118 118),Z300⟩,⟨Z1397,(R Z5049 u76 76),Z1397,Z1397⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5812 u48 48),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3242 63),Z6738,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z573,Z4602,(R Z7573 u92 92),Z573⟩,⟨Z1789,(R Z5214 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2514 49),(R Z6055 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3527,(R Z6876 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z751 79),(R Z4774 u84 84),Z7759,(R u79 Z751 79)⟩,⟨Z1930,(R Z5312 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2744 113),Z6220,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3724,(R Z7016 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7049,(R u1 Z12 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4847,Z7807,(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5530,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),Z6336,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z165,(R Z4116 u76 76),(R Z7176 u92 92),Z165⟩,⟨Z1262,(R Z4974 u76 76),Z1262,Z1262⟩,⟨(R u42 Z2153 42),(R Z5694 u48 48),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3094,(R Z6632 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z379 u24 24),Z4388,(R Z7333 u92 92),(R Z379 u24 24)⟩,⟨(R u94 Z1482 94),Z5093,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2343,Z5855,Z2343,Z2343⟩,⟨Z3351,Z6769,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),(R Z4680 u48 48),(R Z7648 u92 92),(R u79 Z645 79)⟩,⟨Z1827,(R Z5244 u84 84),Z1827,Z1827⟩,⟨Z2541,Z6107,Z2541,Z2541⟩,⟨Z3595,Z6912,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7081,(R u65 Z34 65)⟩,⟨Z969,Z4882,Z7839,Z969⟩,⟨(R Z2024 u104 104),Z5564,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6456 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4180,(R Z7200 u118 118),(R u65 Z225 65)⟩,⟨Z1298,(R Z5001 u76 76),Z1298,Z1298⟩,⟨Z2224,Z5767,Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z6669,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4458,Z7387,(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5153 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2376,Z5956,Z2376,Z2376⟩,⟨Z3434,(R Z6821 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z696 u30 30),Z4728,(R Z7677 u92 92),(R Z696 u30 30)⟩,⟨Z1871,(R Z5274 u84 84),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6147,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3663,Z6942,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R (R Z7116 u92 92) u118 118),(R u65 Z67 65)⟩,⟨(R u22 Z1082 22),(R Z4908 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2052 u48 48),Z5588,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u42 Z2984 42),Z6548,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z277,(R Z4224 u84 84),(R (R Z7236 u92 92) u118 118),Z277⟩,⟨Z1350,(R Z5030 u76 76),Z1350,Z1350⟩,⟨Z2251,(R Z5792 u48 48),Z2251,Z2251⟩,⟨(R u94 Z3210 94),Z6714,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z510 u106 106),Z4568,(R Z7451 u118 118),(R Z510 u106 106)⟩,⟨Z1750,Z5181,Z1750,Z1750⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨Z3489,Z6851,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),Z4754,Z7744,(R u15 Z730 15)⟩,⟨Z1917,(R Z5300 u84 84),Z1917,Z1917⟩,⟨(R u116 Z2694 116),Z6199,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3701,Z6996,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4066 u76 76),Z7151,(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),(R (R Z4928 u76 76) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2137 42),(R Z5639 u48 48),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3025 63),Z6588,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4336,(R Z7273 u104 104),(R u79 Z328 79)⟩,⟨Z1404,(R (R Z5053 u48 48) u76 76),Z1404,Z1404⟩,⟨Z2295,Z5816,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6743,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z582,Z4610,Z7592,Z582⟩,⟨Z1798,(R Z5221 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2525 113),Z6071,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3534,Z6884,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z759 15),(R Z4779 u84 84),Z7765,(R u15 Z759 15)⟩,⟨Z1934,Z5434,Z1934,Z1934⟩,⟨Z2767,Z6232,Z2767,Z2767⟩,⟨Z3738,(R Z7021 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7058,(R u65 Z21 65)⟩,⟨Z922,(R Z4864 u48 48),Z7814,Z922⟩,⟨(R Z1975 u118 118),(R Z5547 u48 48),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2862,Z6348,Z2862,Z2862⟩⟩,⟨⟨Z180,Z4130,Z7183,Z180⟩,⟨Z1273,(R Z4978 u76 76),Z1273,Z1273⟩,⟨(R u42 Z2157 42),Z5753,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u116 Z3099 116),(R Z6640 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4406 u48 48),(R (R Z7341 u92 92) u118 118),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5109,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2348,(R Z5859 u48 48),Z2348,Z2348⟩,⟨Z3365,(R Z6777 u118 118),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z656 79),(R Z4696 u48 48),(R Z7655 u92 92),(R u79 Z656 79)⟩,⟨Z1836,(R Z5249 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2549 49),Z6120,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3633,Z6917,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7100 u104 104),(R u1 Z38 1)⟩,⟨Z984,Z4892,(R Z7851 u118 118),Z984⟩,⟨Z2029,Z5575,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z6472 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4196 u84 84),Z7218,(R u65 Z233 65)⟩,⟨Z1308,(R Z5016 u76 76),Z1308,Z1308⟩,⟨Z2231,Z5778,Z2231,Z2231⟩,⟨(R u127 Z3165 127),Z6676,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,Z4476,(R Z7411 u92 92),Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5159,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2383,Z5964,Z2383,Z2383⟩,⟨Z3452,(R (R Z6827 u92 92) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z704,(R Z4737 u76 76),(R (R Z7683 u92 92) u118 118),Z704⟩,⟨Z1893,(R (R Z5281 u48 48) u84 84),Z1893,Z1893⟩,⟨(R u113 Z2632 113),Z6155,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3672,(R Z6964 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R Z7130 u104 104),(R u65 Z71 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z4913 u76 76),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨Z3002,Z6556,Z3002,Z3002⟩⟩,⟨⟨Z288,(R (R Z4238 u48 48) u84 84),(R Z7250 u104 104),Z288⟩,⟨Z1382,(R Z5035 u76 76),Z1382,Z1382⟩,⟨(R u42 Z2258 42),Z5802,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3232 63),(R Z6724 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4582,(R (R Z7472 u104 104) u118 118),(R u15 Z519 15)⟩,⟨Z1761,(R Z5187 u48 48),Z1761,Z1761⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3498,(R Z6861 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4764 u48 48),(R Z7749 u104 104),(R u15 Z735 15)⟩,⟨Z1922,(R Z5304 u84 84),Z1922,Z1922⟩,⟨(R u116 (R Z2698 u84 84) 116),(R Z6205 u104 104),(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,⟨Z3708,(R Z7002 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4074 u76 76),(R (R Z7156 u104 104) u118 118),Z141⟩,⟨Z1174,(R (R (R Z4933 u48 48) u76 76) u84 84),Z1174,Z1174⟩,⟨(R u42 Z2141 42),(R Z5649 u48 48),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3050 127),(R Z6603 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4354 u48 48),(R Z7281 u118 118),(R u79 Z340 79)⟩,⟨Z1414,(R Z5058 u84 84),Z1414,Z1414⟩,⟨Z2319,Z5827,Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z6749,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z588,Z4618,Z7611,Z588⟩,⟨Z1809,(R Z5226 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3559,(R Z6894 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4783 u84 84),(R Z7777 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1938,(R Z5477 u48 48),Z1938,Z1938⟩,⟨Z2806,Z6272,Z2806,Z2806⟩,⟨Z3746,Z7030,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7066 u118 118),(R u65 Z25 65)⟩,⟨Z941,Z4868,(R Z7823 u104 104),Z941⟩,⟨Z1980,Z5553,Z1980,Z1980⟩,⟨(R (R Z2884 u24 24) u52 52),Z6420,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4144,Z7189,(R (R Z191 u76 76) u84 84)⟩,⟨Z1286,(R Z4988 u76 76),Z1286,Z1286⟩,⟨Z2191,Z5758,Z2191,Z2191⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6651 u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),Z4420,Z7357,(R u1 Z426 1)⟩,⟨(R u94 Z1533 94),Z5113,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2356,(R Z5864 u48 48),Z2356,Z2356⟩,⟨Z3395,Z6784,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z660 79),(R Z4710 u48 48),(R (R Z7665 u92 92) u118 118),(R u79 Z660 79)⟩,⟨(R u116 Z1852 116),(R Z5255 u84 84),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6132,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3642,(R Z6925 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7106,(R u1 Z43 1)⟩,⟨(R u22 Z1025 22),(R Z4898 u48 48),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2036,Z5579,Z2036,Z2036⟩,⟨Z2961,(R Z6491 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z244,(R Z4204 u84 84),Z7226,Z244⟩,⟨Z1324,(R Z5020 u76 76),Z1324,Z1324⟩,⟨Z2238,(R Z5783 u48 48),Z2238,Z2238⟩,⟨Z3194,Z6688,Z3194,Z3194⟩⟩,⟨⟨(R u42 Z478 42),(R Z4498 u48 48),(R Z7425 u92 92),(R u42 Z478 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2390,Z5992,Z2390,Z2390⟩,⟨Z3458,(R Z6841 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z714 94),(R Z4743 u76 76),Z7735,(R u94 Z714 94)⟩,⟨Z1899,(R Z5286 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2636 113),Z6167,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3682,(R Z6974 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4036 u48 48),(R Z7135 u118 118),(R u1 Z92 1)⟩,⟨Z1129,(R Z4918 u76 76),Z1129,Z1129⟩,⟨Z2122,Z5616,Z2122,Z2122⟩,⟨(R Z3012 u106 106),Z6568,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4246 u84 84),(R Z7255 u118 118),(R Z296 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5045 u76 76),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2276,(R Z5807 u48 48),Z2276,Z2276⟩,⟨(R u63 Z3237 63),Z6731,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4590,(R Z7484 u118 118),(R u79 Z555 79)⟩,⟨Z1770,Z5192,Z1770,Z1770⟩,⟨(R (R Z2501 u104 104) u128 128),Z6032,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3506,(R (R Z6867 u104 104) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),(R Z4769 u84 84),Z7754,(R u15 Z741 15)⟩,⟨Z1926,(R (R Z5308 u48 48) u84 84),Z1926,Z1926⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,Z7011,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z156,(R Z4088 u76 76),Z7162,Z156⟩,⟨(R u88 Z1218 88),(R Z4956 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2145 42),Z5669,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3061 127),Z6611,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4362,Z7286,Z349⟩,⟨Z1447,(R Z5063 u84 84),Z1447,Z1447⟩,⟨Z2329,(R Z5832 u48 48),Z2329,Z2329⟩,⟨(R u63 Z3269 63),Z6755,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z618,(R Z4634 u48 48),Z7626,Z618⟩,⟨Z1815,(R Z5232 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2533 113),Z6087,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,Z6900,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4818,Z7786,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R Z5495 u48 48),Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6291,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3767,Z7038,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7046 u104 104),(R u1 Z5 1)⟩,⟨Z888,Z4824,(R (R Z7801 u104 104) u118 118),Z888⟩,⟨Z1957,Z5515,Z1957,Z1957⟩,⟨(R u127 Z2846 127),Z6328,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z162,(R (R Z4106 u48 48) u76 76),Z7169,Z162⟩,⟨Z1257,(R Z4969 u76 76),Z1257,Z1257⟩,⟨(R u42 Z2150 42),(R Z5683 u48 48),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3087,Z6627,Z3087,Z3087⟩⟩,⟨⟨(R Z376 u24 24),Z4372,Z7302,(R Z376 u24 24)⟩,⟨(R u94 Z1479 94),(R Z5070 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2340,Z5837,Z2340,Z2340⟩,⟨Z3325,Z6763,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z631 15),Z4648,(R (R Z7645 u92 92) u104 104),(R u15 Z631 15)⟩,⟨Z1822,(R Z5239 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,Z6908,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7075 u104 104),(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R Z4879 u48 48),(R (R Z7832 u104 104) u118 118),(R Z965 u84 84)⟩,⟨Z2016,Z5558,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6443 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4172,Z7196,(R u1 Z213 1)⟩,⟨Z1292,(R Z4997 u76 76),Z1292,Z1292⟩,⟨Z2218,(R Z5764 u48 48),Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4452,(R Z7378 u104 104),(R u65 Z441 65)⟩,⟨(R u94 Z1545 94),Z5149,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u42 Z2367 42),(R Z5871 u48 48),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩,⟨⟨Z693,(R Z4720 u48 48),(R Z7673 u92 92),Z693⟩,⟨(R u116 Z1860 116),(R Z5271 u84 84),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2594,(R Z6141 u104 104),Z2594,Z2594⟩,⟨Z3651,Z6937,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R Z7112 u92 92),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),Z4903,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2046,Z5584,Z2046,Z2046⟩,⟨(R u42 Z2979 42),(R Z6543 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4218 u84 84),(R Z7232 u92 92),(R u22 Z263 22)⟩,⟨(R Z1338 u92 92),(R Z5026 u76 76),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u42 Z2245 42),Z5788,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3202 u30 30),(R Z6711 u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4554,(R Z7433 u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨(R u42 Z1729 42),Z5178,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2398,Z6007,Z2398,Z2398⟩,⟨Z3465,Z6847,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),(R Z4749 u76 76),(R Z7741 u104 104),(R u15 Z726 15)⟩,⟨Z1907,(R Z5291 u84 84),Z1907,Z1907⟩,⟨(R u116 Z2685 116),(R Z6188 u92 92),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3696,Z6993,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4054 u76 76) u84 84),(R Z7145 u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R Z4924 u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z5623,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3017 u106 106),Z6583,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4318,Z7264,(R u15 Z308 15)⟩,⟨Z1398,(R Z5050 u76 76),Z1398,Z1398⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5813 u48 48),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3244 63),Z6739,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,Z4604,(R (R Z7576 u92 92) u118 118),Z579⟩,⟨Z1791,(R (R Z5218 u48 48) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3528,Z6877,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z753 79),(R Z4775 u84 84),(R Z7761 u118 118),(R u79 Z753 79)⟩,⟨Z1931,(R Z5427 u48 48),Z1931,Z1931⟩,⟨(R u113 Z2745 113),(R Z6227 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,(R Z7017 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R Z7051 u118 118),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),Z4859,(R Z7810 u118 118),(R Z914 u84 84)⟩,⟨(R Z1972 u104 104),Z5542,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6343 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z166,(R Z4120 u76 76),Z7178,Z166⟩,⟨Z1264,(R (R Z4975 u48 48) u76 76),Z1264,Z1264⟩,⟨(R u42 Z2154 42),(R Z5702 u48 48),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3095 u52 52),(R Z6635 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u88 Z382 88),Z4400,(R (R Z7336 u92 92) u104 104),(R u88 Z382 88)⟩,⟨(R u94 Z1483 94),(R Z5098 u48 48),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨Z3352,(R Z6772 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R (R Z7650 u92 92) u118 118),(R u79 Z646 79)⟩,⟨Z1829,(R Z5245 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2546 49),Z6108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3613,Z6913,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7095 u92 92),Z35⟩,⟨Z972,Z4889,(R Z7842 u118 118),Z972⟩,⟨(R Z2025 u104 104),Z5572,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6460 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4184,Z7201,(R u65 Z226 65)⟩,⟨Z1302,(R Z5012 u76 76),Z1302,Z1302⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨(R u127 Z3162 127),Z6671,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4460,(R Z7390 u118 118),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5154,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2377,Z5959,Z2377,Z2377⟩,⟨Z3436,(R (R Z6822 u92 92) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R Z697 u30 30),Z4732,(R Z7678 u92 92),(R Z697 u30 30)⟩,⟨Z1873,(R Z5275 u84 84),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6148,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3665,(R Z6944 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R Z7117 u92 92),(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),(R Z4909 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2053,Z5589,Z2053,Z2053⟩,⟨Z2987,Z6551,Z2987,Z2987⟩⟩,⟨⟨Z282,(R Z4230 u84 84),(R Z7237 u92 92),Z282⟩,⟨Z1364,(R Z5031 u76 76),Z1364,Z1364⟩,⟨Z2252,Z5793,Z2252,Z2252⟩,⟨(R u94 Z3213 94),Z6716,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4572,(R Z7454 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1751,Z5182,Z1751,Z1751⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3493,Z6855,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z731 15),Z4758,(R Z7746 u118 118),(R u15 Z731 15)⟩,⟨Z1918,(R Z5301 u84 84),Z1918,Z1918⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6200,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3703,Z6997,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4068 u76 76),(R Z7152 u104 104),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4929 u76 76) u84 84),Z1167,Z1167⟩,⟨(R u42 Z2138 42),(R Z5643 u48 48),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3037 63),(R Z6595 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4338,(R (R Z7276 u104 104) u118 118),(R u79 Z331 79)⟩,⟨Z1408,(R Z5054 u76 76),Z1408,Z1408⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z6744,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z585,Z4612,Z7596,Z585⟩,⟨Z1799,(R Z5222 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2526 113),Z6072,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,Z6886,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4780 u48 48) u84 84),(R Z7768 u118 118),(R u15 Z760 15)⟩,⟨Z1935,Z5464,Z1935,Z1935⟩,⟨(R u22 Z2768 22),(R Z6247 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3739,(R Z7025 u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7061 u104 104),(R u65 Z22 65)⟩,⟨Z935,Z4865,(R Z7818 u104 104),Z935⟩,⟨(R (R Z1976 u104 104) u118 118),Z5548,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6404 u92 92),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4132,Z7184,(R (R Z188 u76 76) u84 84)⟩,⟨Z1282,(R Z4981 u76 76),Z1282,Z1282⟩,⟨(R u42 Z2159 42),Z5755,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3100,(R (R Z6647 u104 104) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4407 u48 48),(R Z7342 u92 92),Z406⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5110,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u42 Z2353 42),Z5861,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3392,Z6778,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z657 79),Z4700,(R (R Z7658 u92 92) u118 118),(R u79 Z657 79)⟩,⟨(R Z1844 u52 52),(R Z5250 u84 84),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u49 Z2550 49),(R Z6123 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3635,(R Z6920 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7101,(R u1 Z39 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z4893,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2031,Z5576,Z2031,Z2031⟩,⟨(R u113 Z2955 113),(R Z6476 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4198 u84 84),(R Z7220 u104 104),(R u65 Z237 65)⟩,⟨(R u94 Z1319 94),(R (R Z5017 u48 48) u76 76),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2235,(R Z5779 u48 48),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R Z6683 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,Z4480,(R Z7416 u104 104),Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,Z5967,Z2384,Z2384⟩,⟨Z3454,(R Z6828 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u94 Z705 94),(R Z4739 u76 76),(R Z7684 u92 92),(R u94 Z705 94)⟩,⟨Z1894,(R Z5282 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2633 113),Z6156,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3677,Z6970,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,Z4020,Z7131,Z87⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4915 u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u42 Z2084 42),Z5612,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3004,(R Z6563 u118 118),Z3004,Z3004⟩⟩,⟨⟨Z291,(R (R Z4240 u48 48) u84 84),Z7251,Z291⟩,⟨Z1387,(R Z5042 u76 76),Z1387,Z1387⟩,⟨Z2262,(R Z5803 u48 48),Z2262,Z2262⟩,⟨(R u63 Z3233 63),Z6726,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4584,(R Z7473 u104 104),(R u15 Z531 15)⟩,⟨(R Z1762 u106 106),(R Z5188 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6027,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3500,(R Z6863 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),Z4765,(R Z7750 u104 104),(R u15 Z737 15)⟩,⟨Z1923,(R Z5305 u84 84),Z1923,Z1923⟩,⟨(R u116 (R Z2699 u84 84) 116),(R Z6207 u104 104),(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,⟨Z3710,(R Z7007 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z146,(R Z4076 u76 76),(R Z7157 u104 104),Z146⟩,⟨(R Z1181 u95 95),(R (R Z4934 u76 76) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u42 Z2142 42),Z5652,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3051 127),(R Z6604 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4356 u48 48),Z7282,(R u79 Z341 79)⟩,⟨(R Z1416 u32 32),(R Z5059 u84 84),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2326,(R Z5828 u48 48),Z2326,Z2326⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6751,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z589,Z4620,(R Z7617 u104 104),Z589⟩,⟨Z1812,(R Z5229 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2530 113),Z6080,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,Z6895,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4809 u48 48),(R Z7778 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1939,(R Z5484 u48 48),Z1939,Z1939⟩,⟨(R u63 Z2814 63),Z6275,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,(R Z7032 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,Z7067,(R u65 Z26 65)⟩,⟨Z943,(R Z4872 u48 48),(R (R Z7825 u104 104) u118 118),Z943⟩,⟨Z1989,Z5554,Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6423 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4154,(R Z7190 u92 92),(R (R Z192 u76 76) u84 84)⟩,⟨Z1287,(R Z4989 u76 76),Z1287,Z1287⟩,⟨Z2211,Z5759,Z2211,Z2211⟩,⟨Z3124,(R Z6652 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z429,Z4422,(R Z7360 u118 118),Z429⟩,⟨(R u94 Z1536 94),Z5118,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2357,(R Z5865 u48 48),Z2357,Z2357⟩,⟨Z3397,(R Z6786 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z669,(R Z4712 u48 48),(R (R Z7668 u92 92) u104 104),Z669⟩,⟨Z1853,(R Z5256 u84 84),Z1853,Z1853⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6135,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3644,Z6927,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7108 u92 92),(R u1 Z44 1)⟩,⟨Z1038,(R Z4899 u48 48),Z1038,Z1038⟩,⟨Z2037,Z5580,Z2037,Z2037⟩,⟨Z2965,(R Z6492 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4206 u84 84),(R Z7228 u92 92),Z247⟩,⟨(R u94 Z1331 94),(R Z5021 u76 76),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2240,(R Z5784 u48 48),Z2240,Z2240⟩,⟨Z3198,(R Z6695 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z480,(R Z4500 u48 48),(R (R Z7427 u92 92) u104 104),Z480⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2394,Z5995,Z2394,Z2394⟩,⟨Z3460,Z6842,Z3460,Z3460⟩⟩,⟨⟨Z715,(R Z4745 u76 76),Z7736,Z715⟩,⟨Z1900,(R Z5287 u84 84),Z1900,Z1900⟩,⟨(R u116 Z2678 116),Z6168,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3688,(R (R Z6975 u92 92) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,Z7136,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z4919 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,Z5617,Z2125,Z2125⟩,⟨Z3013,(R Z6575 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z297 u86 86),(R Z4248 u84 84),Z7256,(R Z297 u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5046 u76 76),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2285,Z5809,Z2285,Z2285⟩,⟨(R u63 Z3238 63),Z6732,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4592,Z7485,(R u79 Z556 79)⟩,⟨Z1786,(R Z5208 u84 84),Z1786,Z1786⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6035,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3508,(R Z6868 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u84 84),Z7755,(R u79 Z747 79)⟩,⟨Z1927,(R (R Z5309 u48 48) u84 84),Z1927,Z1927⟩,⟨(R u113 Z2738 113),Z6215,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,Z7012,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z158,(R Z4092 u76 76),Z7163,Z158⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4957 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u42 Z2146 42),Z5671,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3062 127),Z6615,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4364,(R Z7288 u118 118),Z353⟩,⟨(R Z1468 u30 30),(R Z5064 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2330,(R Z5833 u48 48),Z2330,Z2330⟩,⟨Z3317,(R Z6757 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z619 15),(R Z4636 u48 48),Z7629,(R u15 Z619 15)⟩,⟨Z1817,(R Z5233 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3581,Z6901,Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4820,(R Z7789 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R Z5499 u48 48),Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z6292,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3773,Z7040,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,Z7047,(R u1 Z8 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4825,(R Z7802 u104 104),(R (R Z911 u84 84) u86 86)⟩,⟨Z1959,(R Z5517 u48 48),Z1959,Z1959⟩,⟨(R u127 Z2847 127),Z6331,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z163,(R (R Z4108 u48 48) u76 76),(R Z7172 u118 118),Z163⟩,⟨Z1259,(R Z4970 u76 76),Z1259,Z1259⟩,⟨(R u42 Z2151 42),Z5685,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3092 u52 52),Z6628,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R Z377 u24 24),Z4374,(R Z7305 u118 118),(R Z377 u24 24)⟩,⟨(R u94 Z1480 94),(R Z5071 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2341,(R Z5853 u48 48),Z2341,Z2341⟩,⟨Z3327,Z6764,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z633 15),Z4676,(R Z7646 u92 92),(R u15 Z633 15)⟩,⟨Z1823,(R Z5241 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2539 113),Z6103,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3591,(R Z6910 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7077,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4880,(R Z7835 u118 118),(R Z966 u84 84)⟩,⟨Z2019,(R Z5562 u48 48),Z2019,Z2019⟩,⟨(R u49 Z2932 49),Z6448,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z218,(R Z4174 u48 48),Z7197,Z218⟩,⟨Z1296,(R (R Z4998 u48 48) u76 76),Z1296,Z1296⟩,⟨Z2219,Z5765,Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R Z6667 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4454 u48 48),(R (R Z7381 u104 104) u118 118),(R u65 Z446 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5151,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2368,Z5872,Z2368,Z2368⟩,⟨Z3432,(R Z6819 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R Z694 u30 30),Z4724,(R Z7674 u92 92),(R Z694 u30 30)⟩,⟨(R u116 Z1864 116),(R Z5272 u84 84),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u49 Z2610 49),(R Z6143 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3654,(R Z6939 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u84 84),(R Z7113 u92 92),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),(R (R Z4904 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2049,Z5585,Z2049,Z2049⟩,⟨(R u42 Z2981 42),(R Z6544 u104 104),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4220 u84 84),(R Z7233 u92 92),(R u22 Z267 22)⟩,⟨Z1341,(R Z5027 u76 76),Z1341,Z1341⟩,⟨(R u42 Z2246 42),Z5790,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3203 u30 30),(R Z6712 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4556,(R Z7446 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u42 Z1730 42),(R Z5179 u48 48),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2399 u106 106),Z6008,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3467,(R Z6849 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z4750 u76 76),Z7742,(R u15 Z727 15)⟩,⟨Z1911,(R Z5298 u84 84),Z1911,Z1911⟩,⟨(R u116 Z2687 116),Z6195,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3697,(R Z6994 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4056 u76 76) u84 84),Z7146,(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z4925 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),Z5624,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),Z4322,Z7267,(R u15 Z309 15)⟩,⟨Z1402,(R (R Z5051 u48 48) u76 76),Z1402,Z1402⟩,⟨(R Z2293 u76 76),Z5814,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3247 63),(R Z6741 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,(R Z4606 u48 48),(R Z7577 u92 92),Z580⟩,⟨Z1796,(R Z5219 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2518 49),Z6064,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3531,Z6880,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z755 79),(R Z4776 u84 84),Z7762,(R u79 Z755 79)⟩,⟨Z1932,Z5429,Z1932,Z1932⟩,⟨(R Z2750 u118 118),(R Z6228 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3735,(R Z7018 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,Z7052,(R u65 Z19 65)⟩,⟨(R Z915 u86 86),Z4860,Z7811,(R Z915 u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5543,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2855,(R Z6344 u118 118),Z2855,Z2855⟩⟩,⟨⟨Z167,(R Z4122 u84 84),Z7179,Z167⟩,⟨Z1265,(R Z4976 u76 76),Z1265,Z1265⟩,⟨(R u42 Z2155 42),(R Z5703 u48 48),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3096 u52 52),(R Z6636 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u88 Z385 88),Z4404,(R Z7338 u92 92),(R u88 Z385 88)⟩,⟨Z1491,Z5105,Z1491,Z1491⟩,⟨Z2345,(R Z5857 u48 48),Z2345,Z2345⟩,⟨Z3357,Z6774,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),Z4692,(R Z7651 u92 92),(R u79 Z647 79)⟩,⟨Z1831,(R Z5246 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2547 49),Z6111,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,(R Z6915 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7097,(R u1 Z36 1)⟩,⟨Z973,(R Z4890 u48 48),Z7845,Z973⟩,⟨(R Z2027 u104 104),(R Z5573 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6463 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4188,(R Z7215 u92 92),(R u65 Z227 65)⟩,⟨Z1303,(R Z5013 u76 76),Z1303,Z1303⟩,⟨Z2229,(R Z5775 u48 48),Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4466,Z7391,(R u65 Z452 65)⟩,⟨Z1659,Z5156,Z1659,Z1659⟩,⟨Z2378,Z5960,Z2378,Z2378⟩,⟨Z3437,(R Z6824 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z702,(R Z4733 u76 76),(R (R Z7680 u92 92) u118 118),Z702⟩,⟨Z1874,(R Z5276 u84 84),Z1874,Z1874⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6151,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3666,Z6945,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,Z7128,(R u65 Z69 65)⟩,⟨(R u22 Z1086 22),(R Z4911 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2055 u48 48),Z5608,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2992,Z6552,Z2992,Z2992⟩⟩,⟨⟨Z284,(R Z4234 u84 84),Z7248,Z284⟩,⟨Z1366,(R (R Z5032 u48 48) u76 76),Z1366,Z1366⟩,⟨(R u42 Z2256 42),Z5794,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u94 Z3222 94),(R Z6719 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z512,(R Z4574 u48 48),(R Z7459 u118 118),Z512⟩,⟨(R Z1759 u106 106),(R Z5183 u48 48),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6016,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3495,(R Z6856 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z732 15),Z4759,Z7747,(R u15 Z732 15)⟩,⟨Z1919,(R Z5302 u84 84),Z1919,Z1919⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6203,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3706,(R Z6999 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),(R Z7153 u104 104),(R u65 Z130 65)⟩,⟨Z1168,(R (R Z4931 u76 76) u84 84),Z1168,Z1168⟩,⟨(R u42 Z2139 42),(R Z5647 u48 48),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3045 127),Z6599,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4346,(R Z7277 u104 104),(R u79 Z334 79)⟩,⟨Z1409,(R Z5055 u76 76),Z1409,Z1409⟩,⟨Z2316,(R Z5824 u48 48),Z2316,Z2316⟩,⟨(R u127 Z3257 127),(R Z6746 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z586,Z4614,(R Z7598 u104 104),Z586⟩,⟨Z1800,(R Z5223 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2527 113),(R Z6073 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3540,(R Z6889 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z763 15),(R Z4781 u84 84),Z7775,(R u15 Z763 15)⟩,⟨Z1936,(R Z5469 u48 48),Z1936,Z1936⟩,⟨(R u22 Z2769 22),Z6255,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3741,Z7026,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7062,(R u65 Z23 65)⟩,⟨Z938,Z4866,(R (R Z7821 u104 104) u118 118),Z938⟩,⟨Z1977,Z5549,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u52 52),Z6411,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z189 u76 76),Z4136,(R Z7186 u118 118),(R Z189 u76 76)⟩,⟨Z1283,(R Z4982 u76 76),Z1283,Z1283⟩,⟨(R u42 Z2162 42),Z5756,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u116 Z3105 116),(R (R Z6648 u104 104) u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4408 u48 48),(R Z7355 u104 104),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5111 u48 48),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u42 Z2354 42),Z5862,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3393,(R Z6781 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z658 79),Z4704,(R (R Z7660 u92 92) u104 104),(R u79 Z658 79)⟩,⟨Z1846,(R Z5253 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2551 49),(R Z6124 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,Z6922,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7102,(R u1 Z41 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4894 u48 48),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2033,(R Z5577 u48 48),Z2033,Z2033⟩,⟨(R u113 Z2956 113),(R Z6479 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4200 u84 84),Z7222,(R u65 Z238 65)⟩,⟨(R u94 Z1320 94),(R Z5018 u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨Z3175,(R Z6684 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u42 Z472 42),Z4484,Z7422,(R u42 Z472 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5161 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2388,(R Z5984 u92 92),Z2388,Z2388⟩,⟨Z3455,Z6839,Z3455,Z3455⟩⟩,⟨⟨Z706,(R Z4741 u76 76),(R (R Z7687 u92 92) u118 118),Z706⟩,⟨Z1896,(R Z5283 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2634 113),(R Z6163 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3679,(R Z6972 u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z88,Z4032,Z7132,Z88⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4916 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2109,(R Z5613 u48 48),Z2109,Z2109⟩,⟨Z3006,(R Z6564 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z294 u86 86),(R Z4242 u84 84),Z7252,(R Z294 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5043 u48 48) u76 76),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2273,Z5805,Z2273,Z2273⟩,⟨(R u63 Z3234 63),Z6727,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4586,Z7478,(R u79 Z550 79)⟩,⟨(R Z1763 u106 106),(R Z5189 u48 48),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6028,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3503,(R Z6864 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z738 15),Z4766,(R (R Z7752 u104 104) u118 118),(R u15 Z738 15)⟩,⟨Z1924,(R Z5306 u84 84),Z1924,Z1924⟩,⟨Z2700,(R Z6208 u104 104),Z2700,Z2700⟩,⟨Z3713,(R Z7009 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z147,(R Z4084 u76 76),Z7158,Z147⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z4935 u76 76) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u42 Z2143 42),Z5663,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3056 127),Z6607,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4358,Z7283,(R u79 Z344 79)⟩,⟨Z1418,(R Z5060 u84 84),Z1418,Z1418⟩,⟨Z2327,Z5830,Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R Z6752 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z590,Z4628,Z7622,Z590⟩,⟨Z1813,(R Z5230 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2531 113),Z6083,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3561,Z6896,Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4816,(R (R Z7780 u104 104) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1940,Z5486,Z1940,Z1940⟩,⟨(R u63 Z2815 63),Z6280,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,(R Z7036 u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,Z7069,(R u65 Z27 65)⟩,⟨Z960,Z4873,(R Z7826 u104 104),Z960⟩,⟨Z2001,(R Z5555 u48 48),Z2001,Z2001⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6428,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4156,Z7192,(R (R Z193 u76 76) u84 84)⟩,⟨Z1288,(R Z4990 u76 76),Z1288,Z1288⟩,⟨Z2212,Z5760,Z2212,Z2212⟩,⟨(R u63 Z3127 63),Z6655,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4432,Z7361,(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5123 u48 48),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2358,Z5866,Z2358,Z2358⟩,⟨Z3399,Z6788,Z3399,Z3399⟩⟩,⟨⟨Z671,(R Z4714 u48 48),(R (R Z7669 u92 92) u104 104),Z671⟩,⟨(R u116 Z1854 116),(R Z5257 u84 84),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2575 113),Z6136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3645,(R Z6930 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7109 u92 92),(R u1 Z45 1)⟩,⟨Z1065,(R Z4900 u48 48),Z1065,Z1065⟩,⟨Z2040,(R Z5581 u48 48),Z2040,Z2040⟩,⟨(R u42 Z2968 42),Z6535,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4208 u84 84),(R Z7229 u92 92),(R u22 Z255 22)⟩,⟨(R u94 Z1332 94),(R Z5023 u76 76),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2241,(R Z5785 u48 48),Z2241,Z2241⟩,⟨(R Z3199 u30 30),(R Z6696 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z491,Z4504,(R Z7429 u92 92),Z491⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2395 u106 106),Z5999,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3462,Z6843,Z3462,Z3462⟩⟩,⟨⟨(R u94 Z716 94),(R Z4746 u76 76),Z7737,(R u94 Z716 94)⟩,⟨Z1901,(R (R Z5288 u48 48) u84 84),Z1901,Z1901⟩,⟨(R u116 Z2679 116),Z6172,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3689,(R Z6977 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R Z7138 u104 104),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R Z4920 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,Z5619,Z2128,Z2128⟩,⟨(R Z3014 u106 106),(R Z6576 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4250 u84 84),(R Z7258 u104 104),(R Z298 u86 86)⟩,⟨(R Z1393 u95 95),(R (R Z5047 u48 48) u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2289 u106 106),Z5810,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3239 63),Z6735,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4598,(R Z7488 u118 118),(R u79 Z557 79)⟩,⟨Z1787,(R Z5212 u84 84),Z1787,Z1787⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6036,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3512,Z6870,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z748 79),(R Z4771 u84 84),(R Z7757 u118 118),(R u79 Z748 79)⟩,⟨Z1928,(R Z5310 u84 84),Z1928,Z1928⟩,⟨(R u113 Z2739 113),Z6216,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,(R Z7014 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,(R Z4098 u76 76),(R Z7165 u118 118),Z159⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4961 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2147 42),Z5674,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z360,Z4366,Z7289,Z360⟩,⟨(R Z1470 u30 30),(R Z5065 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2331,(R Z5834 u48 48),Z2331,Z2331⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z621 15),Z4640,(R Z7632 u118 118),(R u15 Z621 15)⟩,⟨Z1818,(R Z5234 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2535 113),(R Z6095 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3582,Z6904,Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4821,Z7793,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,(R Z5504 u48 48),Z1944,Z1944⟩,⟨(R u127 Z2837 127),Z6311,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3787,(R Z7041 u92 92),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40743 ok40743)
