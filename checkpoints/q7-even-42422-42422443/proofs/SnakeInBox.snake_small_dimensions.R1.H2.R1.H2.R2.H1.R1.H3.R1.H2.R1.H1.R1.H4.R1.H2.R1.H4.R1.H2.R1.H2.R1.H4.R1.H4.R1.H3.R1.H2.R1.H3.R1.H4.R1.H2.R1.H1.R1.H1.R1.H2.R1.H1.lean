import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 129750157590584) (lf 57349)) (node (lf 1237135) (lf 13423050780) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1044912086343999500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590604) (lf 7453331357280361742344) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1188959098322862084) (lf 927848735286345744) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994736874783047434250) (lf 105565599039546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 761877) (lf 1044940127917113380) (lf 761877) (lf 761877)) (node (lf 8121147447) (lf 8560181039900245147660) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971768328) (lf 113263121031246) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 113263120072756) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555702301) (lf 120959097602104) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 8560199058696801173524) (lf 1007727) (lf 1007727))) (node (node (lf 87971199107220) (lf 85772107743256) (lf 87971199107220) (lf 87971199107220)) (node (lf 516143) (lf 1117012562409111628) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1044957723190165586) (lf 15638241477) (lf 15638241477)) (node (lf 3391763) (lf 846767997195878438) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1204363) (lf 3408225) (lf 8560280145480326545468) (lf 1204363)) (node (lf 12953329821) (lf 7084369465202851627036) (lf 12953329821) (lf 12953329821)) (node (lf 59928551661581) (lf 860285395295158292) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 666609714423037964) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 927848735823216664) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 14631370842) (lf 11745452175) (lf 11745452175)) (node (lf 999917328870719638) (lf 1062954526560845862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024313) (lf 6567779561946705330196) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 864791189114060854) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 105015977869372) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 6936777502612443775012) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 13423018008) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 860268901815189512) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 127551134302303) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 8560136024794692288562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 945863681672626244) (lf 4630814725)) (node (lf 1400995) (lf 9150566931048665137180) (lf 1400995) (lf 1400995)) (node (lf 15101190289) (lf 945837291984273428) (lf 15101190289) (lf 15101190289)) (node (lf 141303419347177) (lf 738667312487628812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887580933094851559428) (lf 1080971123422527516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 123159664394326) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398278219) (lf 1044940128319766570) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 7305712375291212873748) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657363) (lf 6715299469142098378768) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399583387) (lf 9298167921729048674362) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 1062972120760156228) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 7305757420083579682852) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 963853888912785432) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 1004418174752014344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 666607515399782408) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 945853786067976242) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 8707908148962381332554) (lf 4764852231)) (node (lf 12282290311) (lf 12214255668) (lf 12282290311) (lf 12282290311)) (node (lf 981902380672499858) (lf 105014366765092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 76973599031308) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 15033720928) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 9150593962542034059310) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 1004413779524010034) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 7305757411287486660628) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429659287) (lf 131951059927056) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 123158724870220) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 1062972120894373958) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 990882085760368676) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615890572) (lf 9150449835259330035736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638012103) (lf 860285394758287372) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 7231925392399170682888) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 1062957271447273528) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 8117450201319434911804) (lf 155655)) (node (lf 2214830105) (lf 119857237147676) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 105012756643852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 7453367386077380771848) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 84122371432583) (lf 1116999919636250640) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167022219) (lf 136351925076026) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852499013) (lf 105014367256612) (lf 7852499013) (lf 7852499013)) (node (lf 16712130775) (lf 8560199054298754662412) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520417976457) (lf 131954818703472) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 131954818023476) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 129757338239032) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 8560235087493820203028) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 900805697581842456) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 1135030259721961548) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 115461539659858) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 846770192461004842) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1044938475428446268) (lf 1597587)) (node (lf 15100813465) (lf 9150422815860589019164) (lf 15100813465) (lf 15100813465)) (node (lf 12322920488879339945998) (lf 122605479067668) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 8117234002149041668108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403029131) (lf 1008913529116033048) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 16913072252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794711) (lf 122606687518758) (lf 794711) (lf 794711)) (node (lf 140754200477928) (lf 8560027921910960783380) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013707411) (lf 1117010368419266646) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 963880283634581558) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 8117369123332002562084) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069837) (lf 119856968712216) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 860280996443275272) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 129757338304620) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 7748515314347014651954) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 8707908145663846449220) (lf 13221568645)) (node (lf 1315106070263537698) (lf 9298275991627431346204) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 16175079569) (lf 1044940126843371540) (lf 16175079569) (lf 16175079569)) (node (lf 17248952557) (lf 8560054939110678544396) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474035109892) (lf 1335348) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031319406406334308386) (lf 136354072559706) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104575551798932480008470554) (lf 105014769909802) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 8560090972305744085012) (lf 16846250171) (lf 16846250171))) (node (node (lf 85772108734610) (lf 85771570872336) (lf 85772108734610) (lf 85772108734610)) (node (lf 9224227824150620029098) (lf 1117002671636545600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 909835989198389318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 8560136017098110894116) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 1116976278525083672) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393167559) (lf 1044940126038065160) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 666607519426314248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 1062947376379822130) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 990907374527807570) (lf 11208302727)) (node (lf 11208532105) (lf 622644) (lf 11208532105) (lf 11208532105)) (node (lf 761939) (lf 882810541331480612) (lf 761939) (lf 761939)) (node (lf 16846315699) (lf 7748479264659274694668) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 16644595832) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 1008906378532012084) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 1044940128856637490) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 8560136008302017871892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 109960826880016) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 981902379933450326) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 1004418179181199434) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 801731996895559718) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 1008916277895102488) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 882810539720867852) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 801715508247674888) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 990902974870536248) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 7453376421863937851452) (lf 1138821)) (node (lf 2214797329) (lf 138548935098396) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 738671709124853780) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 882780301540491272) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13490004101) (lf 10939990040) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578863022218) (lf 113262583201856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 860285396503117862) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8707809035685718540300) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 119857706909772) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 123151745384500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 882810542942093372) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1044916485195890708) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 8264843990133075312664) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 9150593984532266614870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1044956066809110620) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 8560172049193664806954) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 7748542345840383574084) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 963880281889751068) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893197967) (lf 1004410478975811604) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323242088) (lf 6567779557548658819084) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 16107044940) (lf 16174669969) (lf 16174669969)) (node (lf 6510272537) (lf 882798991828877354) (lf 6510272537) (lf 6510272537)) (node (lf 17181909224) (lf 6936723450620822208532) (lf 17181909224) (lf 17181909224))) (node (node (lf 12013756563) (lf 1117012567442522202) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 9298276005921082507318) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 945863686705791044) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 891802890870915108) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 138548666662936) (lf 51131384569869) (lf 51131384569869)) (node (lf 125907571875973) (lf 882780300131205128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621357445551800420) (lf 6936606350433440595976) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309867) (lf 7453376416366379712562) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 8707773038774536716358) (lf 11074183301)) (node (lf 125355399856260) (lf 105564793733166) (lf 125355399856260) (lf 125355399856260)) (node (lf 131956429406352) (lf 1062972117538930708) (lf 131956429406352) (lf 131956429406352)) (node (lf 2105585) (lf 846753699786588172) (lf 2105585) (lf 2105585))) (node (node (lf 702640716170477700) (lf 12886237248) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 136355548954736) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 122607492333618) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 891794094777892884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1116998268757835840) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 945864779774967878) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 7748515306650433257508) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 7896026202248525037592) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 105012488208392) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 7231862342004387381256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 1044938474622779448) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 1062970466124005468) (lf 11208417415)) (node (lf 1351817) (lf 16107044916) (lf 1351817) (lf 1351817)) (node (lf 6241804357) (lf 891802892548751396) (lf 6241804357) (lf 6241804357)) (node (lf 7852679221) (lf 846753703544717324) (lf 7852679221) (lf 7852679221))) (node (node (lf 7600842263877932630150) (lf 13423370292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 1135009369000722484) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869853) (lf 105015306780722) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606910172) (lf 7748515297854340235284) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 31337759285257) (lf 864770298393133072) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565801365660) (lf 1135024767264325718) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047258149) (lf 1044946171204460618) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 846767993437749286) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 8265105198911463276568) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 891789698409218060) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 909801896486043656) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 990907372917112888) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 8707773033276978577468) (lf 1138823)) (node (lf 6509830161) (lf 981870486713958428) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 860280997248581652) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 8707854069482969071624) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379382255801213173892) (lf 864780748853870616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 138551351017536) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 1004413778718703654) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 990868891620835340) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 138551552344140) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 1008926169741606964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1135030266232520860) (lf 1044940129527726140) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 765702100364902436) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 95667712540696) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 122605479125012) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 122610311397468) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 990889780730855474) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 909834884653596740) (lf 2483134469)) (node (lf 352291) (lf 1116978477548535836) (lf 352291) (lf 352291)) (node (lf 15101190345) (lf 909832138022010900) (lf 15101190345) (lf 15101190345)) (node (lf 132507192107241) (lf 7453223273088327909388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 927848736091652124) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 119860592590926) (lf 131954281660560) (lf 131954281660560)) (node (lf 991257) (lf 909832139498405930) (lf 991257) (lf 991257)) (node (lf 8255135803) (lf 765693308298412052) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946361877) (lf 1135043458626453624) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 109963645648954) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 1004423676336767044) (lf 15101304993) (lf 15101304993)) (node (lf 8657838145) (lf 1044925280483213348) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 864774695634239512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026930679425286276) (lf 909832137216704520) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 8559919828922833928200) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 8560199075189475590194) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3424633) (lf 8707809069770579001418) (lf 1105927)) (node (lf 10847144907794593103878) (lf 117659421818926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 860280998322323492) (lf 6107619411) (lf 6107619411)) (node (lf 7986896979) (lf 945832893065134092) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771370446980) (lf 13825761358) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089973376418857106) (lf 109962840145966) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 882810542271004722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 1044916484390191124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 113259361976336) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504349) (lf 9150593972437638709312) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 1044943978019749958) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 8560199067492894195748) (lf 3285391) (lf 3285391))) (node (node (lf 6936696433977169445004) (lf 864774696439644184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 1004384090159480844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 6936723444023752441864) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 909834881834975288) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 1335363) (lf 1122313) (lf 1122313)) (node (lf 127554490237064) (lf 13423263798) (lf 127554490237064) (lf 127554490237064)) (node (lf 5570600981) (lf 945846088077295652) (lf 5570600981) (lf 5570600981)) (node (lf 68727329300533) (lf 8560172032700990390284) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10035172900632860393480) (lf 1116992774085738550) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 1008911876090232884) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321741) (lf 107764957872184) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 882786898610257940) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 84122774184073) (lf 963880281084444688) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551351550108) (lf 1135020364117164108) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852564549) (lf 122609103437898) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 91267250192422) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 10469408796) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 1004418175020449804) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630988) (lf 1062924286098341896) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342663) (lf 1062970465587003448) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7305793462074738245692) (lf 90117)) (node (lf 1564823) (lf 10469605404) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1062954524816015372) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 8560136001704948105224) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1188963496369373188) (lf 963877532305375248) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10994736881380117200906) (lf 13423296570) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 958533) (lf 1044925280483532836) (lf 958533) (lf 958533)) (node (lf 7986896951) (lf 8707754992490189996044) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956877) (lf 117661167542358) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 117661166649396) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 122610311200824) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 8707773011286746021908) (lf 974959) (lf 974959))) (node (node (lf 84122707067016) (lf 702645108243398680) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581247) (lf 1135026961187029068) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 1062964973599031378) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 801734195918815274) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3473761) (lf 8707854098070271393852) (lf 1335435)) (node (lf 15100813469) (lf 900819991501651996) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468941) (lf 801722103908155412) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 6936642381429482881036) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 963859940656201752) (lf 2885902347) (lf 2885902347)) (node (lf 11745419407) (lf 15034024032) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 1062972118746890278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 738671706507608084) (lf 8121032761) (lf 8121032761))) (node (node (lf 82814444134824463330082835) (lf 981902379597906006) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 8265006136212335362102) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 122608163913788) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 7231925407792333471780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 10201169944) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 666607518017028104) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 127558315049064) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 846774594265645106) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 8560280149878373056580) (lf 9463472261)) (node (lf 1466531) (lf 9298140883638609985564) (lf 1466531) (lf 1466531)) (node (lf 16175079625) (lf 1004418175557320724) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 6567788564747913576460) (lf 16175177961) (lf 16175177961))) (node (node (lf 81000833945388945089052676) (lf 1116999920441557020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 131955757547606) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 1044928579018416170) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 7453286327881157722132) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 7084234350616960499728) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001394393259) (lf 9298276008120105762874) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 107764958265412) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 7453331372673524531236) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186381) (lf 981868287690702872) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106338197510) (lf 990896930509520904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 6936642379230459625480) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326259) (lf 8560280139982768406578) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 1044946172009840714) (lf 4765048839)) (node (lf 15503646887) (lf 12482723892) (lf 15503646887) (lf 15503646887)) (node (lf 1089988771729391762) (lf 122606552809508) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 7231970430594467725324) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 15033983072) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 864791188308672564) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 945860937054306354) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 7453331363877431509012) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 136349106503696) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 136352864600140) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 108864469893190) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 8707908128071660404772) (lf 3383707) (lf 3383707))) (node (node (lf 270363) (lf 9298023787849274884120) (lf 270363) (lf 270363)) (node (lf 13490512009) (lf 105012756152332) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 7453286321284087955464) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 107759924707384) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 8560172059089269456956) (lf 155659)) (node (lf 2214830097) (lf 123155772080156) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 76973599350796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 8117450172732132589576) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268778631) (lf 1135014318145765392) (lf 10268778631) (lf 10268778631)) (node (lf 837765199679471754) (lf 138550948364346) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241689621) (lf 90167738884132) (lf 6241689621) (lf 6241689621)) (node (lf 16712130743) (lf 8707773006888699510796) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 136352865214584) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 138551887888436) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 12818743352) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 945837293393559572) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 702645109854011416) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 1135039055815114828) (lf 1581121) (lf 1581121)) (node (lf 1062977070777794724) (lf 115456506323026) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490077) (lf 882798990016839722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 1062952873937961020) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 900825489059872796) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339913230) (lf 1004406080929234964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 8559955859918876213260) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 1080971123154092056) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 13825065036) (lf 1581231) (lf 1581231)) (node (lf 991319) (lf 860285396771553322) (lf 991319) (lf 991319)) (node (lf 17181909238) (lf 8707601874500905631764) (lf 17181909238) (lf 17181909238))) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 1117002670965456950) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 909834889686761540) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 801730901410463780) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 860285394489851912) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 8117450195821876772914) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 1044942873474957380) (lf 10000375941)) (node (lf 1315106069256880132) (lf 11677368366) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131956429406408) (lf 1044916484390510612) (lf 131956429406408) (lf 131956429406408)) (node (lf 1974509) (lf 801717703244398604) (lf 1974509) (lf 1974509))) (node (node (lf 9887797112474236461060) (lf 548916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 92487031301390908245950482) (lf 131956428636256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 93466273767466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 801722105317441556) (lf 16846119099) (lf 16846119099))) (node (node (lf 83572884127876) (lf 702640710196887568) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150620029082) (lf 1135017070146060352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 909835982755938374) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 8707709969688055742500) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 1134990677303001112) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486189767) (lf 1044909887320743944) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712081641) (lf 6567779555349635563528) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 882808885621522488) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 1062964968565866578) (lf 13355786375)) (node (lf 1368201) (lf 13825065012) (lf 1368201) (lf 1368201)) (node (lf 680005) (lf 882795693293994020) (lf 680005) (lf 680005)) (node (lf 16309182643) (lf 8117414146134136815628) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 16912769148) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 1080963973643681844) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555816989) (lf 1062954527366152242) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653501) (lf 8707709960891962720276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 1134986279256490000) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 1008923977697722454) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 990902981514461258) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7231925408891845099558) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 1117002668952191000) (lf 778267) (lf 778267)) (node (lf 128106595131529) (lf 882782499154460684) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 846751500763332616) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 1044946171204288568) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8560181066288524214332) (lf 1204357)) (node (lf 4362346521) (lf 864776894657495068) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 1004392886789505044) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168868) (lf 8560199052099731406856) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268844169) (lf 10201096216) (lf 10268844169) (lf 10268844169)) (node (lf 8633913991695749628042) (lf 123158187999296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839151175) (lf 105014500982822) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 945832895347048460) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 119859854393420) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 138546787221556) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 882808887433527356) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1062930883705405460) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 8855139800492854706200) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 9150593986731289870426) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1062970471157170268) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 846774590507515954) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8117477227315245695044) (lf 2483101701)) (node (lf 1335331) (lf 963856087936237596) (lf 1335331) (lf 1335331)) (node (lf 16040714439) (lf 891817739512496148) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 738667308461096972) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 11476885643) (lf 11476885643)) (node (lf 1581201) (lf 16643981388) (lf 1581201) (lf 1581201)) (node (lf 8120885273) (lf 1004410480452206634) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 747678909788897300) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1135026965952036954) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 900825491073138746) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 945863680263340100) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 909817289648832548) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 8264925054926368129048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357748953282) (lf 1004410478170505224) (lf 125357748953282) (lf 125357748953282)) (node (lf 1621361843598311524) (lf 7231754255613330292744) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326251) (lf 7748524321546269409330) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 8560280150977884684358) (lf 13221666949)) (node (lf 1368103) (lf 13423198254) (lf 1368103) (lf 1368103)) (node (lf 1080987069697294480) (lf 105013293514772) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1990771) (lf 882782497342423052) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 13087801408) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 138554572243056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 860290894866645042) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 909808493555810324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 105562780467216) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 8265105220901695832128) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 1004418178912763974) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8560172045895129923620) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 8264961083723387158552) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 74774576095240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 8560027915313891016712) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 1062952873400696888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 1062977063193772136) (lf 13355901063)) (node (lf 1908901) (lf 16643981364) (lf 1908901) (lf 1908901)) (node (lf 7852499027) (lf 909832139095752740) (lf 7852499027) (lf 7852499027)) (node (lf 8389599349) (lf 7453367388276404027404) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 13086851124) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 109964048203828) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605901) (lf 122607492825138) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 8117450179329202356244) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677893641) (lf 8265006115321614434320) (lf 1677893641) (lf 1677893641)) (node (lf 138551351550138) (lf 1117012567778066522) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852630117) (lf 1062960575552520266) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 882796790993584166) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 9150548914451132366872) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 909832137485139980) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 945830694041878536) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211591) (lf 1062964968028782648) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 8560235109484052758588) (lf 1204359)) (node (lf 6510092321) (lf 1008892084880834588) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 765693306889125908) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 8707908112678497615880) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 109964250251288) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1638476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 945860936248999974) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131113) (lf 8707908114877520871436) (lf 8121131113) (lf 8121131113))) (node (node (lf 1543675923) (lf 963883583041880142) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 1135030259721961524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266232520860) (lf 1044938474623066172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 6936741473815424745508) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 10200973336) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 860264503768612872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 1062977068226936936) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1044932977064607794) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 8117513256112264724548) (lf 4630618117)) (node (lf 417827) (lf 1134992876326453276) (lf 417827) (lf 417827)) (node (lf 16174932169) (lf 909808494965243924) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 8117306059743079727116) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 123159127523406) (lf 1466419) (lf 1466419)) (node (lf 8120967193) (lf 945860936517435434) (lf 8120967193) (lf 8120967193)) (node (lf 16980599027) (lf 801722101290909716) (lf 16980599027) (lf 16980599027))) (node (node (lf 3556974613) (lf 5756068777307456864272) (lf 3556974613) (lf 3556974613)) (node (lf 33539064487979) (lf 963880283903017018) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 1044942878508122180) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 1062939679261130788) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 109961363750936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357547602052) (lf 1004413776705437704) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835915977) (lf 8707493781512778776584) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 909824989048946738) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 945866980207509578) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 123156980039726) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 1004396186398179364) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 990868890009927692) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771571798148) (lf 14362632278) (lf 85771571798148) (lf 85771571798148)) (node (lf 8929061901273685835922) (lf 927851486078681134) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1004410480989077554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 1062930883168108564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 117657408552976) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 9298167925027583557696) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 1044943972181205062) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8707773020082839044132) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 7896071238244798824472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 860277698176778252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 765686707202113544) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 945863679390810168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271623) (lf 878285499884830736) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 12214435894) (lf 1400875) (lf 1400875)) (node (lf 7852417045) (lf 1004418176631062564) (lf 7852417045) (lf 7852417045)) (node (lf 8389566517) (lf 8707745985290935238668) (lf 8389566517) (lf 8389566517))) (node (node (lf 1224988445433233416) (lf 109964250579008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 1116998268757737524) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 107758515421240) (lf 8389402717) (lf 8389402717)) (node (lf 1153060608667254972) (lf 8560181044298291658772) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 88520954912905) (lf 1008916277358231568) (lf 88520954912905) (lf 88520954912905)) (node (lf 532543) (lf 981902372551442508) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1004423677276291154) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 7231970444888118886438) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 100066027552796) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 990896930777956364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408036) (lf 74774575775752) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 120954064437304) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7453367414664683094076) (lf 155653)) (node (lf 1826967) (lf 113260167282716) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 1062926485121916940) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 8707709954294892953608) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1188963496839159814) (lf 981891930814890000) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102816082649227) (lf 12482871354) (lf 102816082649227) (lf 102816082649227)) (node (lf 565269) (lf 1062954526426628132) (lf 565269) (lf 565269)) (node (lf 16712130803) (lf 7748542315054057996300) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956873) (lf 119860190797914) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 119860189937716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369933) (lf 127556167467064) (lf 8389369933) (lf 8389369933)) (node (lf 115457138689183988937637950) (lf 909808496374530068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971199107208) (lf 6715317487938654404632) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564859) (lf 1080987063388209228) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1062964968028889170) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 7231925411090868355114) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3490145) (lf 990895279899902012) (lf 1597579)) (node (lf 10805780625) (lf 9150404801462079504412) (lf 10805780625) (lf 10805780625)) (node (lf 12249124504285601153036) (lf 1004400583371014164) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 963877532842246168) (lf 5033517067) (lf 5033517067)) (node (lf 16040452263) (lf 16107765872) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 105014501474342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 6936714443421567451156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 9150449851752004452406) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 891820491177246788) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 7453286336677250744356) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 113259898847256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 860277697908342792) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 129755190820972) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 7305793456577180106802) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8707854102468317904964) (lf 10000343173)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 15101141137) (lf 990873288258060308) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 747674507715854348) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797105876965343236) (lf 1135014318951071772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 136353804124246) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 1062954526829281322) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 7748434233061047418900) (lf 16846315707) (lf 16846315707))) (node (node (lf 702645114753925252) (lf 8264825971336519286800) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102816351084699) (lf 109964048302144) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 107759924928580) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 7748479277853414228004) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 1008889885857579032) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504384708614) (lf 990866691188293640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 7231790284410349322248) (lf 16712016101) (lf 16712016101)) (node (lf 3375413) (lf 990889782341763122) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 1062960570519355466) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 12885426228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 860290893927120932) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 7305757406889440149516) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834789) (lf 109963377033268) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510321755) (lf 1004418177570586674) (lf 6510321755) (lf 6510321755)) (node (lf 139105067180253) (lf 7748479269057321205780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 138551887888460) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 108859436556358) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 1044925281288912932) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 109961363947544) (lf 270351) (lf 270351)) (node (lf 128106595147913) (lf 122604942196748) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 7748434226463977652232) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1062958370958917688) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 8707746011679214305340) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 131951865233436) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 122604942688268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302051044) (lf 8560172030501967134728) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13490004103) (lf 878287699444989976) (lf 13490004103) (lf 13490004103)) (node (lf 1053944579064422562) (lf 13423345728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852498965) (lf 122606553301028) (lf 7852498965) (lf 7852498965)) (node (lf 16577880279) (lf 909804098328018956) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 138551888470140) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508519) (lf 117653516156980) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103322218715) (lf 7785406520) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 8560280123490093989908) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 7600761203478323494936) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 1135043453861691468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 122609640308818) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 93466273447978) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3195235) (lf 7453376426261984362564) (lf 1089541)) (node (lf 15100813457) (lf 8265006121918684200988) (lf 15100813457) (lf 15100813457)) (node (lf 13893198023) (lf 882810540257738772) (lf 13893198023) (lf 13893198023)) (node (lf 62129856946281) (lf 8707529812508821061644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 1116982327987077144) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 14362001484) (lf 1433745) (lf 1433745)) (node (lf 712729) (lf 105014769418282) (lf 712729) (lf 712729)) (node (lf 16712122600) (lf 738671710534139924) (lf 16712122600) (lf 16712122600))) (node (node (lf 12013723795) (lf 1008926176385433690) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1116992771199696950) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 909834883244310596) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 846766893926121508) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129505521677) (lf 131951596797976) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 105012487716872) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 6051162634893771505672) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 8560172053591711318066) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 1062957271984472132) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 100067235512366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 123159128375440) (lf 1044957719029415956) (lf 123159128375440) (lf 123159128375440)) (node (lf 17248952553) (lf 8560090967907697573900) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 136354475212896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439179) (lf 122606955954218) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 846758097833099284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 95667175669776) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 963875879145537600) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1004413780866187334) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 846766897684250660) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 7084369463003828371480) (lf 103914654638221) (lf 103914654638221)) (node (lf 113812943986823) (lf 1062954524547579912) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175145161) (lf 738665109437841416) (lf 16175145161) (lf 16175145161)) (node (lf 3424567) (lf 909830483788398648) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 8707908158857985982556) (lf 11208351879)) (node (lf 1908903) (lf 14362001460) (lf 1908903) (lf 1908903)) (node (lf 958547) (lf 1004410480049553444) (lf 958547) (lf 958547)) (node (lf 8121131123) (lf 8560136003903971360780) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892706439) (lf 927848737299611694) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 1116992771199516724) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869901) (lf 1062972119552196658) (lf 6241869901) (lf 6241869901)) (node (lf 141304224522429) (lf 846758101591228436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7896026202252887867526) (lf 7084369458605781860368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139100906021021) (lf 1080981571735781462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 1004423676739420234) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8707664934791293583398) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 927825091357147160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012041) (lf 1004410478438940684) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 882780298319167496) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1062960569982206008) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 7748542341442337062972) (lf 1335429)) (node (lf 6509830169) (lf 109961632186396) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 860278798225293332) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8707773004689676255240) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 107212584681496) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 131954281152576) (lf 1433647) (lf 1433647)) (node (lf 7986667591) (lf 860290894061338662) (lf 7986667591) (lf 7986667591)) (node (lf 16577650871) (lf 8560280119092047478796) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 136352529055820) (lf 1187977) (lf 1187977)) (node (lf 135801968418983) (lf 981897974504865844) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295962) (lf 945859282216828988) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056415) (lf 747687701855387684) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 9150287705672744402968) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 9298276025712291807322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927751) (lf 1062972122370768988) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 882803388063350834) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 8560199085085080240196) (lf 4630585349)) (node (lf 303139) (lf 981870486714155036) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 891794096455729172) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200723052) (lf 6936714439023520940044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 109964250284060) (lf 13624369291) (lf 13624369291)) (node (lf 1974465) (lf 16912449612) (lf 1974465) (lf 1974465)) (node (lf 991329) (lf 891817740988891178) (lf 991329) (lf 991329)) (node (lf 8389615707) (lf 6567806583544469602324) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1117015865977405536) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242404404) (lf 8265006138411358617658) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12987084341976450695200) (lf 1004418178778546244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 945846087204667428) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280084) (lf 9297942723055982067736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 109964384813188) (lf 891817738707189768) (lf 109964384813188) (lf 109964384813188)) (node (lf 1621361844068098150) (lf 7453115184498247565320) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359023) (lf 8117459203021131530290) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 8707908146763358076998) (lf 13221798021)) (node (lf 30239724199943) (lf 11677564974) (lf 30239724199943) (lf 30239724199943)) (node (lf 131956429357200) (lf 122605479559188) (lf 131956429357200) (lf 131956429357200)) (node (lf 7852679251) (lf 891789696731381772) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174300680324) (lf 622627) (lf 79174300680324) (lf 79174300680324)) (node (lf 1089973376620322978) (lf 138555109113976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 846774592856358962) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 945837291111645204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 13422952464) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 9150566950839874437184) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 990900776048754758) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8707745998485074772004) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 9150404799263056248856) (lf 121508719730837) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 860268902083624972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 738665113464373256) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 103361878130744) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 15637717129) (lf 16912449588) (lf 15637717129) (lf 15637717129)) (node (lf 6241804309) (lf 1004413778584485924) (lf 6241804309) (lf 6241804309)) (node (lf 68727597867061) (lf 7748515293456293724172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 138551552344116) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524332597) (lf 105558217064500) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398229021) (lf 122608163455032) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606779068) (lf 8560172037099036901396) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214797321) (lf 9150449830861283524624) (lf 2214797321) (lf 2214797321)) (node (lf 1135012671898730652) (lf 1117015866312949856) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 1062972121162809418) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 990883183661088806) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 9150593950447406153752) (lf 1564833) (lf 1564833)) (node (lf 58829174317131) (lf 1004413776973873164) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930661) (lf 990866690986672136) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227975) (lf 115456506216504) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 8707809062073997606972) (lf 1335431)) (node (lf 10805813401) (lf 1080949679992504348) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468997) (lf 1004396185324437524) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 1044909888126124040) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 89620398833688) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 13826064462) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 1004418176765280294) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 1044912087149379596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 1080977173353726030) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 837769591349788726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138553297944732) (lf 1062954528037240892) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 8560054952304818077732) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 102264782405656) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 630578720997998600) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1062977062656868447) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1062947375842525234) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3178861) (lf 8560235113882099269700) (lf 2483200005)) (node (lf 1351843) (lf 8043744272225569259548) (lf 1351843) (lf 1351843)) (node (lf 13893181585) (lf 1004413777510744084) (lf 13893181585) (lf 13893181585)) (node (lf 16175194349) (lf 8560027917512914272268) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944059559947) (lf 981891931620196380) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 131955220676686) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956272664) (lf 1004418177033715754) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980599019) (lf 6936777493816350752788) (lf 16980599019) (lf 16980599019))) (node (node (lf 3557007381) (lf 83572547584016) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558541550665754) (lf 1135017069743407162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1044942872669577284) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 90167738564644) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 83567984410648) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 945860934235734024) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 6051198663690790535176) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 8117513246216660074546) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 8560280153176907939914) (lf 2617319431)) (node (lf 12282355879) (lf 136351119769646) (lf 12282355879) (lf 12282355879)) (node (lf 63227757748243) (lf 860285396368900132) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332435) (lf 1044912086343680012) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 14362894422) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 1008916279371497518) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 891817741525762098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 81371645542420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 119856431841296) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 9298276011418640646208) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 1062958376529264710) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 945846089486581796) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 8043645190834743672856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512069) (lf 1004393985764278284) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 801715504221143048) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 990899676335603768) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 878287698908119056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 131953610063926) (lf 58827831894059) (lf 58827831894059)) (node (lf 761925) (lf 990896932388569124) (lf 761925) (lf 761925)) (node (lf 112434676557187077582389300) (lf 882782500563746828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784716) (lf 1116998271643877440) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 1135012667535654964) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321693) (lf 122608700391480) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 891794097865015316) (lf 1056891) (lf 1056891))) (node (node (lf 720660063086346376) (lf 1117002668415320080) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516155) (lf 1117010363385823308) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1044950575089516626) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 8560136018197622521894) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 1004423672578670604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 7231970428395444469768) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195211) (lf 1062977062656868408) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 7748515319844572790844) (lf 90119)) (node (lf 8191210140627507527822) (lf 117658213859356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 1062972117002059788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 846751504521461768) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1188963496839159812) (lf 1080971122617221136) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (node (lf 958485) (lf 1062972118612672548) (lf 958485) (lf 958485)) (node (lf 16712130791) (lf 8117477196528920117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187983) (lf 123158725681248) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593222676) (lf 123158724870196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241755165) (lf 129755190755384) (lf 6241755165) (lf 6241755165)) (node (lf 2105595) (lf 8117513229723985657876) (lf 2105595) (lf 2105595))) (node (node (lf 87971199090824) (lf 7084252369413516525592) (lf 87971199090824) (lf 87971199090824)) (node (lf 1564855) (lf 1117015860944044108) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 1062972121699680338) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 801734199945347114) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8707908141265799938108) (lf 1335443)) (node (lf 12953329817) (lf 8264979100320919928860) (lf 12953329817) (lf 12953329817)) (node (lf 1695823) (lf 81368088772628) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 7453151215494289850380) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 981891931351760920) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 16644636792) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 91267250511910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477928) (lf 7231862348601457147924) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10403094675) (lf 1080981571400237142) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 109963377213494) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 7748434241857140441124) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1004392885984198664) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 129750157590623) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 7453367409167124955186) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 990899677946413124) (lf 11074084997)) (node (lf 1315079680977813508) (lf 9298167905236374257692) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 16174882961) (lf 1004423673115541524) (lf 16174882961) (lf 16174882961)) (node (lf 17248952557) (lf 6936723446222775697420) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474236461066) (lf 11678277678) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 92484965266054652776169490) (lf 131956025983066) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357961290) (lf 1062972119015325738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 8117369114535909539860) (lf 16846250203) (lf 16846250203))) (node (node (lf 702645114753925252) (lf 9150269686876188377104) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7010609527555859234970) (lf 1008916280579457088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 122608700784708) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 8117414159328276348964) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 1080947480969248792) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 1004423672310235144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 8559955857719852957704) (lf 15638241481) (lf 15638241481)) (node (lf 3391797) (lf 1044932977870307378) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 8560280157574954451026) (lf 10134560903)) (node (lf 1368229) (lf 1638452) (lf 1368229) (lf 1368229)) (node (lf 8929206034056095482002) (lf 1004406082002976804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 7453331359479384997900) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 16644333688) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 963870381587218484) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555817037) (lf 1004423675128807474) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180221) (lf 8117414150532183326740) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 864770297587728400) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696718364) (lf 963883583377424462) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8929278100447367282850) (lf 122608835002438) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 1062939679798427684) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 963880281621315608) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 860290892316508172) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 8117369107938839773192) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 108859436351544) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 882808888842813500) (lf 1106053)) (node (lf 6509830173) (lf 136349911810076) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 860277698713649172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168874) (lf 8707745983091911983112) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10268778629) (lf 10200834072) (lf 10268778629) (lf 10268778629)) (node (lf 1053937981793255562) (lf 12885524544) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852302357) (lf 860280998456541222) (lf 7852302357) (lf 7852302357)) (node (lf 16577880247) (lf 8560235083095773691916) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 117660831105100) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 119852807847988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 14966227000) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 990873289667346452) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 8043483061248158040088) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601592) (lf 9298276019115222040654) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 1044956072647655516) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 8560136020396645777450) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3228003) (lf 891820486144081988) (lf 872488965)) (node (lf 15101075617) (lf 9150449837458353291292) (lf 15101075617) (lf 15101075617)) (node (lf 16040714443) (lf 882786897200971796) (lf 16040714443) (lf 16040714443)) (node (lf 70926084186217) (lf 666609718449569804) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 1116999920173121560) (lf 11476787339) (lf 11476787339)) (node (lf 1974447) (lf 15033172044) (lf 1974447) (lf 1974447)) (node (lf 8120967255) (lf 882810541734133802) (lf 8120967255) (lf 8120967255)) (node (lf 140754200477928) (lf 747678905762365460) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161207443) (lf 1080983770423492698) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 9298140897932261146678) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 882795691481956388) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 136349643374616) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512599404548) (lf 882810539452432392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 630578718380752904) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 882803391284674610) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 8560199086184591867974) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 102266258800686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131955221397648) (lf 1062930883168428052) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974505) (lf 801717707270930444) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720901) (lf 12483584058) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 138553498501216) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 105015306289202) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 882786895388934164) (lf 2072701) (lf 2072701))) (node (node (lf 85772108734596) (lf 9664102416) (lf 85772108734596) (lf 85772108734596)) (node (lf 9224227823600260169882) (lf 1008911876090331200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 945864786217418822) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 7453367401470543560740) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506840682637) (lf 900819991233216536) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 1062972116733624328) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 6936714436824497684488) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 945859281344233528) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 1044956067614490716) (lf 13355835527)) (node (lf 15637733513) (lf 15033172020) (lf 15637733513) (lf 15637733513)) (node (lf 679957) (lf 891817740586237988) (lf 679957) (lf 679957)) (node (lf 68727329415221) (lf 8707709956493916209164) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892968591) (lf 981891932828155950) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 109963645501492) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369947) (lf 97864320016434) (lf 8389369947) (lf 8389369947)) (node (lf 139104127525053) (lf 7453367392674450538516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1253401) (lf 9150404794865009737744) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 1117010368754810966) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 1044946177043005514) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 801732000922091558) (lf 3195149) (lf 3195149))) (node (node (lf 1319067) (lf 1116976278525280280) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 891817738975625228) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 891787497708126216) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 111058459639864) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 8560199080687033729084) (lf 1597573)) (node (lf 4362346513) (lf 85767007666204) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 1004393986301149204) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 8560280116893024223240) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490135177) (lf 878301993096364056) (lf 13490135177) (lf 13490135177)) (node (lf 25841409253391) (lf 136352327729216) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 1004410480183771174) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 8707854071681992327180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319057) (lf 138549404860492) (lf 1319057) (lf 1319057)) (node (lf 855784546461073558) (lf 1008923970718318644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160135155868) (lf 1004423675799896124) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056383) (lf 6936723459416915230756) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 9297861658262689251352) (lf 12550643867) (lf 12550643867)) (node (lf 12953559201) (lf 9298276029010826690656) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 120954064461916) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 891810587452309554) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 8707773037675025088580) (lf 1409392645)) (node (lf 319523) (lf 1008892084881031196) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 1004411578487455764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 7231862344203410636812) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 107212853313564) (lf 13624500363) (lf 13624500363)) (node (lf 1974417) (lf 117661569302606) (lf 1974417) (lf 1974417)) (node (lf 794649) (lf 1004411579963850794) (lf 794649) (lf 794649)) (node (lf 8389615675) (lf 8560054943508725055508) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750364184) (lf 9150449853951027707962) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 17248821469) (lf 990899676537126980) (lf 17248821469) (lf 17248821469)) (node (lf 8657969217) (lf 990882084149461028) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280076) (lf 819738698689445912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 891787499385962504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361844068098148) (lf 8117197971152999383048) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440943) (lf 891810590539431986) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 1044943972986585158) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 113261375242286) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 860278799299035172) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 909804095509299212) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798154) (lf 1335372) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089971177395601554) (lf 819750793317351470) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 882803388063408178) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 990873288056438804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659603) (lf 9664299024) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 9298140903429819285568) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 1004423676470984774) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 882795694703280164) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 900825488791437336) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 666609717040283660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 747672308692598792) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 891820483057057848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908873) (lf 105565330604086) (lf 1908873) (lf 1908873)) (node (lf 7852417093) (lf 945860936114782244) (lf 7852417093) (lf 7852417093)) (node (lf 8121131061) (lf 8117450174931155845132) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143082815497) (lf 864791194952532022) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 963875879145439284) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605853) (lf 107756703440952) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 8707745989688981749780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825410057) (lf 109960827076624) (lf 3825410057) (lf 3825410057)) (node (lf 138551150198940) (lf 1135043458961997944) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693605) (lf 111058459811914) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 1062940778772758566) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 9150666008041444212760) (lf 1826977) (lf 1826977)) (node (lf 58829979623499) (lf 945860934504169484) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930637) (lf 1044909887320424456) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 1044956066809086008) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 945859283626115132) (lf 1597575)) (node (lf 10805813393) (lf 1134992876326256668) (lf 10805813393) (lf 10805813393)) (node (lf 51132458639373) (lf 801722101760671764) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 107212584878104) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 14362935382) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951430) (lf 1004423674323501094) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 1062926485658894348) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570207763) (lf 1117005970372755534) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 900825490804703286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295900) (lf 1062972120223285308) (lf 138553499295900) (lf 138553499295900)) (node (lf 1958111) (lf 801730897383931940) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 105563317338136) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1004379691844468744) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 127556167565416) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 97864319959090) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 8707809066472044118084) (lf 4630683653)) (node (lf 1368227) (lf 8265123215508996046876) (lf 1368227) (lf 1368227)) (node (lf 16175079631) (lf 945860935041040404) (lf 16175079631) (lf 16175079631)) (node (lf 1974511) (lf 8707601870102859120652) (lf 1974511) (lf 1974511))) (node (node (lf 42333143965709) (lf 1008913529384468508) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225610018867) (lf 136353267253326) (lf 63225610018867) (lf 63225610018867)) (node (lf 1794139) (lf 1004423674591936554) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7231925398996240449556) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 684626311687372816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648939) (lf 9150566947541339553850) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1062957271447494724) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 7231970443788607258660) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186389) (lf 927825091356950552) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511682) (lf 945830694914506760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257865) (lf 6567707497755597504520) (lf 15638257865) (lf 15638257865)) (node (lf 3227955) (lf 8560235103986494619698) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 8707854105766852788298) (lf 4764803079)) (node (lf 11745419399) (lf 138550143057966) (lf 11745419399) (lf 11745419399)) (node (lf 1089990970954113218) (lf 1004400584444756004) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332403) (lf 1062926485121597452) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 14631067738) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 1008901980485681198) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 909832140035276850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 7231970434992514236436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282175639) (lf 123154966773776) (lf 12282175639) (lf 12282175639)) (node (lf 35738221977629) (lf 117661166649420) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 1062958370959122502) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 8560280132286187012132) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 8265006119719660945432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 110514274869385) (lf 860280996711710732) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 6936777487219280986120) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 1044942872669356088) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380318601250) (lf 136351656640566) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 958557) (lf 1004423674189283364) (lf 958557) (lf 958557)) (node (lf 8121147479) (lf 7453376395475658784780) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 13423370316) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 13422395444) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057741) (lf 122609640030264) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 720660063086346376) (lf 1134986279256686608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516151) (lf 1008926169741606988) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1044950569250971730) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 8707709970787567370278) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 105563585773596) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 1044940126306500620) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 7305757404690416893960) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3244363) (lf 127551134302264) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p27686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba075c0750b520f6a073c0eb01ce00aa8b4c46d090e120c77851678d7e144437a44638756118a1e7c161079d4596106835522c7062c0da5161841e20a40da878d8fca1e328afc6c106910ee602483b893e312e425a84ab13e145761c3815f062d216642d8858a2b70a7c1464e8d8826108474651599df211bc82044638cd6118a8a8d151141d0f3e2978691079e12928abcc551b1a11e46a3515584520602231c13508c5454e1f7842d07b513260c684590991454654b83551511453e0258602a29b14ac114873f0a750d2e1c2834aa29708a429d47b38bae027c2a4828110661f5c3d943bb80aa0eea8a4c12b08c9451e296852f08bd168e2d385a30e450b2e11d82ca95932b1422c8ac8a28b0eac0958462a2871b041a551418bae08e4871513f8e820e6a89ec3ab08c544ee2c8805f0b6642d60418e9790721dae40e876a8f6b42d43da4e8b81ba0a721a6c38506993a1e1c286c1069939ee0cb81dc9cef17b405b82909ce715bc2d946258c4a188c2b34afb8472027c1414aed87de10cc1ed49c993922bb473b84131d2d2bb64e48aed082239ea576c41713933a2c743841d1ce526de4e689b713922b8c1998aec93930c9c1958afa936f27344e489b7065226e289cc7110e0e1aba822c161094520be20c84152089207e0f781f902fd1fb611c80a50505094611e82508f5f20743f647a783de07e40c24251809a09423bdc41d083e36ea366c5550aae1b32359c13d03691a0e1c1874d045e0e6a13dc2190e6a148c30c838101ba0ce440f882310e2213c3c787b510de1dec4269137053a03f407f86350c6e09ec2c9805d013e00bc2eb856b05061ec43d7881d10ae1d6c41787a7001a152412d81550d0607b438281890d660d3289bc6190702037414d484990c6219442451358a461cd429a50db8ae600cc86d51338ae61b4c30051318aee175c11c809f21c20a048588798a25f444439d8722a25b0e9c298852f07b544ae0bb81731d9d44a605282808f7b21743de5127955e17dc5674187830e15ec2bb904c830f3d542b98f568307060c0f88186a24b04d4233430f86fe0c3a891c7670fd143f61bd90fca24300d41d7511f815a102288ec52f0c2600ac0c98206a23721c43da511990421e1e4328786a22f089c88ac1610309444e85a8808a2231af435d856681b7179431440d781ae004406d510f815a102a886c1e901f9442e35f85110ded44260c684caa20f186431b5105815a1032881c57f0bc21832880c523043643f429a90ff8fc220964138824a1fb086c1ca50fb8096427c01550f982be089c0c243b780a60eda0f0c66b026a0b5a0efc1df03de0782871c54921c61802126c571049943de2cb8063078943d61128184a1e741f4878c08110bf1e6c3b3c85f0ecd43be02581d1029943b608980d4a1d7069c25f86cf0a391ac611a8799106a093433b85b28d5b1ac438486aca1d31cf437850e7839a1e72872c6d108461802871c83d10ba20aa870c2350072093a86fc5d50bf94376021810b01a9436e11a82ff049d43662eb85fca1af089c0c050d5843a0602869c3af0c0220fe3f581cd90ae20fa084c1cd021203423aec7ed0eba43463d0907ca19f1a540b5831aa18f02a486350cd8f3241f23fdc7fb10ba1f9a865c1af019143263fd885d0f31092e01d82390afa092a863c0190022029c0868099218b05ec0bc8206a187158c2a783ba8c83190431c8722a18319a436582d8a17f1a540b584a28f071e7c4228782a177013c1db414f8d7e13720a4c14f00260522301c0ab01a117fe1d490ba8a7f180c29f85fea17b175420b8600a17717b405b840aa1731b241a450b781560a7c147509f824e049410346fb8a62189c21b43b5874a0ed237cc6f90e0e1bea3fbc81d0fed1eae84f87aaa16b21c442347f190ba1fea3a9c7530fe142ce3f8885d106942c642e87aaa15f00840a650ad8b0a0eea855c7f30ff942a60b08206906f16441e147c1805a429a3abc757106d1d663ac87c08fe71d5c3f950a78b124252852c3a50771428e1d283baa14318043fd909f90ba20f284ec7290c6d426e2c083a507ce0eda84cc1290299200e3ae88028f4b21743d247bf8f7e425e42b87aea12b08f412850938b2616ca848c12b0299423e411908d909e1dea309c16502d200aa307c6130a9a183a0b3c16702c600aa592c15d02b600aa3b1c0dd01fd0e4e1bd83928ec3186439a852501ba086429a881f10461d8c3b088170ef6213426580fd083618d24eac12905ad27364ea8b2506620c944e64b2593aa2c9419189e093ab0cbc190832d13a927ce25b84b5095227ca845c46908fa3f6a844c1f103f20772843d0871fba10547f450878832107c7ec4b7d93de2e1c2588b7ca10b08740af8184a10706540cc840ca10342047f684211fb1420620d84151fc140162109004a0ff07cc0fd81dc9cd739ac737841f204539ae210841d1cd541f611a824aa05708fc2ab82d104c939c616e907d21023d3416f8fa285bb41fc17a82dd05e23caa489c3ab074a407c738900f205610844898459121d420617182f91e4141f683e907fa0fe0ba417f8f1ea0ff3cf41728f9ea0fb3cb47c982ed1fa941ee0368071040d41e60af8182a0ef013c1dd4f07809605326dec46b08fa3c1a6d5d0771b5600bc0198e1e9b5741dc6de80391b5541de0188037007a36b283ac21b0721) (ReplayFast.packedGroup 6 0x477e0cb9142a3b3082c39480bf23bd443641591d88f17082c3be878b2219484684780fc8f1f1e3c07e520f80860342906c05d04b51f4e3e981b4a417011404c52099016208a903c12905a548160b584a4a407058425250b78e5642da26dc3ab0752136a407c01b02891e063c0880ea40343cc07f4b3f8d6e1ad459f47d38f161f4a8cbc18b0d6e465c0db51ff82c221da8fec7750fdd47ee2d991f98eae1fa2856c04f2159473e1c291cea3ef0114416802aa3eb01241da51f38b4a0f628f8c15f030147be0cc850f03b947b615b860ea3d7011c8f4c587212946ee8dd8428a3cf456c87e51e5872606dc8f1c78b0fc1478606f80fca3bf17dc8df51dd8326065401551db86260b5a3c7d08d0f1d47664238634a3af1d3429d4761832e3a1a35cc1910d721d828eac68d0e45474e1f991d18c3610a28e7c6c5069647363328722a397186c14d4e7b844239ea8e4c0512129471e2d991c58eae1e6a8e1c03b01914706364834c8def1afc28686f6a37f037430c9074a37b07ec743518b86c6462a8ddd0f301f946e606e80fc8a070d8c28151b78bc60a32854c52f215146d6396839323671b7c8d8c8450fb546be0a18141005546b610d9152a357013c1da519b83d2466a8d4c7a30fdd44de89b911b0eed469e35c83f309954696070842a8a0708342819152a3471b2c27051a18a9e0b5a8cfc0dd2335467602580d2a3370e4c8ad80fca333440431a51978dbe46563c6886ca3270b3c18b519183e608040bf518f82be0c7285bd0b70a69443688681b6a31b16141d9518b8e5a0e4a8c4c19909bd461e30b8428a30b16a41ec51838d6a132a8c0d0e70c0145fe0d186cb09bd45f6106917b8e6e0e4a8adc77d0fc1456639c8392a2a71ce41c990ffa1fe14d2894c84d0c6d448605680d8a23306dc88c8534a2131afc26f51018fc6214a40dc535104a21423bfc77f103543ce4048776a1cb186c14e50d38402061285bc6df108a2082416c06500ce081a0f6c1ed105941d607e86351d171dfc42948778792129243ac0df01fd21ce09a866b05b109ee1c2827a8d6315e435848718752454a3d9c2390f6521be1ce90d28ec3139c3b04865806643ca431d16922b1132629284c890bb15cc872485b86f64402417c41b105d215e11f915a90ab0e04745484f873a448241bc5db2251209e2929108903b0e7c41b424d846a0932084c0430211206612090b6858f08ec1634247846a091a1cac37b07290a6e1c0829a84ff08e413f428384720a0a140c239050110061d084008ec7085c3b145358a4614d21dfc39f077d0f161cf83c486230dfc188425b846e096a12cc23704b10a761c0829c87fb0e841fe4249846a0922127c235049d0b3611d82cc859308ec16447e586f641d21c8c37b07210e3e1bd838e871b0dec1c643af873a0eba1e0c39f07810f0e1cf83c2878f0e7c1e344cb8a4a132a214c5290851131e29284c68f031f943c047e38fca1f8a3bfc7e50efd07b641381ec8f17209c3c5480d904e20323ebc82710311df6413877c801b1f5c00647a38fae1e8a3bac7d70ee91db63eb876c8f871f5c3e1475b903a1d6a40ac81d10291dce40e8772909b213c426480b909e202a3dcc84f0f711f2642d87c882472194091484590ca218a403c865100d1f1e43287c6905721c4415475f90e21d7a40bc871102d202643888088fa321c43e847cb90e21f2a419c84510a9204e42288128fab21143ea47cf908a1f3a3ffc8570ffd1dc642b87708f2f21743cb475190ba1d42382c8730e0920c643b8704905b21d4382482b90de1c122a4c82d0a911e5e41585488f2b20cc2a44793906215220f6c79503d91e3e3c981ec8f031e5c0f6475f8f1e07b2091c781024500363af800c8eb71d6c00647558eaa00323a8c751001945e602990a2867b0df419e442b8a5210aa1fdc3a107f50ffe1d083fe87f30e841fc4dbd890a36f22d3c2410b4d42b61d290ac829f14b40a7515f870a457a1dcc3a5077144fe1c1913ea29714ac8a55077874a41da1ddc3a5077541162979044a2870e148a15149875645228bbc219226943f639c90fc8fdb176c3f6511f8752447a892c66b224944161d49104a2eb15dc87050c184864302887c3a9221d43de1cf90f6a187013c86143b7874a0eda85dc3a5217542e61c290b885530e2415444378a6210da145c24105150a3e120828e851b090414644d98a5a13621d9c3a50765103e1d4840e88130ea420444078752101a4eac24313a90c661c38318863b0e1c18e431f870e0c7a22fc3ab08bd0d3e1c2834e86930e141a44347870a0d1a132c23f04c90a46120829085a7090c16942d784860b5a233c3ab08cd11861d5846087b30e9c1ec44a78a5e129a252c52f0949128e29784a2862f0e1c18b431b870e0c6a16dc24305b50b5612182d485b3090c16c429384820a4a1edc3a707b50f5e1d383d687a70e9c1e943d5874e0f52205c3a9081510361d4840c88cb0eac232449f8a5e127a250c52f09410e6e1c1839a8a7714ac29d44e18a5a138226ec52d09b9136e29684da89bf14b426f50838752420a075c3a701d5451e1d591469cef090473b50bf8a5e42fa0f0c24303c1433e1c390cea2e7013c84d517183aa05223c8c79103d91f3642d87cc8b4f0a84057828e8b3f169c2cf86a8a2df08a40c2516d8c0a181c2b3414f8342053a8b5c06900ea)) (q (ReplayFast.packedGroup 6 0x2ea2947d1c704d62e928e3d28b238e34946378bef1ab94a0e3ae83ae97df01049458389070641f43d0879b0ed61ebc3ab884f08422fbc947862b25054a3e1c383890b6216dc2c6826500b212e404151c7999231a46428cb9238e31ca65cc0350b22017c20983af0fce1fbc3f487530eda32e28e3c0350b22017c1cf823b19be31642eb8d8910721e4c2d986530cc231dc8e383af0fce1fbc3a9876d078a12cc04151c7870e0e2420e842118fa2f6c6d2c4cd015a1194206801b0aaa09926c4c0350b22017c3fb876b078a12b4041481d806a1e843d7884f0842104c40e4cc98b22017c0198cc920f935263d1907c903b164402f87990f421e6c3a9876b0eae207404180810b62084406f862d2375337e1c28389052717b405b829299931e643d0879b0ea61dac65cc757078a020c655c4b30b650eee50f928b070a0e1c1c483bb0a9615a42a6854f0b1216042c2826500b2006400d806905260b6c6a48cab1ac6367c6788c891b4a33241cf8591047600cc2eb907d0f321d4c3cb83c50cc2124489e8d8899570e141c382db07120a4c65c8cdd18ba33a46558ceb073e164411a80330bae41f43cc87530f2e0f1432a8cde99730e141c382db04061c7411d8657094a44f49478cb908da353a65cc69b070a0e241498591197216cc62c91c710694a3e2368d7ca48300cc176824ca38f16441cf87530f2e20742ed85d7084e102c6b94d4997a22f345da8bc9174a2ea45d585d7073e164411a865705da1e5c3cc824899c747142d84cbb8bae1e5a65cc5910b6620ec3d18033227609340bb82ed199d30e600990a29867155420543bb8776287a610c571238e093260cc85f01052f5642f907c97431fcc3aa494192820ca44a143bf884e03cc315844e87774a2c1018385070e1c741c483bb21460ecc0078011002600b40298049009e09942aa85570b1a16fc1498c390816109c252913d077e2f542378bf6877f1c7410184a5227a0e141c382db18660e7c1df8c491742303c60c8c21187e15c402f8235013e0484946907c877f0e7c89e8385070e0b6c65d809f19722eac5d282eb077d32ee89e846f19750efe1cf809f048e32e43cc8bbd0ea6124c1df4c33986611bc6a74c39870a0e1c16d82030e3a4a3c61c83a1014235246718cb91ab232d46378cdd0ae208e42ed907d094a1e6489e87970cc2353a671c3a1070a0e1c16d82030e3a2e945d48bc9175608d42ed8571094a41f489e879919c62ef26a4c3a1070a0e1c16d82030e3a31246078c19184215c411a85db094a41f489e8799187e338e33087969973017c1c2838705b632e462c8c5d047204743a881730eca020a65cc05f070a0e1c16d823519721d4c3a883c5023e047466fc491227a338a65cc799248241f4175857119d130e661c8d4919722ee46398cdf073e08e404f805f05d604749469240a51f2ffc5ea8bef17c22fcc5cd8bdb17be0e7c11d82eb023a017c052824d251b1d6c3d0528b870e0e24944c5a900ea0992943d2870d461a7c6cf52879a0a1a6c68552858b921a9a882c5e122094a0e08982b8a503478c0da527f82ee020a93ec64f089549ee2c09178a4f302843d08773019149de21685fea4eb16441df5273899a4412938c06b07b149be05285db07fd49b605080c8a4d71914307483387d20ee233ec79f106619f2934c3e70765499e2c083b2a36f0e141c38ca5826a19ac16d4ca18bc2182264ac1cd0bf5324e001800505061efc1664c918c9e0ae2647c3850712498262bc385071246da60ac1d106e1287e50f8c1518ae080c38781f5070e1c741c1827304e205f464986a9136d2bf62c3825095e30d545314a1f982a315c0288a1f23d2328250fcc8f194a0e1c1c2920719221c5c38783830be2499c64a86f305d21b4c57e8a1f06aa2bc2933cc8f070a0e0c1b84c8f870e0e149038c91182a315c02887170e1e0e241c190950a9a161c1468ca1191e499c0ea86f106e5499e2f88ca50e2e0e143878c950de60ba4369833b15e1494e04f80c8982b3054648925305da3292932c1d31e0d498e1c2838306e54986055828aa4bf1a6c539525d8b22017c1e2525b812e061292cc5911ce5495e1c48383057149562ce83d8a4a7324c387871d194a1aac34f8a72a4a309dc357524f8256052a926c9b724971c3c38e86aea493045404c4c9b8e1e1c743554c15870a0e1c0f092071936305423d8ca487d70fac2c083b8a48f186431a524586fa1adc4154b3396662bcc1ab8aee96670d6c1b08b32a4871f2c3ec51cd8cd2473236fc6b70dbd490601e8246836f02fc10581b6a47f08a40b0853b0e12129291ec0e123a148ee0b0817ea47300cc2bd82f9246f020c42f824ea46b068c36584dc81cb1d1435540e381c6039401552338e8a48b2918d15b072948be0c586b7067948b6111853aa45708648f051978a16465a914c7a30f29465e1ae9196a44f185c31a4789909a1e2287dc0ab048243ea893d1271595489619581530d020c4282fd05f1ffa1a7c839505f8d361a8c8005033896a27aa253c16b094d04ce4e4882f2066108482f412f826604bc10352238bee2b52910c9b10bee26b290fc3e923e9487610983610e5a0cb41c8521b870a065c10351db832e0d32815d02b23b5486612e82a8a42f481c738521580a6052a909c0ab242547ee8fd83aea427178c147476186da1d828acc21b22b1) (ReplayFast.packedGroup 6 0x75c3794cb98a5e14c498b4b0f8a9632e250bcb11142e13ac587531780d60f7c1ea53158b0a45e2989c52b03ee07fc296851725d60762233c52f0a5a14c4204840700421574233440f8a5a14c405b85ed081d4c46295852d0a2d14663678518a61f14ac2968514a61b0f74852530b8a5a14c420484070022153485153098a5e14b497a5307867e0dc2982c1290295472e07091caa607074c06b53018fbe0e52894c737071d1f7e89487dea5ff46c436e52fda5fa11ac97c8bf8a5fb12145ec52fb89662c5a97cc52f0a5a4bde0958460a5eb0eac89252f383aa1462978c58723914bbe296853125db178420352eb8a5614b43778514a3cb1cfc289922ca337142c05f820b0e520d8c8cd91e4a5d31b2c0d1834ca30b01d48c252e78e861aba972d1f90b614b8e2b78d6ea5c3018c12c52df8b3a0f5a868c77321a14b7619f8e7698e7178c63952db8d7e136296cc5e30c1931ce63985b0a5af15c483e52d58c961832969c5e108154afe2f6840c8763013c024805500a600b400885850762160423792be877f175420d83fd077e4b46050841b01894afe95f92d108da3722968c54d0ad24b44969846d1d5a3c14205907d084e1e643a992cb085a3bf2969d2d308da3c4a969d2d308da3ab2969c41b0baa028483e87990f421e743f88773039a0ff406283bf877e17f2968c46d1c5d4b3e19c82daa59b164c02e825887fb02842ea83fca5971644964c05f07854b1e2eb8afaa58b1b0437952c38b264832960c5910b650ff620d83fca57f11bc2368f10a14310841d744a78d2a129a649c54d0a9610b41eb801908151d6605085d5083642841fe4541807200cc6d942c78eb21504124879921621ef416347598592324c3ac879f048d4af62669148858f0b24163854700160a0a95cc57d0082093a95bd2b725714aee2bd8657049e0b2c3de8798a57330b42438d42a56f12142418c52a56b08348f252b38226035a958c64522054abe3d192ad8afa010483e52ab8826175430052a982e6020a953c00b059931de1858a60981f0d5c53247c398d21f0c2428c0e8f8731a45ed804b08d631dc095814d08fa074c63e4795859a1f0c3ca52a58e660e52951c4cd08114a861c38a60a53f04ac932529d8a9e425294dc7a504b130fe873928b090a30fa94cc01901a94a5e00992938042034a61fd1b7252630fa94ac02100260352949c47718a5353e2bf8d4ea52301740b8807ca51f0c0c6a1528b870a0e1c90342bf8a9e0afa83ac5f720e94a1e034825304f1498e32785d0a4b30174041523984a648de03c8278a38f004c00d9248a353004c010811301a5439e8db8d31070a0e1c9038d4308f630b26d2c11324ad36262eb885c9b07439c2fe4d7d8bfa35244214d6f8d4616ca6b1c03320f9337e2eb85d51982337c6b74bf3906a16c25efcbdf19be2fca6aec5910b6135660bb9238943f0c9c4a84069943e09b40344b1f963e0cac5a44c5d98ba46dc63b4d2b813e02846578cdf1a55353e32185d080d3287c13380688f271fdc3c94d25806a1fbc3f4876d0eae020c1958e7299bb1a644db4ccf8ba6183265cc5550c210eee3b58bb480d30eec0348cb5996a15c42b78c68996b34ec2be8c8080d30eec0348a1e991315543044c738c5618325f7c54b0aaa18325e1c385070e04a416d4baf8bc2443a15fc55d0c2101a603482bf175d2ed602f8082975f1c3c38e86a917374a1c53946b18d3a29ca2f9c03d02e248da15fcd590be60afc6a145f39ab217cc62e8c8905d2319493186ef091231f22f9c5f30d620b7c685481d801e006c0a546b19ab233c2034cb9b00d2356415f86b119020bb467446b19ab24a2c2f98c6f190a317432b8bc28be7356417682f9199d0afe63482ed19b101a65cd928b00d2349469d8c690b2209ac5d78033049e1e6c3ab85b30d3a33e2034cb9b25161ac432b881d0be631bc6ae8bef2516357415f8069176a175c66f8cb48be720742f98c850082341c127869d0f361d5c92c45f3903a195c2f98bc384d62e942c8823b073a32e46398cdf18b2175c6c48792903b32046cd826b17922f0c5ff842122ea46a442746b197361ac467491b708ee35f2358d28b0d6233748db84771a9d1ac640e91b70d6211dc6c146b1a36e17cc23b8c768be7010411a8591073a093c35887a10f361ebc3ab83af24b216c433685f30f2d2e6e5cd8d631b3d363e02f8171010520769458cd919ba31746758041103a09326b1d28b1ac6350c6ac8c5d19d6010483e881d903a09ac5d54d59870a0e1c1c482d505a6155c00d826497372e6c69d8c811b3601041358bc917862ffc210875d109d2f0e0208bc31ade104c42787ef0f46093c16f8d0497874a2c6ac805f00820e1c1c48d8f20fa003c3cc82650ea62f0a6c7c0ad2516356402f804120fa34143d0876b0f5e0204041884f01e605c420e80d31892074c6c74bc38aaa1634887842707852ea604f80c49737471c9478b9b04d62eba5cdcb9b04d62f325cdc2bf176a337c5cd85d717512e6e15f8bb500d2194c3308b9a976b09ac5dc4b9b80820e1c1c4826b177a41f43d087af075e10742108bc31b4a2e6a034c041073a01a411d8bb4857f01041ce80690476104c2ea9291057e2ed66a4879480d34a2c1c383890b1a1644132806917694a462098b1d8082093c3d087af075d0afe1c2838705820afc58e4ba984d6))) (q (q (ReplayFast.packedGroup 6 0x1c540ff81d106f20ddc159919d0c060084238c2d7069d116e386871b0d523134295845b08e24be4239930d09ca2e5a239c4c108e64c6c6bc447183ee1c341cd852d172a2d5c97c930d08e211cc6874471840a1c6c2968329165e099c18e445b8a5607dc0ff852d181a2f940ee869d172e2e542758a4886fb311c1348c5118aa1b4438a870d0de20df42728c55189a1c3438d852d18521aa434e8b9486fb3154626870d0a561c6c61486a90d3a2e5a134c06125e22bf45ec40c38c96183a030c0c325de030c626845b00c209a42078c1d0ad64c2c618803b084214641d7426980c2030c6238c5509124c2c618406188b601840618c4d04d20df463f8471261631b2238d2f908e231ea1bec40f18b6175c2b5930b101631b2134cc4d08b615ac061840f0a5a14c4985865d25f21f041be8cb3098a34d411c85d7074615243f98409080e00642aa912d1a52124c1e290f700be325c1348bb286fb030c97c840f06fa11ac65e437d989a116c2b5803b0842030c985865d075e1fac0e687ef0eea1f9c858839d0f82138c38685210e3614b411c809f0bae16b496380c510de494c2fe87970d4e0df419c8b3f03160d74105862d0c5e163c0da878d10611f062a387c10ad6202e01d842110de1b3c98747c1a5f22b2469a45198bae027c210803b0a311c168fc8e728cbb4c2c207865d197e32cc97c8471197919769858c4d25f219746a38c4d26164be432e8d9908e2363232ec65d091211dc6bd465d8bae08e42b58d35098a34e41d184230da2195487145ad8bae08e42b5839d075e1f9c3f58797039a16b42fe445b818631440308c870a5a14c4203854d239101860618c4d0f820184628865d08b64be46c3465d8a5e14c42c98591199d116e2968531046a15c432e845b0ba6101a32ec0390ae2433232cc0210289116e1d187970caa36a2030c841018631345be8b870a6214bc1f88b992646310c22d8c1701d630dc04f80390a420e8c2eb8571046a41f43cc879b21621d4c3cb87570502197432c85b10c5a18bc38287b910160a7491e80610785116e1d185d7013e00e42b882350a5e1484296853120fa1e643cd90b10f2e1d5c140865d0cb216c414b82990c5e1c1440591d11572116c55b486580ba21925c3c46701852df642080c3007231342b8852d0a62119c2048407003215542a6912d16fa41f42eb852b0a621e843ce8773039a2ea499285fc96fb10848bc80390ae208d469484c51a6a0e7c86685d70f2e2b2632a8d469083030c3e0840f198e31342b882350a5a14c42338409080e32f400c85d30aaa0e8c8968cb70b2221043cc87970caa3332420c03916f91f0697780c28ebb04a40a245198a5614b428c423b8fe20ff2061cb870a5a030c295875d04762b2420d87c101421754626856b174e1b3c30088410ee6032464cc1a70a2d2e9e9878b8696fb15ac83e4ac99af24be42368d688a331fbc3f58775039a032430081a70a311f0601c802f00761f04636921f174d1f063e08b7c847708ec0178039179e09c4643423b99322f3c6708d7501420e846268ac90fce1fbc3b687a325ae321c0289313023204a43a8823b19d92b2664c8bcf1aea313467080a10742081438d8ac90f4a3524643805104ce342418e8ca3046e4b0c3a8830b023233b494e82d69a93338405083a1046a15c43a8907d02321e843b5931300a647f46a04ac98f323524670805104ce34246518237264e0464094875b19da1ea456453278eca4c4e670814b02de020a6a4d2d7190d32661388c99190d3386297853100be0174667cd6101d6328a64ccd09189a1c3438d8da90d521a7463ac2f914e52b2618592c28ebb030c98a8c4d0eba31d4564856f0ada351a63ac03b005e31b45bec27117652b26061875d15924c546268b7d0fce35241ce9313082a32646bc8c7519c2195c2c3823b0c96333c3cb53138e1a14ac297871b155a2abc35484af15654c366c6869d19fd43862f1829096fb1d7498a92f916fa35269788c6c8ebb4be43ae48578ae235223aec039189a15c498a88570eba351a42bc039189a15c442b875d8eba2df242bcc4d0ae208d456493151a5e34d42628cdb0742048433082ed21c21e643de8797059a0b2c2e985db067232cc42b8c97061633f2564d309262a2b249788c6d191a11dc63d4ac9a62a31342b8803920fa1e843d793090e1a1c6c3548ac916fb47f45be8d68959314bc2968d471a6a33f434e8ac8a3fb10541d74b7d88ee35e22fcd1fd075d030e5c38c3d16fa30c401d8c4d0ade10541d787eb039a1fbc3ba80a1017614ac29685310a2e145498981a70d9e314406185d5264a17e25bec0bb16fa106c9898c5096fb08140fb8a9b07d205fc626870d0a5614bc38d8c550d4e1a6c5be4d678b1201549864b879ace2e1c62353238a5e14c42c98591182e03ac61b4b8788fe315251cca3909d62e1a6b3d32325f211a423f8d8c993314bc29885930b2232640758d4c8f031e0421441ad883e00ec0d680f70185131629785310b26164464b80eb1a5107b626284c303d932a62978531195203ac6b3532581e618ac2285323a5f235ec2368d98a643327c0758d56a63f00e483e50e18ae2438298ec12905b14c6e2968531223d4c6603185970785368e089844c9b03113415b844a989b368c6c08487189936066d192f908da360298bc7150e1a14ac29685150a2e) (ReplayFast.packedGroup 6 0x33b41e983d72476006c5e081c10299490e2529243093d4c36057828ea5fb2ddc33b8b0aa5f72e3433b8b12a5d71ad40c691958dba46540da52e58cf629ca970d2e125c70ccc197899aa5c3267c1988a64a57714448c452ab817e2802550cca915410c7e0b5831e943b04e409d8a1ca53b1c2c38c86a6a53704e409d89f8a2c3458429a529380be49742d68080a50745dc864524382ca1192917c7670ea9482600783d6a1ff137c26c819d22791f9639c90ff0fc9481628684de86231f3418851fd8b2230828fdd09f02d947e6196832714c147be8408e5f1ca6104c72b51d78346066c23251d38066327402f90f0a3a305ac18e51b9a5361e628d3c01b013132ae65590f6a11f01049414c95992a1e7207cd08f01f143262cb92e09eb7418474d84152091078e01c90d11751000e01c90d1000506ee86483fe837306e40f181ba9c7f00f483e41c38152070a5accf551c7e10547ad49e193c212dc5ac51a183460d3a8cfc05d1b55448e3998213224540ce25b903294ef29dc53f8321152d070e0e180d0a317104c4274e39809638e28bbc7a90fee43da8a9c41b085144b6219807507ad347e0088d1ea24b2a9c1998a8ca24748949218390a20b0d041484a77864a0cbc53b506594ea17dc534502b83ae035a7a7d09f0289399e74b80809c73074494981448197097418e40c784ba463a001c0cb0006031a6d5c0351b550f961f2806b25bd36ae0408da9a246213a318c84d0c61363e33a832f1fa92a2e6c7836106a62a2a6c7ca8106b62a626bcce670826398a6a9cd531e9e106c71b4d538842104c71c4d49882a39ba69ac0ab01a934a65428357151d347e00c80989a2f19ec33b8ad49a13413483284151d3d340e09682d699db01ac1eb4ce1a5ca0eba667c0b3051d01f6019807c999b15bc8fd486f8aea21ba663c03b214132f617692ba8be70bdc2f94cbb80e240aa5eec217233d27ce2cc8bdc93e327c44f94b9984322e6258ac03d162932de2c992e2996715d49554ca981c2474a0c8c191234d328e10b91b8993f08648a944c989e2132262dc57d18b5327601992d68a8301042a04c9786ba48ba63dc20d231531ce11191ee98db08a488a4837847220da3f2c7390fc911ce09b847298b701041d74c5184860904621c37306f2065c1a74c3d8ade213a61cc09f0bae0a0261bc4cd081930c60288c2b83aa0532612d09f0299307634a9204982f16642cd8722861f1a04187442b8a6a482421541118042004c08881cf01a530360cc84dc97f301cc1ea4be583f207c40ed4bdd8bba15fc2b34bd98b420f5a5e0c7210e3214bc0b484a5176701bc10342598b260962163c0691a0a3304674833b06160b1a03ecbd500f922968e682d89147228c4528566972304ec4ca49f593ea04f409c89b893eb261c09d8a1293e727cc4fa89f3095a2e425d3c2bd06092e6606e921122ed216e39c885a972f037c30b842a972b08bc8eb4b8f8e761a9a5c3c22107352df6230854f18710fd63a9879707ea4b2a165c657059513ae2758b7a96af12dc2568b6a967f2dbc2548b74966307448a74b2f8cc20df258ac2f7049d1e363c68485090e351a3c6c78d166216242a79147162a161498b921f165d2cc6419878d0a5e14b442b9077165e30e42304b2f965e11bc5e04b2f826e36ac597846f18f52cbe02f87c10ae205cc5da913b0eca1d4c25583c4962b2c546cc847b1af52c5624684751b192b263fb87a0956f00c46c7485780aa429a3c6c8570b560fdc97c878d08da32a242bc4871951210642b883a903307448ce480b83a205223e0c5910b2632a42c885930b5611b4243878d0f2b4be41fb478d8a5e14c464e80eb1aa51b56025814a8cbb02ac14746038bc62062290c5190a4116b63b687f88b1f163c97d89c48b1f12bc25d89c08a434bf45f645198a5614c432584c488b7161485d43f798aa01845ec851918a23134134858f18620fdc2a78477228e310a1fbcc130082315422d852d220a30f41d08571046a4c8c29785ad075e104423b8c4718864bac1d5912508c230ac612811905fe0fdc2a487950eae0cec29043f78a5a14c41fb83f5162916b62969105187a0e842b8823526461f9c3f487970eae176c290c5211839163e0308bd90a3242b462845218ae24c8c63942b18562035228cc06117b214641348c13046a148462a845b189a4c8c2b883a10a921d5c0308bd9022631341348c130ae24c8c295853108a21a6c31585ae8a4317542eb8c3d081e307228cd31b18791316089845088b714bc29686550cae310c97a8c2484d33134239845b04d21c3438d86a918aa30a434e852b0a5a14c488f8c3d15fa13140eb8516898b314462a87150e1a14b42988c2b0de61b4c5c78b9507e62e32239c26908b6074c988445b80c22f6460692f908da2fe21bec2390ad632ea134c7150e1a09a4378837d04d2018422d847317fa301c3688c0c88e7081438d8267063a1c340fb91c90a9e13140288472898b0e6c2628da91b321b5c69144c58a321b4436a8c07098a347a28ccbfd1b2a1b4c68b84c583a20de222dc37d04d20184626870d0e361aa422d8d991a061a741338d03040a1c6c18e8c9f16620c2c67384c1825246848e4445b8e1a1c6c02886a9189a081422d91c90ad2153c2c4826704e20c742398c07181a2fb45ee8b9f083a164c02e884f17ca1a746928b3088e7)) (q (ReplayFast.packedGroup 6 0x4432c53e3856e035a5dbd275176d2e8e2438ba2988b121c62247fb80760fec3fd83ae8bb718f439144018a52149405285db08014f863a193df8d121a9a9eec3df07694f6e3d191de8eb31d6433d9174a7b302b406a43fb8a5214941fd53d783a646729eac0ad00554f4e29485250baa0fe293ac5290a4e49d21fdc0a107f54f46095802aa79f017c1e0418f84ee3682051d0b101460a0c0c78750a1eb1a8c2db4089811243d29e6c5d507fd4f2e3cc8c9ca7931fe4906c7a3193934962c9805d0fce34943d2920c84eb09d42c191c9030517ee36985730bf54e0e07093828fcb086c3f253c7870e1a2c39152bf816e4afa9e1c075278516e62e085b90acd4f1600a802301a941ee83d82649d4f3a9c18182ed1d7d4f0e2d483d6a78319d455353bf8d221292753cea705de3c8a941c49325054bf697292fc91eb4b9449c867711e94b9633992e4a77b199c3318722a777107c61e53b98d820d3a872c0e121c94ede2bf85d0a76b1a1c3428566a7671cdc3b18e8b220d45b63a1916d0d0a1aa22e1c2170b8548c634580e48b8748c407f45bb8b76170a9d8c711171d10162028436a75f09dc35645c38b8644429d6c73b0de14eae37781da810f1a242524085810e000404253a98b0242929d3c3d302ce4e962d28722967b2ccc59e53a3903e076a9d0c58521494e7e2c490a4a73b1d1429d539b828605041c480e7040e06548d75399847e0aa29cbce7705514e5603783d49697085c1c94b3d96960d4c59e47b58c3218d43da829ca707186c91e9383053913be277845920d11e0e91880fc82fb057c0be413f807a093c3c1813ea67b156c99e539394ce2a341b08aa8a723185c9b84c898a963222607ca63181e29d29c7c05307694e362f48406a717177c305538984d605f29c3c5c50b7a44429c2d1cb247a4e0e40687baa3331cdc8cc838ea7034a34123536f83d210a259ac11f023a3ea2513ca2716694a460189290998f15d46634cbb825a32ea9b5c63b26dd4d962be936aa6b3074c9b252058be24d6231cc6bf2409166631c8598a34b186c8d252bb806609328efc577263d474635f92ba97b31a548e84b6b86da477a0f6c52503d91e06294878095db29245764b3f96d62cfa5c0c43317b128e651c8b8096d712d45b549a7895212dc4d3537f924e1164497537d8bca101a542ca8f150a280a9bdc06b17b145a61e48c1c90c7218c8b4848508d63c2a9bcc58507712c762be8b1ca6ef0054851481b8e6a206c31a5101a2024d7a9bac85b154521be210886ea6e716842198628a6e345ec880d1011685053e0a792d2a6df161499a4f5d88d63d729b6cecf1dba11dc76a536b8aea15bc7b153698ae215dc2be9048a6cf4d9c24784791fe94d9e7f1847b1fb54d96025935096d712ac5b5407d80ba01f25a0cb4116c543c602e803321e2093a9b1cb25030941ae835904d08da40fa835c46b090641aa09ac66b02694d862be81e2a6b315d40c3517d93ca12e45b14a25944a2a323efc7370fbe45f2512ca0106aa2a0a4c2c98514494d0e55984bb13454496109833326bd27864f084b926b12a161aa8a8496df04bc2304985866626124f3c9e7097212b45b75033a24a26824f4d033268627a29afc73707294d7620a935b8afa423a9acc4b513bd30862c98c2096871cdc31a4b4189762792524c3a7074a0fba513ca4906ae0d8c5134a4996820d545234a25944a0c9c4ca4a2994920d5c1b18a28949329241aa8b42a2331c649ac50378e1614ec286830e939307e410080b916490c3e2f2842f080d079e18781e7067920be10c911882672724099882f0846107c81b5119817e140488c497580c6096a4b7c1f10a7525b67e58fd308263f3207cc0f90a6904d609a846492cf1434378494792ce251c4ba83311285251e196832f128d259e5398967066624fa4a0c04301311cae395894106660cac4b6472b92ea251c193896e88571cac21553598866480a5eacbd501054d0e25c9342a6af47141244985930e0ca44c253559ffa39742108fdea6a71ccc1c84b35945a2cd41ae8b5aa6a304ac0a3534f882a3bda85bc5f7216d2e4609e8b90a69b15dc2f949e793ce12ac4f541678b420f4a03bc22d0a75007600e8019001e09840b38076a6970b9c7cf4f939faa3b341778f928f8f1f1c3ed4aed95da16841f745998afe1662390c7210e261c7c3858c170b32153431453498aea36aa6c7c3611b1d23ee2f2840a91e323ec45a835f11e102a605480a7040d4d1e007801101e14d1603783d697831c2c38c92030a7616845e05343896e2dd206cc04b0cb203629a0c4b713414cfe40687e0a25b1684896533d803a0f5a904c09302be43d25e0d20917814cee974851694af037452b53398aae15743145337865a29ca578d33715e227e299bc35f06a627f2667c349199e0d2a8cac50923294c3e98789af096e2b32359c18b06b21aca64bc5dd0c151f4e2848c9706ba062c3e945998b32174299ac5dd0c194cce01990f119394066506836315a5352680c8d4920194cc61b289fea65f2a7c2558aa6a65b2a9c995c4b9134133b69018ced18d94ca60258146a64f1c2c38c9312a64b058404990f4a6472a341938a78a6370eac1d3849ea62f090c1d5866b0acd4c4e2e786ae91d3239c474856691c723844718566a623140429a529ba536266c09e8980a61f12e425a89aa9783) (ReplayFast.packedGroup 6 0x3ebc213842d0ae619547d2859700c615262a484930fe60f1a6f2c5f11bc5308e211842101ee3eac28b81d50a2a17c439d8c231bc71c443794c23884203dc20d8fa708463eac66d8255061e145439d83a90e4617a42068023270d307e9de92bc8f23108407b826d1f59115e268938c82af0454091c64f089d03de091938f2402048c07b92671d9103de091841b0846488c20d92010246426c02a8ec1271e3a8407b8f271d89048e760920108360f9c1f481231d863ee46f191790b123eec792869b0f95048e1f483e7240237947648dbf01ee3b142368eca81ef3b0402f802f2402108c7638c23183e0e7c22b84cd10ae4afc7508eb5046a027c2eb91d327964f243a880f701ea028c92e815702461e426f2c3e907ce3b041de841b0846014c6f28fc51bce3f0c2368fbd0256215c851854f25f5379602983e722f2153c2c492bd1bca3efc2368fc69bcb0fa47608de508da3cac6f48f27a7924ff26f2cf271bca1f2c34d8fc09d83480420d8423214a0f747608fb51f6245e42a78fb708da4af47d950a5a13630cc9c78ec0a1374e3c7614c33992610b4852800f002230cc1eb4fbfa1363efa984c42d07ad480620d84232402004c01090a30a9a4c242438fbb186e3f12984c48708de3f0297dd13d09224bec92d93091e514bee97d8f24a403480420d8423090e11bc7e08fc524b63eea97dd2fb1f614c267da92fba79249721ddc3bb0f41480690088570836108c2ae854f21460ecc008848708de0f747dd83e7081a4bec7e184cd1f7d4bee2ae840b081a109c97d84cd1f894bee7938fb327924b2a947c4272595480690f9200a4b713342325223876647d41da854d1bce378c00883b1186e3792900c4871bd147ee17682ff06063af28ead1d505d60bf47d151d59dda0b9476551b98452057c92d50e78d16463a847c4fd10b541d610580bf237d3a4e1b286750dc51eae30087ab0fd936663a393ee9b2b02b48764d838b0249a26bdc38503ea07f41c1837127560dca6b6c11908c9355e13b81849a8715742324d3b8a5e475269cd1cd05b51ace39490748c13141c35941e58a9e1822080c04527a103ee07d81e5020134c606f9201172d079e1ad81e69a57444c6544d118d161aba67cc4cf08bd339e9b3936c913f4b9497d489d913e22740154ce384d62f624f7cce3266e27ba671c32f066626f266cc571049132fe2f0840c997316f42e28566995f47ec1034c7f8ac2154c3084c69848a3a9c7d782eb1df130b62be85711fbd305623584831d252fa69118ad094ff157c2a8860894c709049cc4a4d8b964b9a18dc68b0635232e04b8182858742c43cc91de84ab29fc6348a6317d234ac01c82c3185a095465c8cd884ab01a41c382eb149a095453042c394fe31a45f480391a56298c0348385070e481c66c8a4d04aa31fc5304255846e0b0c15e825511964e02526c3870712292c15e8a4c97d3298c1c2838317d230fc95b8c8f19b232bc19d8c151a2132e61c38385194a11bc6984a6394fe32e46168c69070a4a3c5314cb994fe31a41c28387240e298c66c8c7f85be33e2623c3850706305253fc06904e634ec8738cd919f20c2c38783870e3a350c354869d14fd2ff62bb8d8323bd2f1e53d8a8f06522aca4a2d09f008a30940a581c121891e3610982171289119e2eb8600881f02b486e40018002119c69c411f8472027c3a8405580aa4e7a000c00110ae31fa000c52b0a620004225811f189a00042078d390a5614c41f48451178e03cc9909332823f047c20791731a71000600085770ae236543228c4c800318ac08f840f1a7200048b98c4c8003103c69c87c10b6220d441d87530f4641f464e8001007a2f1c6238cb925f2355c6bd84930789103e08f857d0f1a103c847852d0a62447c6b6864308263652207c78d0c56103c5e3857d189a1f046718c9c8f1b047c29585310989103e2be8041023e103c62687c120fa1e6c3ab85b10c5614ac298810d08a1103e08f852b0a6204341f69308823f103c5e3852d0a62119c69c811f1ada101c2a68832823f103c5e384671a72047c2b88ce6823f2ff4050840f178e119c69c8cb91aae0e7c01c823520fa1e8465f811f0eb6018c3c68ce787d6313265fc3eb00c1119e6cc848f08ee46e4623440f97fa00e411a852f0a5a4c846cc857b19ce4fec6b6840f197e027c83e879908ce34e41ce875108ee04642308d7a88cf00e483e8799046a14b4298840708ce10242e9854d1af600441d190a50f2e0f9c3e08c4ca7f736642bd8bfd01420e849908039046a14ac298907d26ba1e643d08d390ea21dac08f8061010203cc9fd53218a5e14c402e805f26414ff6249925ca7f7193c1f38452a7f302ac86e53098c9e114a8dcd2f91af52e9e05581d10226467208fc11f023a2e9a673c6570caa2e9e67393091af51f2e2b88c9d238a4b023e2d1b920f9079e33a86b70e4e0af419281e710c21b743e28481174d079e3e587d103cd18ce36d87010c650686344849e833b06840ce53d580864f529fbc16127eb08740bf53f3826a42fa9a9c6dd23624d4a361c6c30ace100c26f53f183461b2c1a553ef844e0e6a436c86d0fc60e4a9f6c68910ed4fae2438c4a833b06740154c4588fe31129f4c48308fe11b469b84cd1a6546ce8d98390a3c7478c1c853e7808a4d429f2c1fb09c1468e0d191a28d871b0c36385668cb3)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9e28781989e4b037c20a8421230e444c9134a498b9e2922764c3a707563b1e0b084a09d8b08a49ce4ec38d124c6a0ccc19909b53b060898025002e035275fc74924591bee07786fa8b9317249f0481b8bee206a6a9c21d24352d666a98b589d6b142451b42e785ce0bfc8ea42e785ce3ab41748ea085cf0b9c1808f2a89ab1c8c26a81aa9d4f1ba437287229bcf10b4969451b8a3604ca6f2c435268d37862d2869524e135ce6cd842117fd1b7e1ab86de9ad7108420a8d72943b107c20a8d6a8c3f187c9bd40f79d4e03da4e3c5dd0bbe1c8a4c9ca1d132604f44e34d6fa6862aba6b6d36926ca3d542b58f5299b71d1c6884cd7843a4e6c0c04c6998d232be76f8c9989063bb2634c485090e403a611c7412589307e7ed846d1fc52fce77c847f1de52d3624284831e252cd62d2868907b528c60e8932891f7028406247d3969e12bc5a647b3807e0eba3c8c56f0b2633823b4cf390d363cf23aac33b254e0a0a382c873219d19361da83b1076516b60b0868909450c7e34a831e89a31c1461e40f798d23d5a051c4cd0269003621080f701463784006876d0f46477c2688f22801b03dc21080a31bc200bc006864d1e46477c3d0876b0eaa3eb41f085ac8eab108407b8f2323be1e6485880a3001a106c7d385ab07de49dc2168f8518720a5413c916b00fe03aa326c0f708423e5441d80f7084209cc1338fad1ed615ac2f6c5931add134601784d08b5b3e947ca854982ee2ed2268c2671ed63e5422ec05d24fd028e006842101ee0f8c1f68fa51f5a15ac2c882711e463e548ef91c51add01fe2d490cf04c9003621080f708463eac20d8fa700fe15ac22e800d0a72028c7d28117089a1154213862b0b5a3784965875317e505d69558954814714e421681170899003607b842108363e9c00680b1016a006412a8cdb08463eac10380a31f4a10b45c0854907ae12742aa840709a21c8c29b86510895028e07b84210bda3dac2d68de108363e9c00680b50162095466d820702a202dc7c2807f19ae028c34d8fae81470e7c02e802f0bae08e42b5913b258205d441a90b10ea6028c61c92cb052e0a643c045ed81ee108403f85ad1bc2106c7d381231f4a099c7918f950d461f2a2d6c07f01ee108420d8fa71f2a1a8c22e856b0b6620ec3d182710c9915262168bf888bb164c2c88f6b02463e92006c0f7084200346f0807f0a923dac02e802f0b2615ac7d7869b0b6620e43b5808302ee3e52006c0f70842108c7d5841b1f4e00346118408801b108407b841b1f4e108c7d5807f0a923dac2d68f85013e164c11b8427085a3e94031845d073e133461b855d22923afc01b85ed0ff235b400645ed878e124422f445d81ee10842a48f6b08363e9c2168fa500c60e7c21384231f5601fc2d68f85013e164c11b8fa904e23c8c01c91df0f321d4c3a8837d08ba0f1a2d6c5ed24ee30dc7d280c11f520a54941454981ee108420d8fa702463e94129807f04ce09ac7918de123be1e843fb8591073e15ac211842101ee3eac20d8fa7005e017c965925d084e4e0c2ff84091f0a133411c809f0f663ea422e875a80ff108407b8fad00fe09b47b541698bd213442064123885a4f0a03fc0f70842106c7d3807f08621524083844e80ff03dc21081231d7e108c7d5841b1f4e01fc7c285ed016e30dc2378fa8818302dc2f6828e80ff108407b8fad0c9e108407b84231f563eb40918ebf006e05a47d2807f084e027c20d8fa70182018c2cb839f046e1d543f983c2818310bc59a84cd04ee2cd408c825519b6030422a853703574ef423240c19bc200dc0798441193203043b7876725223e5203fc0f7084205a47d280630b2e0e7c11b81231d7e00dc66b841b1f4e17fc7c2809f0bae152422780f3022a37840b9807f0eca1da4858875301461d443b88c390786046c0608297053206ac3c0454981ee10843278fac82d303dc2108fad04aa336c2118fab08363e9c21692df003201cc20484d3040e14e493e4123884203dc7d6841b1f4e1e447b5854902d2055c0918fa5085a4b7c00c840882af02c42188408824703dc21084231f56152420d8fa719b6095429b8f6b02d20c3c60f8fa9092614e484f8123016a10243e989450f4d048e211842101ee3eac29c825519b6427c20d8fa70a6e05a41878c1f1f52124c95f8f85013e16b43e9938d11f6069c0ab8de1005e43dc3fc8775018203cc09147d380c6165c21383c70ff21e8c0a580f708420144326416981ee10842118fab0a7214dc20d8fa7099a1344269850d0a1e3ea40b4842d08623e9424985ad029105a621080f719b609547d4813708363e9c2ff834f02d23e94031849311f6080425081571bc200bc87b8b3b14622dc43fc80bf0fa61db4104807e91f73ea466d825502d23e942498c17213e37942d681470cb2279c00788fb278e32ba2d6c25519b605bc8628de1005e43dc2d68bb49bcb127c85486890cb2102c2a6926282d3305c9d392df268a05a4103454981ee10847b584231f56106c7d38549184713347d4846d1f5d19368ef8f228a9308dc21080f708463eac20d8fa7257e3e142eb8c231bca19342258faf084e10b42b98fa50b2e018c2a48fa9257a19562ab854f0ba115267d2839f0caa15226f2c0f70842106c7d392bf1f0a175c2118fab0a2e075428a830f046e095466d8c1f1f520e8c6f28723271a) (ReplayFast.packedGroup 6 0x489c4288853101a1f8c8c383f311be1b8c46788a105562342450c357169522762fb88ea912b03bc3138a628f1f14940c6820b0f1d223615b860c91171afc37a48898a0246b239bc243047a3aec1768ea28dc7068c39b46238c460aa2370c6e30dfa1b82443c34b068e17ac32e48858c2e1aca441c1d3015a4672440c5930ae216ca43ec72d25fe0e3a2dcc0170d8a1b242dc4861890611b481d446988fe11f423490408e6f090c12086cb069d03e61078501017e03e2389c017040203a4076818502020602359c7372601158e10c91be8abf13e442d45598e864a122a8c6191a562d0a277c7130de913863a387430571136e1a8915889b31d1498944c786d22e1a237c28f06990eae01a8da887530dac15c43a7a10e396a1d2c7110de90dfe6848e8d2072106c73e4199a45e020a014d0b32581009640687d707e64dbc8c1401f86ba458a00bc01f002e3b24761887c803f0e9c1d58017094207c41bf931b0e1214ec4444017802e0664014846f06fe007c0128ec5074a0ea449b43a588de0dfc00f80251d8a066445f8029002e3e1449684f107490ea67b583a5829a0e92012c6b30332007c1bf8025002e0ea41d58885098e08a429d914d088a110c21c870701a629fc26c888109562452263c46f110e1aca237c4a90d650e961bf83a5075611666de8ef308de40ea0ccc199003e21841bf9233095213820ccc01f08b212a41bf8199075612ac49a8931229a24e447a84ee88b3007c1bf83a5075622544928903229a110c263892a803f0dfc2b185510abe1564445801f1146249422c9233115d116600f88bb0abe15642a8856311460dfc01483a5002e0eac0a38139089336f477984691de1007e1bf8029002e22cc44684491106051c3a284390a7607bc26d84ad0052007c0128017114e228422c889c916722341bf923308912216255890a88b30ea41d5845907e622142428efe86ff3b041bf48af897224a2455cc1f090611ac7fa48a9843a076444dc1f9030121f625b887c912b12d4494488b8a66158c2a8855f0ab2112425b88a291133b0c7648935097222a2270c4e1120d0dfe1bf88dc910f12ac49a4885874a0e9c1d483ab123d220e256889a9103220c45c891d11022482441c883110a221c44583f30bee2222441c88307e6222444a80bf118217dc4624895874e0ea41d58e7f09263a12441c8bd1266220c497488d8956400a441d1d923363d844774881910247648cd8f6111d921f625a88ae8d6721f449286b31176220c221890291074794495890f074a0eac4938a7f17311ace43e89251206110c49384451106243c359843912351ace10580bf0c2e037c35980fd12561ddc7d4880912460fcc8c3487d8ac615442af8559096e12d4451892910c3240c270c0971491131e4938a7f1732243a253d01f08d6403a224c4a9095a22a21bfd09b112a0dfc47183a507520eac256844923ca3ea444688b7117a12ac22c88b51186111422184391b3221f446088b911a60fcc39b90311e4a3a12224c3a507520eac22488c51e4e24cc48c890d08b2110c53f843912420fcc8188e8508422222224c4ab095a11242538915116e366446988ff088629fc2638f2711e60d8448944c78cf623ca224c44920224054972902c8893138425684e307520eac224888d0a3a36648d188d306ae22ca224c3a507520eac79388ab120a1ad44788449087e116444d89011d0a131c8188d99102e108424188d310c21cb436c48f1915629fc1d283ab17322422455cf27074a0eac221843914fe22ac478892f173317dc83548f1874a0eac1f9891d08b217dc7488415207d22ae1d283a9075622242fb937f1d0a10848184889874e0ea41d5905909264142270c4e11112105445548dd86fe237244ac37f11ba39940d3909b0052005c5cc868311a60d7c0a684ad112a232c478502d874a0ea41d5905b082a410280ac3a5074e11ac2368493205d40461d283ab1ceb305473a846d1cf9400e25688ae9733426c0d388ab0052005c1d58b989ccb0dfc47188dc97332e64235814d1dc9238e2b185510abe156425488e297330e941d5846f090a401a48fd031092640b2455c3a5074e0eac80388978926400a444c3a7075639942498e6890f702fc5cc44e1874e0ea41d59011092640521bfd09b26360e9c1d58ec9094207c41d481f90e221384014801706fe14740a581d8894f00a400f8025002e22721bfc3a70756128410083a926361c6421b81f90e2213840a88ec91d86129c014801f004a005c44488a7112e22bc450837f096a22a444d844323ca1114455888d113a21ec30b818d07e6082c06f878091130e9c1d584a104020ea498d8719086e07e438884e11d923b0c0148017097212dc498891f126a242c8f28445028e230c48a8889027202fc1f98e268dbb1ad439686dc8f1f02fc3c750a58d3e47ba84dc029074a005c1d58c2b10c53f0e34583188f7f0cec16687bf0fd93f060cb83469afb00cc2bb8d7c9203240422683f31e4e24122fec5d5082617f27dfcd2518793ef60e880d09f731a2c5264fb58aea462a427c5750bfa20fc4274da99b52020a7d9c7110e0e1aaa4bac59712e91aa66f186a89f63086407e4fab8432484429a4fa98a1a3e127d3d1fb23a93e96110836f227d3d8615588d29e533d8479482e31e6d3e161d483ab25b53dae28484fb117d3d5609e867b2329)) (q (ReplayFast.packedGroup 6 0x111c2748d7508223502274c41d082e34ba223c04f0a9a42ec2238d348987130c60384191ae9130e211841717e90e062968531223e4c2c1c08d4108462fb21c0c41d083e301a18fc4ff10b50c6e3a388b9063509f632485da84af04a451841eb805249720d1c92d02ca1282068c1a30d964ba41a580c103c2468a011c8c90046090c11f80d1056a07ac119825711320cbc456915d11f1095e1848325063d08ce2e586ac83d70cc4191832d11a5079e27f91ac81a3008c068874b03cd034601182b500460344119843f11c2095c13e86f10d7e23440f588d684fb22ec1b986e311760d4446881eb235a245c274891084af10fc47088bb06a2138c3f288d08467192c01141eb91760d4446f84e70fc9079e383873d1205009e7198e6105da392a011c02703d622ec461839903ce131c1b7855b03d6090c11e823300461cdc17783031e3d08ce2a985610c1607ac261802710a6090c11e8233047e2334467887911d60af413e866f0cf23c7c7258f691f3a095c91491de83cf22ec01381eb03ce0dac1c088ce8ab7090c7cf88cd057a233a0f3c8bb06ee0ce40f34381848608f446682bd11ba3e7c78f833d86063aea186c7290bee491a013c0270aca154c2b0855b117e23a20f5c0270aca090c2a98561047e156c0f58fc311d107ae0f58323119907ae013830d112207ac472430d8aca154c2b0855b11d107ae0f585ab0d5907ae42982950572079c43f81eb11d64ebc45d836f11ba060a0f5c8530c321ca41868847119a0af40f5430d8e52441c42941eb8d6e22ec1a8885322361f4442a833d061a07ac922431f91f20c8447e41e790a621fc45d8351052a0ae447288cf03ce0da41b588b111d6082c0c687290701054634486aa804f009c1928331048608fc466915d1121008e45d8023002a3ef2013c67710fe214c14a8243047a3e7c79e82eb1dba0ae41218027047e00540a8814522ba22ec1a888e5119a22c439782bd0416233c0f388f106d623aa0a8c699048608fc0a8831f22ba224425988da8987090c11e82411f063c641768f8c82a322ec1b7836902a1125688b868924a10ea6280887a81a30344011856108164f143ed40d1875222ec068836f1161034642980d10c5623021d4c87f0752082c42980dd118a03f43bc87871192235c30488ce8753214c06884950c5622ec14a83a911d5125646480d10e520ce445d835110fe082c0f3818d07031ad47aa41e7919e1b8c46f40d181a20ad447240d181a221fc46888e111b2214c45d83510e722f748ac87e10efa1d8c01787d9223620348d6861b247a46948e590e508320e0426181e6870322ec1a891590fc61ce42918853070220c424a90f70fea1ffc272926e8dbf12cc5da41e7a47a46948e590e524de20143fe876d0fe62ed425890f682a323ac0f388cc81a3239436f884511c61584011840b004600540688853070221fc45888d701ba227446f81510f1d211636f82b506f222ea3edc7db18fe235c47589a711911f6e2a993768dbf1584011840b139221fc46b88d911a21b7c8f288ea8dbf214c45d83510e5a2f745a587e10fb620344228ca9247a237c20d84190dc61b7c46749c9a78a22ec2a9801506de31fc46b88eb1192428c4d3c67b06fd261658184a9160d24e64d389ab095a2b0249bc073176524d605f878a92671ca433a832f0db646c48944931843a207c0ec492f9e9a0bbc79040ed81da00aa45bc6b7116d033606680cf0c250ac6055921305624b62496c49f183a1a3416b492b815a013c06a85850bc22232494c04118324ae23c9c1f300ca44521e1c7930785249e35f86f2903713fc40d45b780a6493a2dad17712e914f62db853d0b69249601892a88b4316849d2492384da0aa200bc01719ad040600b81009243005c65c491f802e4f52361c0170d85067600b819c923b005c8ee45bb802e16ea48dc01722d9246600b93b4922b005c9cd4913802e4d8a487c0171391007600b801c921b005c4f940e3802e038a485c017235d242600b90fa8c4b005c3124907802e47da482c017225d23de00b911c8db3005c8884613802e2c922b3c0170c2500ae00b802a89e7005c2b3402589e6185c2fb87290d6a009443586d88b1f163c5394899848608fc44c88f6872b085c1ca486188fe218236fc72d0dbd0b9e1a882e680ff2bf46bd407580ea01fa3fdc4150ff523b611488ec9207314445d49018cce33e247fc571162902260ae80888f1b086c3c648f587ba30ca073c017052a214c07348f3841e4582478c4f725d523be1c5898491db44645e048e7864e448a471c5530ac24b522b1c7350ac5237601380150299054625f8243047e054446e8317119923760a88565004e056446d844308ca10fc99e84a08def1cfc37b48d391fa22fc47b4899a2ba2262463c20f2269231605f88d69187214c460c295057122fe121823f1f8522f601d925283cf079c46448bb9192090c11e8e7083cf239c0f388ce917307c41cd48b783163d5245ac3db07dd22ce113913e90a7231c1568852912b05840434853918e225442982af08a122be9dc8370914f037c2e148a3842e4d7a429c8c711ae0abc42948a1842e4e42429c2ad0ac22254011840b0aa64f14306885311ca22748f2887f1162225405f820b11b2237c30b80df07e646ea44ec553002a1434851813290a7239444e889510fe236447580df0e52) (ReplayFast.packedGroup 6 0x152c3ae47058e0a42fa592c00107b12c8e2a591c8962f168c3ae4b158d2617ba177cf3d1e3e0bbc7514b078e761cda0d1c1e10345122e245844889d32be427489de95ef34ec34884f28a5b14b425b84ad16a52b9e0268d34928708544a141eb8ada1a740f54a7f8d9213ca531c149044e1c8a524ce7d0d3a39e251ac12f227928c634d8e5c93e74d3c78149db9c4a38b42098e26939312142438481208d214e2d083d68d271a4c34784f286830a544298389050a0d0430982068bd317a42f749c78d2e17ba4d3c5e309e5263e37386eb0bdd05ee039817a815f02bc078494b92961a8c34f9028930b08740ec46118c221aec279494b9faa1a6c7e84945901e1fcc308493f8d2e1fca38ace8705b20c5a145c0ab110e0a2a18ac25300d21c5418a880f09e524ee39d86f2926f013c69a492f843a42a2496cfd506063b3248dc9190c81245e21b8450922b161430649118ade3382484c2fb1e99187605480d48c371d0c3608607123217bc30d861d1235241e48e8206920b04a40154903821e040c10348fd91fa24fc09e893a91fb04e409d894a91f7184c86a48f994ee2984532832914e513760ce84dc91d700e486888ea91e32bdc4e0832715cd23ae01c88fa91d317545fe48e5876229ca0ddc5d50375238605a80b10e3d237e38a82d68a7f1b5c29f47ab8bae1eaa46ec3850b7217ba0cdc19f033600aa467c6ab0d0a0b5a0bdc49d23e5034e025817902f602a446780d3037a192246dc0b5081923662bf8ca091af0e1c0af820691a74ba409a48d19f4e24bc75246c788061b1c9f28436919f008c054804b1216034a466c73f0a1a14ea464c6730a121b82462c229118705840c048c181ce0aa245cc29f018122b621680ea80e301c40368206914b0134853489d8ada424a44ccbd908c52246010814a90ff1c8c43dc1bd040d21e669082ed19a5211e360836b0de921165528a9b0bee2aa2418c19f040d000600089368b4300042d0427d800209f2416c0011e9d203e00089c689ab000426a41ab800206aa3fec0011aa51fce0008ea6802f000400b47db800234e23e8c00112891f060008b6e8f2b0004452478f80022452054c00101511d8e00093bc8ebb000483d473780024f1a391c00118491c7e00090c48e37000460b471580024732386c00124351b8e0008908825f000409746798002241a337c001239d1926000882c8b4700042d146418002241230dc0010c81182e00090c68c13000484f45ef80021c8a103c001040d0d56106835523c645922edc21d17ca0602297c513229914b64ef84a913b514ae377860e8a4324643554447800206f47a7400b800224dc1eb40058016001406243f78e8a4f7a1d8cb07095e2c0a1c0c5970f2d0b363cd87571ab909a633082cc800309a41c0800114e60004295852f096a12ac58b43818b9e1c3438d86a684d30004295852f130908162578a7283ef10849ad406180664962000c2051a1e000467a82ff06020fda000c2051a1e09a4631830318520184000871b0e1a0e0466886ab03aa04a40fb426984e60814296852f0702334497a8cff1a1e09a423b8cfc84d308141348d0f07620c0c42b8c62876345e46144269840a343c296852f0702334497a8cff00c2000422386ef04d2318c2c58303076230a423cc129185509a6296852f25ea33fc23d8268888f0814296852f0702334497a8cff088e09a42c4847919f9111e1028d0f00c20004295852d18c60c0c9798c2887ef318c139826887030e0410282ef1a1d0e061028c29040a0e041fb844718c511ce007880e87ef0bb415d92f907ee49ec2358d468703081423983811a1d08161028273040a09a417082fb08e614bc2968cf325ea215c8ab451985ae004c84a42058bb601840008521191a0bd463381d50a3204a4386871b040914c602280970eb914862ed851902520184000870d0e360be41788d2303aa081635581f7840a14ac29781f70a61146628c852119e5176e2ed8c8d05f6304a2edc2f705f231522b2d0b1258d1586022814c8a6327c40a680450309148617c8c5e8a330b8c16f8c8c89d30c8c59144e5808a0512262c49321ed130e0b9913a888f47242c1847287ef36341768ce487eb27bc5a889d906622bd21c0c2ed18c50186030838100c214bc29684e509522dea1c0c52b155d07fe27e84e51469076e2ae854f0c1901861c081ff03b601841f383f50a5614c4225438187ea14ac298844b0822105c20c83811a8214645f6438187ce01860ff806108320e04290838103fe018420c83f50a5614c41fb844b07d214645cf43f78702111c98a83f6888f04dc03c82050e1a14ac29781f70e361a9c0bf89f08703111c0ffd2ef0701018603081db89d234bc6ba841f0a322fd2030c3f50a5614c4225844709c6081429581f703fe14b41f48bbb0a322fd403081af026e05cc0bf81db1322139c4c7444787ea14ac29884c509850fd6295852d0a6218ac223840707ea193c626864b098635d408984e90ad611341ee83e91a9a2eec02f8c4d0f8216c441a88390ea61dac9fe89250f2a35a21fac3f50a6214b422384070a56192c6d184c287eb192c20b84111a820f746b083e9179e193c3158c4d07ea215c64343f58f8215c41fa85b10ca620d43a993fd228e361a1fac3a1046a15c42d883f51069111e32584468ab7003c94c44478e3e1c541c085ef0986))) (q (q (ReplayFast.packedGroup 6 0x4c8c4d04eff856e18ac77f8f549c1710847054ce585fe3f8a510cce51b5d23be4778a21130e0cac51749119222397241fc83f075d0e561ca915b194524466d78e53006a39142c98e5d1222394a761cfdd1fee37d47a88f749cbf3b0c72f841f08423fe272fce5f083a396a7c6d1ef087617fa7c2d0e91f071b041b84f7193ae249c9c64f6d93fe02fc4a94f6ba3b64ba49c64f699d0e4ba405a451ba5d2146c1a64f6180a24c127abc2e906023aea764cfb12456295a679cf571d9210746794f579fc23fe42088fec9eab3f446f58fcb1ee23d4601a87909e9f40047c68fe31bf6213c7304f21806a01046e649d186422742781c04d27b13bce7818ef31e423c9e9738f238d122d5a790c9e91e073bcc35689f10b924c3a77fc96d27b22f92779c5cb0b9a27a2778d0b50b613bbe7ea84831f953b267ee84171fb13b0e7f08fdd0846394a760d0a3002606aa753c76308bd375679182e31ead372e6ea82f905c6372a6eacde905be3752514cf951e5e0bb47f14a27944e12d45144e9394e63a4625a84b91389325664a907c960303c43044a2994522c02746d38f03053a2e7f5869b1fdd2a7e4d084ad153d31d634f8c749cff39fc3414e85a3ca183a73fcb951cfb192c2954e65893628d272bcb951c97044c81543d3a7860f4a716c48d05ad2bb65768e2c9c87014c3914e2d9ac20fba039c07307dd389e02989128e97089c3a5839a82f705ec21b40cd83a222ec0664e2583ea385610181849b7b175c5fe4db583e6434a6d1c59d1649364e2a591789b1b189c37d80ef272d361e44c8ecf090e3f8a5fcc1d101ad0f4e5ec83d317f2169418e4d7ba5b24cd41544d798c4e03bc1544d75a38213ca6b4c3ef08760f6a6b0c5ef0b421a5a5e7c693063127264e488998906121476e434591323292087d3290cb2049c09289032339040e0e8804b179e051c081810f0c1106961a281a49aa7014c9d44d4da44e444c5cb4a31946239826a3c0eb07dd35061e4845099ff1a2449c413182620d32496c92d1e592d763a58b86967b123416c4b379612035c599c747170d2c26115874707352c0667f8b3706ba2d72516ca2d13911b3636683d895b32ccc59e8b0a8aa32c1457f8af315b22c242a88b008c4b18941544d3b8ea64c624c5c13d0276262a688cd111ead34e6468900e9a2311b47a848d1890611b480342e785ce234267fca29145d1b3636685a097f7438415448b783f222da3cac2d926721e52246c12d17f511d6304814a88b33ffc1768f9a88931164224848d08e927ce3a28d10874f421c1d38cff0822395a4edc9db13e6106c2108eee8bcb17942034d2f8aba101a695cc370aba496a60fc131025a307c16a4a6d94da12b44cd4d238bca10322f4ce8b244d17962f285e888c31334230488190822202320c641131e22ea687c30324bd34265f184211a0d33fe8438e5299fb390c0068f6c99f31c048da4c4d989a2a3267ac7450d4d326e92189f096a726b42568ac283cb15740f248b783e207621adc35b116d1c4e0f98712909f1084427478f843a1e3a491c20316a51b1e31389228b7716ec9d846218c421b1a0b1c1632325211e3a0884680ff4bc403f4bf387d24de25cfc4cd0a9a1034010854f08c9168e12985a2909f175c42747278e4e3a4a5adc21d27452c8617e82ff1db9291e5598aaf095e2ab2516c47d145927264e48bf28fa71f4c5a84a2d89062e7a245ca47145a0d841b18a1a88eb11d42459040945b2be41b28a2c948f291c5ad835f16352ba6393935293a70c5c18e82430d2513a6197832516410c9e2748327138a0c844e94327864e0cb4574491b9936246a679c4131fd13096612820697f704c4103447188e2107420f8c0288e3364c2108bfa81c722ec071419f8042067c2384ce59bda10846fc4ce18e5a46ca2f5c55d0bd62c7c2f745678ace128a66bccd71b6a104c6dd4cd78842105470a4a3b89f228ea668c12f035528ee27d84fd147532e65468aa7065e299a194caa7151a0ca453c43e5912a05841f28184991b4b844d79337152d321e4d58acd06662a4a57bcaf70bdd318e53a8c6314c92b165458c0e95332b149988a98816b02d42044c5198a2267a63fd3411545319e55184b5154d318e1b189f898bf1b044eb4c558e661cb456a4c5193620d8c4c04c4d95520d8c5004ac586c20d7c508438f8e660e3a560cac5159a12ac5604ac5896a12a45624b5796ae2682457c8af06f130ce3938ab498572a8c2548a9e985348d423186ca8b4701a42d1420594de08145364c25833a236a5bfc02125a52d8616b8c42923307fc5bf84f1146d07fe27c81fe86eb2d7c48c8b62817302e448e819f06e924662578b6091bb246446e4c1f870a081a60cc04b0e4501ce039816107b5305e2aa83da982701043c84c0783ae44825fac5eb0519146e9c6851a97db35e420d900497cb3f4c72884211f952cae5b1867516c92c7e2cd869693af1cf437949cf963e27ac4e7832913ad2c5630286070db22c520b6c68902d92c7e58f832706662caa5e7c65910312f0602993a0977702cc8824bb3892e17ba5a0c57f0c1929fe5a08b608af315e42be92051ecd1b161a786c514fd2e7e4e48f0e9733160c8e44b7b8e321c2c35546c98d8a1b244904b6f8b3a4efa487c5e1121d0d0e2f5834296a704b446f46cb8d9646825a5c74727bd0d0e1a1828c9687) (ReplayFast.packedGroup 6 0x1d8496c8d350c0615fc0488278832b077c45b8141028608740ed860f00463e9415c80e70ffa2dac5c9908909de07743c7819504be2fea5c9c1df116e050c0a080e707124bc4307852f03b607044978985972608123fed31d13aa057c3fe48b79d6a077c45b87fd130a0654870821d0c1e14bc7d2938918aa0ae20efc60f1f4a077a1e5cbb307de0f2c6a0869683bf183c8f281de997f45a44f841df8572077c97881db0c1e32fc84483a5019627547f4ce711d2532fe0ef860f0a2218a465f89f108a20f2437d41df9d6a077c2c3860f04ce3e94289cd7b0571077e30781df0a2622764848e928d3b1a7444e4b93843a008c7388909263a04a44ea8143032e235c0768450925b3cf49ad8fe2921324b47768b9312123a925c9c2f505e63ab2496c92d16432c8479e83011d452d763848b5c948b291427a8b929f8711447dec3e1086d290628084e714813bb617b82f105f23bb26f9cdfb1bda11dc6f94fb184da3ea68b582649f4f099413c4ebd9d7a3e4a4b7c70912dd23be1f7843907b51cae39580bf11dd3e36114843900e53e164a58a7280e701cc0c24f7180a21c8a7b6c9f51db93d3e1f382789427284c199898285a7123416944f18e0246621aac4f106a9286650c8a169dff476c99d4b0d962212bc5864a1989ce140450c4917922e1152778c69b0ada4b02777c3dd18392e0e2788b82982b008c1ee8c1508a1245e1ee89169d8707240df86489a73004c8d34b81870a0b4a5b7c06b07c62e0233ec67d049107663e881d8923307cc29d408796de021c9db48d18e5e18d2253c8d1094d133e3b184ce90f321e469c41ff83fe246275ac1fb03e6076221ac43507dd2ece5d983ee9cd70ef45cb4d479e921a6c7a64ca58872351a60ac0ed086d168e2d185ee81db03a40764bb3901e4dcc2f744ef8e1613ba3edc48d0fb50e9638483a4829f053c9764b7f88be44f45bf90fe9123072c0bf4879982a11ac241841520b5218643c8c648397072c0e082068c53004444845a38b4618a22cdc59b0fe5133e8a484cf1766218243ec35710f92fde5fb84771811199e65286669cbb1a6c68c4da98db21bd26b4d20713aa19a48ed4a439e9a4d6c80748618ec64512234c46910c113b6282850709da290a606d0c11819329623e847f201d28fe85f89f086934ba409a834890c32184823846b20d1199e812848320110d261a483470cce475a48cc91909da141c51f4c559af211421e5c3ef07961142612c13525d221ca60fce23082a3b8a5e3c4151e092d7638887190e3a2bda46dc5e111b5289e60f82d691a7234c65249318bc210c4612477b882a1084830461b838e187229ec77b1c1e108c6d9437594d22acc19889a283cf06fc40f41638c0a186a068c0d10d5a172c068c1e701a2193c51340d183ce03447ba8163043a207c1ba93ab12610dd649381e782c603447d28f750c9e3e9c1ba82792392152c29e81bf03cd14f67d3864f1eea058c0688fa506ea09e48e4854b0df207040f343758c9e058c0688fa70aca2d740ea81bf1cbe09e48e4854b1eea058c10e864f23ca445429e837496bb058c068873d2216193c7d382792392153c8a488aa8acb074c0e886f881a3192c5e381631eea3e9c0a180d116ba0ad462a81bf02c6193c2b28f7498ab0874844818496bb3e9c5e3864f02c63dd40a08143037a43bc5ae856584f2159484a4bc782c63dd47d3814301a2193c0b782b7178e397c9ec8cf2978f227c8008fe31ffe3de46fd856b168b00d402e8da8944f4bc413c40d18c960342493c64f15fa09e2068c2b502c6193c7ba827901a23e9c0e091c90acb152c0f3c21d210a14f419440d19eea058c06881d5030503467ba864f03ce0abc13c82b502c6087449881430382472477f854d01a21454221939281a33ea4146930d11ae034229ed1151c4a0fbc0008d6883cf3dd40b181d30305058e325864f04f23dd40b181e70a7a0ad42b24911968a2d8c1978afe8a7b192c0f38f7502c6463c38889d682c7058c15a83290a79058e32582b503ce3e14488864f04f23dd415a853d03060dc447c81631861244615a81e71f0a079c39e8443124e145a2b2c37102c63e1461881828a7b079c9f1864f1eea05bc15b862b056a289c7cd843b0c9624449aa91ef1f1a1cf43158f711e9e1a6c24183710a7a3f847c583390aca20d2488c64f056e4f8c0f382b50c563dd40b78a271f36110c3258911151e216c5574a279cba394c6d78e450ade00d402e85931de124462718f8483cf192c0f3451b92be02fc50541e79222079c22182b51971079e48882b7056a0abc0f38f9b189a294c4aa8a8d18aa2f720f3c379178e193c9f18f75056e1e9c21d851f0266030428d8a27178e39ac4a58f6d159a079c56a4bc7978e2f645234e6b9cc6147c7354b898d3e1a8c74e4911a7c6193c15b862b1dde397c4888b8908863e6a5c4ceef0c9e4f8c72f862b1d8628ec75a8b889ddf0ad428f844306f231347774fa9a5d22b127c2cf850df13e9e0c18f74965b0c845964ebd9f4e0bec1718ebc9f4f3bb41708fa28807100c28b403f807e00d46e14d758db21bca005c001040e002c074802a96a31a4c8c74af596c612ac5af44e996a213a457a466f8cde35d27cdc17515353dd632786ad1de6110c996401b803603c42464a1f943e24f27aad3f10a29295e43a8a5701fd287e50f89529ea3)) (q (ReplayFast.packedGroup 6 0x24fa039c225222a005421e82ad1196050c039827901d642141f787a7147901ce21e822510ae01ca169c6ff0d490a3e2bb918123bd005608a82251c2a0454089818316fe49ec11291150f4e09cc00a83e1143108164718b0c802b08145bf8273044a0ab40c2815f0f4e060c6da8723002200541698e7114cd01f68a2866301ca286a00ac015088236d411281830e4600441028b7f04e609b4156818502be0adc3e988cd0e7e102429d87df0a5605bc079807c802b36d411281830e460054008820516fe09cc15982ad030a057c88a87a701120adc2258b85051e0b4c738858f1f6624ec28f8b4f09f22b7c245428f84e60acc15b87d306e21b0414785bd0b8a2dec9d684370806246a147c7e5051d08165bf8445087a171c2e78273044a0ab40c2815f222a1e9c0c18db50e46004427482d31ce20812169c2d313aa19a42ae846e89d336d411281830e46004413982b3055a06140af91150f4e0adc3e986d9051e07843ef86ed08d10a3e1a885ab115e0a3c06085e7176613a251ec22510ae28f48514b7f844a06140af815b222a1e9c0c18db51c861c8c7b88c19002209e415682b325121d741f785550aae0a3c51a82d7115e2fb43568b7f1ce21104297840b10f22a6a5bfc27925120fbc59f41df83be344203bc73f00ed16862d083d88b1722ec2c58d7480fb299c54d818716b22dfc1bf807d05da33f260fd13d08d12dfe66b8b7e959f02849e64a3ba5ca345c53a457994762b3a0c3c579030d305e5a782e7182d2b3e56785091415305e8af852e97f7157498e4bed915e0d1a5d9c6ed22112e4e2c392d88b471bac373898f054a168a5c2c57f0896440c99a843691e713f4479458f9ce2163a5c0cd1d03ee31923efc48d0fbd2d3e54c8c62968728041af8a8c965b28948a18c4c961b15fc4874073830609cc8e4854b00e52b7e8d68af2946f42941bf47e593aa153c8e48a1a8fbf38b499c88de8fa70acc1bc46b185f61ac2274c4e909d747bc1bf8c7516b113a63ef84eb09d22c341978b2c89d71f4c3f284eb095e28e2269c4d301691dee3bd841b20691f7e51b8b85169e1f7c56f4a8195020d644ff4b198032305a0b3d185055235e40b34b1397da3522520ca411cf23a6c20e8e9494832904824841f20d929062118421208502ce1c388d7091a02ca51ecb4304f1286e2ab854f0ba23e9a50ccda3142f461413c41a59432286c50b40b381660692519c60f17de36a2487c60d25b2243a36ccb13192e322436c47df8c321f7a245c60f224e122c8114a1b943613d458c49438a66290451c44eb928613ac51949438a02139c51e478d8f1a250a4b9c78d170208444b94b0d961a29ca5c0c78d1286277a5bfce0f1c12106c6d941a3983a068a58dc0d7039e18720a7cb7f029d2c563d1824a96272fbc0ed93350d2e263a4a1c2191285237e5c088de8c37035c025861a9623110c3074145837e0512070c0dd01c22562580c6ef0195298e7f182ed1f29286e50c8a1a94271a8c666436386c6252a4e3ca1314e513e627c8b1b0a0a2c4227cc4f909f62c4a153c2a7015d269e3b58009010526162b893570b6524ce60f8ede923b173c35646598cb22c040a3490585e2339243fc909263a39c22e0c5c110fd20c61c38830888f07f422348dda42e2422469c5ff1ed522de2ff8f6891170da473d46c786d6308a2f5c0ef0d8d090e1218904848309044d340b9803202e21e1c39f0785179e2f385ea90ff1d0c46e48318e7a2c5218ac24306291d3e025887e888f07bc223471586c224ca37ac38314c5058e1c281628b1f23e42c746d983ca4e2c3a789c68a630be47e545138d1a452224ec90913aa39c216ac8d30bc64c5a0eec91d03b904c616b813105a90f2e418802a83bf120c7ae4195893a081a065c60f0db222cc36c809703be2fbc0ed860f0046032c39f914d23724c543728f8d18da389448689c68197032c36c809714e6077c0ca81db0c1e008c1e589d50f4e36d48a1852f129624348818fc287971b6404b81df25e236d41e540cb8c1e1b6445981df032a4bc40ed860f1ce24c7409489d50a621bd42bf92d90a263a1c38481f901960ae236cc1df032a05220efc8cb03bd163e5328a6f211e27e21e5c2b904ba09e42bf8d7a83bf0f2c53981df032a17c41558a710e5e253c5348a4b20ea27e21e5c60f03be2fbc0ed89090b0e425442b91eb25b2004c2c780230b0e1b643a083830d0609cc15583ca8b1f44fc0f781f104ce1c520efc1db0c1e222c2c3909510ae4b6400981df136e339c23282b904ce180c62a41df9116215c45b8587212a004c5f780230c1e1b6496c81db03be163c61282d91dfe112245bc88b0b0e183484a801325b206540ed89850b0e425400992d903b6183c13382b9116e35ec8de82d8930b26dc16b8f932172454457886771ed9163e867858e916f097418b82011af5222e4848a730972266a37ac2790cdf097415c4513a5b24cd45f781db00460b6418a866f03f6144a297caf114c9077e30181df0a5d180e39f850d1115077e39f81df08921bd435f81348a5f433c22f8c8d19cd077e286813510c506560ed860f032a2bf40ef81d300960e949ec91d10c0614bc8a490451309180e0ca81df09df012c94a814a83bf065457e860f03be14bc04b93f7121208120efc60f23ca065457e81df05ce3a4a0efc195252a2bf40ed860f05b2) (ReplayFast.packedGroup 6 0x192c08b8e7f057202cc02b857f0d5a4cb2059c389022e015c2bf86ad003a097c32582290c1e113c39f88cd0c4e03bc29d81f50166100a0fac229118a1f4463641178c96015c00e8454811b01140c0405780ae2c4439f857f0d5a00743258b012296097c2c2808d07de024423493511459023602b84390a9a2c4439f857f0d5a00743258b010a7607d406585850b0e0f8c13c8ca50b46125c23440578afe1ab400e825f0c9616142c3854f00ae0e240618b0108a2032c37386eb091a0fbc24d8097011a024408b83970461126e37d92bf04d635e2246c451071216ec1e683c911c609e21e5ce5b1d320be471d42618a5e252a0a7c7690d461a7c7b240578afe1ab400e864b0b0a161c2a582b900ae4c3a08bc6e70aa6153c0ce84dd09be10c42178931146a126c4c74057812e43e47d88278803b0074325860f0dca14ac00a825f0b0a161c2bf85530a9e153408a82b30226041c08b82ad029209e412980690d5a242402b8a73129614bc6678a27091a0c4c13083ca803b0acc00e40cf819e28e200ec01504be052407981130e9e045c08385870afe153c2a686ad055a00741b88b3d051a242460b8f84803b161c2bf811504f2044c08b82ad0b0a005412f814900ae03cc3a781070c96154c2a7854b1162030430786c110e2324c3658a271976068c00e8931029d1b2e5f686cb11b521c621e916b10e23ea406d88b70d2a263a458c5870afe045413c82ad0d5a00542c2854b22fe22c422283ef1f5227c49f98074916315fc35680150c96183c03b89e88fcb1ab44f4474f8b0a161c2bf838704aa492c62b89b70e9e1f9212fc64b0c1e097c00a857f23ca13e212fc64b04be3e94307425f8afe1ab432585850b0e153c06191e508aa114406586e70dd622c413c83ef24ae0ae412f83c911c7097457648b1818615fc356864b23ca1154065836d08a216ec135878f9b1a0ae23a4c1790f1d1856133811305724a5446045bb87c611520b6c73702d915e629d8749089d0ee685d83b916b50af647189811402025c15e40b384ba4864059915c857b238c4c082bd141631b450384ab123a283a215c26d01a10af64718981002a252410c8533096a12a45078a07140222540b093ed077a281406f82bd142215e421586170b92283215ec8e3130216b4344861511621cec2dd87370bde27e40f089fb07060e144ff89fd15e20dc415e8cd291c7238c47344d98d161362471c8e3095a281a471c4b9141e280434484d891a30f4c60e461594021c6430a8a0d11a2156450748d18c2a283422184b5141518564a180150e1627145058a030452452c472872f11c628144a4871911a226e42869037240628241de83e107ba0fcc6a686150be23c943bd869b207118564a189c5141626e400a894913a2085c4ff861501f601e463648d19286280c472872f11c6281400a89490e3228444dc85f724060ef46a64615928600544e28a0b140623944718a051292037c30a87770efa2024428842911a217dc49f8a1093a3250c4718a05002a252406f871901fa1ddc4dc88091cd6480a4e2c4b511c926e647284ab140d250e4c084b911c924fe11783f3119a282248dc0df04220ccc892890fa2021f843be880d22a603f2473c4b71415238e21384391416238c472d327141d238e25d8a050e32260447288e31415239621c8a0091c728048ff84af140d043e0e9810e91a700544f3844513e10a0e2eb82828bf300ec2fc91c2916b27444e0467d8af619f23f2c25517c631849b08cac8fa70e1c12a89b71a111d3e5f1841f1a011bfe8458fdd08d63fc2376d255142d1b660c182291c4d160e2ce83e1261109462c182508cd3022c3d345e780662f522f2c26701a1163e32592568aa30194078451f81ae145674284548367082c05f81b2842b08544e2821315f111be274846e89f313e49874215842a086c4dc4507802a31fa27cccff171d13a622283b088df0054987444b8976449a1d8c0152659089600a89e6840b141c50641e7954e29e454688e71341077680c8a94819f250c52240cd95e22a042974093887a22d2044c4970b4a198c34b40739cce16ca00ac0150126389200ac015044a01cc06780cd08dd01f6485818080e701f427c8073020e0054159827304da089415682b703ba439c04481e723ca143c22087450fbe39c4274408980fa22ec00a808908dd079e03981dd0b8a4c9403e88bb09f211bc08380150286089415b81cb0382184c6d18b7b1f66243c15b893b0896101428a41dd80fa13e4237807324f6041c00a814304e609b415b86550ffa45747388a7303ba072c0f381610a1e110429b8b1f040a2a6c2f28a3683bb005445d80898286089404481dc83cf39c453981cb02c20ec203ec22500e613e400a809303ce041c854846f0112235c0ea927b04e60ab415b8c2b00fa11a227cc0730b9e1114112809309174454560446f8126060a039c09300e503360a080cc80e7044c0398183271e01cc0c1846f0d5a089488a8089055a482415b84f91436122a27cc46f044a44548e4854f09174514234446f802a075415b92090d5a089415680890fca4454159848b23ca143c22091ed08de234c9c986ad12962c4c5b1446f88de2374274c8450aa1122e0ea86ad091611bc46e88e488df47242a7914508dd122e5b58f5488df1ab4071c32911550336066874f21de038a201c1db17de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf2038c21d00e2060403881830d5a01c4100821d23e2065c00a826f1f662dec0cf834f05521384491419f811e01c47d9819f06d22dec3568201043a0054011861306820a242e082b8833f0054454831b23b5039e00a831a80e3050c0a08197070a087400a802301ce00640ec874900e2439c345826f09c21aba038c385032e076438f8071043a05040a180e7014e41fc4458015004600643a483470ec21ab4364819f1886199427086aa83b30d1c0388ec5002a421405783690d5a172c2e781d90bd6114a1a3c21d070a065c0a0814301ce01c4055828511161ab40ecc0150b960ae2073c015004619e448940718282065c00a802303aa3664038834b015e0d1c0e981d5028605040cb8385043a005401180e7050a07644894347802a0ae2057c1971ad20d1a038c1430282065c1c2821d002a008c873908511ae01c407380ed015e09bc89c91da86971d0c2dc88cf069516e62dc913889670a7c13c445b8e3a293492b4195832a17ba0a2c1270289111e3a0822a873737ec1768ddc845708ac1cd4337833a119219ac5e112290c8e01c888085cf242453942999d2e1172118c231160d0a5e2ef8610827f07cc100818080f7002403d813e848f008400882851181046e210934880eb01d48c2408591fe05c442f808482074b0436f925c801b00341914061884e113a006c00d1c9e01847db808387ba46aa030c1031ede003472791731f8e164c0418f2b088e3f242bb82470f361d5c3d0876b0f321d4c90f8de919560182006c00d243e37a2006c33501063cac01c84471f9215dc123879d039a1e843b987990fe21e940818f6f077e3eec47a8fb721920a5400680c11f0d003667780831e56091c3cc87f1066a00e43d087730f3a07342238fc90aee0efc7dd88f51f6e0b9c7e3927b1d961e940818f6f21920e7c02e800d21624b1c92981e3023e0a5c14c83370316082c08d8780888f0c8c5f98de9066a463219bc1031a763dba19ac0831e560f741f38fb705ce3f1a195c64b2566183c027845b12564a549b591e518290c8e7d78f9f02063dbc0418f2b06463f1c13b8de90082091c3d0876b08b90c8e123879b0eae040c1958f6e848f0c8c7e380831e560cd472791df1f9200e495682471f5e0f9c5e08ecb05ee3e7a19ac3231f8e020c7959173255a3eba195ccb71f3d0c8e0418f2b0ae233c49568c9d25ae4c7c71f8faf1bd200b47278ecb021a0fa4069844724910c6e0218d348207040c1368fc68207040c7cf825d055616ac35688f885cf32743cc87530f960944259925c859b15c41668c9c84a315c411fc05f0bcd040e08183230636040c765826d1f8e020c7958f9f11fe05c417b87a10f3e1dac3e78ab71f6e4a2403a8309138212ac19b410384d637a47cf826d1f8e020c7958c9d0f361d5c11f862b04a203cc08182b884a3020c795826d1f8e32743d0876b05cd040e0818e4f04d637a40418f2b04da3f1c64e8f9f0f361d5c11f825104a60cac7db928900ea46140758cdb087243e44f8432b81ea020c7958c9d0f421dac3cc8039046a0e7c02f87cb176a1d44350816f0662046452592150f6a07dc7d742e782ee021211fc26d1f8e020c795857121e9040e9598083020639c40d3826d1f8e020c795823f04d637a40818fa325761e7c3e782e7037a221c7cf8335251229847db87cb0656266a19ac309066a323456287718d162e3a19ac38b0d063a4419a42e784d637a41368fc71d961ea40b88f9e847f040c1368fc7010605bc11f8ecb05ce1dc40d3831b0f53020c795803d0ae24aec09f89a70f411dc600a80d6847f0054081826d01ae1da40258fc7047e020c678821d037a01c4443802b014e235c35688dd1f3e1a8c5394769802a050494b410382060744959410382060c8e135818282073e7c1368fc701063cac1358de902063b2c47f82f702e21e843cf876b0f9e2adc7db928906121a8c19b410399e2040a18dc26b1bd10946050809f1f7622e47c340838ed2020c42b8faf0646393c0268afd1f921dc41288fc706363e7a3b8c41d08263f146038fba864709cc7e382711bd2099c7cf88571f5e01e40418f6f01a23efc210841f11623f2218dcfbf10e1020e041877116660af47cf831b1b322c2419187a904e237a442b8faf04e6099c7e38fbf1edd1ea605f8b371c9d0c8e4a7893d064625423b8cf9f010609c46f4868310ae3ebc139826705660ad47e38f6f1f7e11540658fc9001a104c7278f031f75020e3b88f9f04e237a442b8faf006a239414a82671ede01742c992cd0f521e943b58835010639cc0b792e091cb215c7d78f9f04e237a41398267006a3f1c7b780d100ba164c15c80f3002a02043b2876d0f4a20ec9618e7306123372471c27104ce236e42b80d0916f40ac37791ec916314ac7e2487184ce3dba3b8c2731f8d1da61388de8888f11cc032800f088e071c324435d813e425c3b881cd258e03241ae84668e9f2bdc2d046e7a7822aa2365cd23004206aa35ecebd1eae4d2c76e4625885a0fba2fcc8bb0e7616f42e28d748b4715d42fc45538e12378a297cf3308263cea26fc05d0bcd13762bb8c9489370ae4151c2a304f108f611e82b904ce1892246ca1d17ed100e3c7844e84bf190c5f78d4e824b049448142318d7a1aec49041f584e217920bdc03924f24c7a08bc617123502ce100817a80af14ac516401d803a) (ReplayFast.packedGroup 6 0xd1c30d41f183e20f7a069c34701a516361a386e28a2b0d1c30543d98e7e0f62215c277085502ce38c80b2880b03a420242a792e614cc3c6406d80da0a9a27bcd3508530adc1584411838e0d1c43d40b9802202e2043c645010d0f7e1008e6487b31afc4b343d78d6a2ba20d9c0df031a0fcc0d987851012205c2148701104d0c8e02990908563007496c428f802a11520e2c4a3094216941eb411182221cc43998b4682232dd439c8b4880b749cc266855d02ae1194088812e80af015c789805b1df20ac475681c5051e015c789805b1df20c8c78883d91b92042c021826b1dba3acc2c987a914250f661918f1105623ab403c8edd0d5a060c351817713d60f6490687ee87b301e402b8f1300b63be47da8f0510c628b4056862525450c8e1588ead00ae3c4c02d8ef904ee09b41918dc91d663b743b6805d02ee1fbc4948fb505be218c5168f0501460032191c28f04ee09b46e485d11d650ac6147805b1df2015c789857504e237241338eb304e63c4414c8edc851f016c77c8041006a3ab41388dc8812301346ca405780b6015c04882b11c5d024602b83230122016c77c805704e2372461e861504ce3aca048c0570b0e016c77c8091082a18342f08f0480af015c0898e2f1d5a007402d8ef9012218349ad85e1178d015e02d8091051e38bc02b851e851f024402d80570a29016e02d83e7051d0cae13b8182851f499c02d41bb96da2d7c2fb8b7080b7016c90f8dc882d3106c05091df0376175420d817b09ee0a3a02dc19f1e26024402d83351e09016e0cf8f130b0a02441ef805900be016c77e832b1e22187c7568611193a1e648588837052a4a242d48253033e3c4c2c283dd225a0f6418a87250f6a05a21efcf110c3e3ab42b883df1db90cae96c8eb8833f3b74788819f1c5e15ac017832b1d5a099c7598299853217b2195c56b005e32743cc87a10f3a1fc43b981cd0d423bf40e7c6a302ee44ea0cfcf1102d222947568611009e0244629811327b224dc06b855b06563c1475c8f13193a1e648588837052a0ae476e8fa5044218740cf854b04ca19e4832419f80f242ec1ee8177033d05a603c8f1101223b740c186ad0d4605dc4fb40918c963c4c04884111df217947568169038b07dc7174169882202442f28ead1dba3be4157864b1e2605a475c80c124c23c142098b1d12120b7c19f800c82d31044048842b1e2237242f28ead0c220abc77c864b1e260adc3158c530bae35f41668413083a1ea477e863f0ca2035c7828f0f002237940e281cf02d206544564411812237242c68e2f08223ae43258f130c560abc0608f05083617545fe8ead04e6187e13387491e2116362088eb9056e24da208c64f1e22192c78985d701223724315858d1c5e187c7568d7d059a106c2088efc8c3f02446e4802f0c963c4c3278f110ad6099c7598edd0dbe1db422e458d855e193c7888717056e013c9ec8f050ab6192c78985d7012237243158c530c2235f416684171dfa3c3c2d4928907ba0f640b58b1a864709cc788409181220c8c77e875117e63c4c2c682711d5a18ac15791ab1c5e2ff42eb85d51d72030478243238c3e38bc1f1858d064646ac77c461f87c609c4756862b0b1a0c8c77c88f517e63c144748f12864718ac1388ead04ee0c8c788458da3ea3be413b8f1104e23ab42b883ad0ea23bf430f82711d5a01ac15b80230b1a38bc0fb8f130c8e1d3a2c6c2711d5a010413b8f1100d60adc3158c53008625043328f0f0f021e6c3ab85b10b1a0f640b08b1a8f03093481589088ea309c47568ef9008209dc78885710c5621046ae474f98a6107c20a8f0f1e0a324c2f0842d08ae1d3a208c8f51e090f7e0bb85e68647304c1358eb28123024477c83df1dfa0c8c41a87530f4a09ac76e8eb321ee13144ba84910f023c2a191c2771e22024477c83df1dfa16441388ead0ae216cc3518edc812309ac75980911c5e09dc78882711d5a3b743518322812309dc7888eb30b2602441388ead012a1d447898edd00824f6478286a3184233344848411116e3c3a3a8c09504e23ab49ad81f7082638bc3a88f048f5310842098e2f27b23c123c0c463061600323a8c04327b118566928edc8563013406192b30b0e0ac40fa93351f4a185236fc6df1d651d26308871790ae3ab236fc83b0bda3b72364c03325ae1e6c3ab85710b2639cc25c84de8d430f7447a83bf1e09184675985710c2119e61898edd05be0032332c41d08223c4c782842d175d015e48e864b00ae032a308c03320fa1e843b585d188ba3b7228ac5151f3517362c292688b9717842668c37061e008423281ab0a9e1ba43238ca08b37017c5d0925c8b3315fc2cc85d10b363222130c26114e50c56867831517b1059e8c28d79272a059a2e0c68308a90c66075831889df012c2779297029913be0e991c90a9e215c1a3861b252a13bc0b08c1e8b7315d41d5445b83a64aca1a3cda500d2094c1a385cd04ee354c068434780d2094c1a385b9056e116c1c28387188e23745cd45b984e2249a1a3c06904a60d1c13888a501a10d1e034825304f20d1c5e18c3f0a9e20ca1a3c70f0e3a1a9c38b838507060d1c37985b914e6303c72e8d208b730e141c18a8b10c1138613b842b24ad0d2e3b49264868f323c0fe838303a222ba18dccdf1b350a261318b5084df068c23141d9802a113a0cfcdc904a2)) (q (ReplayFast.packedGroup 6 0x30245f087a506160022040c79b0eae32da03fc0730102001413881f5175a495c00a8385070e1c741c189b7171e0dca039c081000a09540348387070601740fe81f524ae03cc00a828d01760cec2b780731b561a644db807f1a110cee92b80151a0a0e1c1c1924c851b07f40fa9257000a0954146811317fd0a3600a80f300d20e1c1c180730d3226dc0898be283fb001403c9286810300140348253010248dc0fe8c57051a0b2e1638bac85934adc1a38be2858f04542c7428d8102001465a8255051a3464640804120fa1e643de8c3f05e233040348ce9058e0c2c19d854705910a3614680f30b1e07f2146c081000a0a34165831b0e1e1c7435786a3012e25f218dc005250d0b2e1c38383143d0a360348253022a09e2040c1fd000a095413881f524ae03cc00a808080e7017401a856f0b2601ca040c587070e0e0c1468081249a3412040c06900ba00d41ce8237070e0e0c2b7859301021d943b6860d1076174c2d987970d3219b44db8d0a851b0e1c1c1831a83fb00141c3838303fa0a3413881f524ae0054165831ba49a2eb2165c01501e601a42c982550ade0e0c01a805d1b5602043b6883b0b661a6408987d2851b01a40fe859304aa0e741468c3f0f864adc02092d7068e1e643ce8c0917ce2f8460181cd0da6195c659837d17bd0a3612a8b81051a321412a81fd00764b5c3cd875704aa07f40348cb71a0d0a3612a838507120b2c2e985d7051a07dc62c42cb84aa108401d81fd0ade20fc12a81fd0ade10841c283831a5218020fec00504aa34646cd831b0aea07f4640804120fa1e740e682cb2266367a165c2550b1235ca0fec005070e0e0c0fa8d0524ae0054926400584e6001412a8069070e0e0c6308277174a07f471285d10eca273c3a987a507c231bc4ba84c5061631720fec00518c20e1c1c185cf08ce3d42002c58900d20e1c0028c09187e2f841768c7717c5001613b81fd085616ac12a806904a603440028421082a2f349588bb8800b09141c3838511ba4ae43d087730f321ef45d68bd100d20e241c18477177a46dc5d5830b15ae0b2c5718aeb27660012215c1fd048a0e1c1c288dd0855119e00a84e0885701a412a857d0c1643c20fec58904aa16540fe81f70855007e105801e885709542418c08803f108486c8c39258e22f423385090e52007c3c4910683fb09542c492b70b2a10ac9ad81fd04ee11c20fec1fd2206183c0ed86ef2212452424644718afa4a2c03483870706300c6758bcd08e2342426f886503aa0c2c0b780f3017e1cac2e78a228b2b09dc13982550b122f6c2fd85950c1703cc27045fb883e108463e8c850c9e14aa2cac06904e62e9402e859518ae4d24642459584e600ec0348ba518b22ea43b78c610ece17422c4c347256d0a6e38d86ae818b2ea4062809d0535159e5ae856689af106c86f44799202218a0c9c19309ae350c8414465890a0952205c5e125a90f16266830f0d950f0e95f93f11ced0e0636985730bae119c41e90b10f7a195c3aa4311873e0e02169c5d507850a7618887b6847f140415e42158c320a720ebc6fd05a5002665e800904b504960928610833f2e7c8518011002634aa092c10f033e38ac0eb88f51d3a0bb472681a30252014c8bc81252132052c231854f181a055c3fe41d791ea3a042bb921f03ae017c6dc41d791ea3a040eb83f1243e45e46dc854d0066093c3cc90b10ea60f0487b83c5084e150c2ff840b1c92026c9c1828083af12442498e8f228a153c8bc419f8aee043c47a8e81243e075c6dc410f8c16104c20d80a51cf20c040878e2b271e487c1ee8e9d1b723a0402f80531b7215dc0cf816f0bcd067e927846d1d1d049617682ff1c9a11e4736410f890e3a72052c10f0c16104c052804b1dea121c825410f8c16104c052904b0c16104c052810f090e3bd2087c60b0826029412a81250b1102962c483010aee02946cf921f1c3a043c8d583dd047e415a087c16f02e6043c0cf40a5890e02920ebc173047d029604185890c2a029490f8dc6814b0c042c486151df6013c305805f03ae046401982350742044c69a902b1d6e3ba4052928d21b5075e2c490c30602185477d805f1ab201e430585d52566069c0eb8ee921b60bfc36987990f3e1e743a987d5039a11b41b385fb1e120e2c89e84650922143c1e2859527ee08543594615809e18522c4c60b082e104c821841b1d2a013c2c4906f243e385c30d816f08da493c833461b8c16105c20990430602106c74a8577010608fc82945898c16105c786848720dd0c063058413082e0c0482188571ebd0c06305841b082616247a98e7906023bd423dc11309dd0c063058413083639e4725900b0c362b9c7c8904b0da60c047d6847b04e2383223dc0d71fbe04dc03c817108f640f430e818313611876288813486030c0408e86570f7d186e209841b022639e22c4c60b0836184402785890c2b0d1c09245898c16162442b8ea88b1318542c484871ec9185620d90770c23215c71e460b8be2182c744877b0c22215c7ac46118c163a242f8877b0aee3a2401c8feb20c60be412787a10ed63fac7448039243e384c2a4904f07ba4e3c2438f00869709c40c141478c7e1152092c1d30696051c0938125252d182e831860b08fe4172305c113090e4c0c78045fd802a0adc91041698aee05a22f2c5750bf9174601a845c87bf) (ReplayFast.packedGroup 6 0x4f640278ebf23ca3b1430792fd108a015c242904c80df002c91f821d002a15e429d870b271e11a40a18015004605040768437043a4bdc0c984050c26081a005c50f00e20584005806e80e306441eb91e5246201c43a2821d0a1e07040e2838b034e005401181831b6a06140a181d303aa4e3c0ae859f15b2184c34c844f013607940dd846b112d06ee80e9007094a39a20c8d1e507ae48c403881c50a1e138c5948b69167606441908b0283232dc41ab86b5002a25e410b872d16be0e4467087e103761f5c21f819116cd0f5e0e2850f09c6479400a908507164bf4194851309562dc44bc8b0316d2085c1b083d68a2729cc5b9897d16ee0d8410b872d072246c436e44a58842168a0e2ca8d0306075434141c1a5ee46442e6406f894a3b1c28993f68017058400a8023043a4fd435f81410286070403780ed001607142ab914883cb079404086ad11b210da2cfc0d10b3e0abc13244d58a1e0054011821d02c244544628141028617bc3c980ed038a45242ab868d19d902360b0821d0592023488a41a18e52465a0b2c6890c4e21dc1e486fb02ca13540d047178aee460483e42a5854a0ae21e2c3c50df10cf616f82f900190bbe177833d00ae0bac006433d85da0cf21e2cf830de1059e0b382b886ab40cc5398a15160a2bbc57989bb0e6604e41aa43bba57600cc1dd4005800a0f1214dc0050535016e002805a8b9700142e54195800a065223ac00508e9166600285988e1f001447046e3800a3b0a36fc0051d81168600285a08d9b00143ef46cb800a3dc235fc005112119660028658899f001426741cb800a072a359c0050fb51a860028ea68017001400541f1800a07c234cc0050d9919e60028d608cdb001459e4665800a28d2320c0050c8119260028cd08c4b00144c7461f800a2c9230ec00510a5186e0028b168c2b00144974611800a2512000c005000109f6002827c8c1700144164609800a203a26ac00509a906ae00281aa8bf700143f945ef800a1f422e6c0050f8102a600280a88b2b00143b1458f800a1d722c4c0050e45151e00290a889c3001438f44c5800a1c6a097c005025d1236002864888e3001447b4467800a1822232c0050bdd081e00282068857044c57343b39f9611ac7e7438985f2015a00dc0050f2a008400d4385802242ba19dc3851b320cea1c3c04521310e163458383171e336c1bc807106e50e0e13690e686773ee419d4347843a4e2219dd0e7002a19ba18dc2170c2e037c48788a281e3001440e80f108e90b2e105820d13b200544b842c9800a087448342c7834e04e44c589bc8527120c2428056840710a406b41f5a51242fc07540c599323b7c0628d831dd103161498ea519323b7c06281f51dd60b1c6e182031dce0c6c71191df02d21e641658ee30ea623d41648ee10c560184965431b84063b9c1498ea5058e370c01981f51dd615dc64c8edf25ae1e643ce82cb0ea6073485d854d00ae1b4485e8ee311ea443c9478ee084070a4c75282c71b8600cc64c8edf0406388c96b82cb2355080e64c8edf05263a941638dc3006607d4775857723be1e643d0879d0ea61fc43b981cd05960efc1018ee285971e6c3ab87a10ed61e643a982931d4a0b1c6e1803303ea3bac2bb8c991dbe0f740818ee085930b1c6e182931d4a326476f88f5059a3b82163cc99243e3b7a149cc9910ae3b7a11dc69b00ad046e11d8798818b031407981f51dd604540898dc31c461084017841b08463b7c7718ee711ea067c7708ee502363ba42499292823707d477580c50226388c2108d831dbd03160628edf022a370c14981131c4607d477580f302350a4e0fa8eeb0226388c75280c503ee3b7a062c1f51dd604540898dc31c4600bc06283e707ba3ba4770856b039e3b32062c1131c4604546e1802f0566005407981f51dd60a4c4d18055151e3a94109917b23be1f6415687a1223629543b9861901890a4e15b8ab08237099c758805d0235095600e840a83eb07d477482551b8609c47528ecd0526388c01c826b1d621a8c440429384aa370c146c10b0c96183c06b851f27f24794135876107c611447d2878e84ab095471190ad18d109560fa8ee9051a3b7c12a8ea50b0e02ec205893304ce3b347df8eb0851b095442b8ea484ab00bc0fa8ee90ae232bc03f87990f421e6c3a9876b0eae16140818ee107ba0eca126c41f26b5080e47a819f1dc24ff477241f58b9a19142bf840b04ee09b413981f50226147c2e780ca83eb3b7c4998eb11d4a15f46e1805d075605dc76641e3865a2a320ebcb4314cd02960eb86da8103243494e4073814a3d8a034c08b011e066a002c06904a602040f18279000a01cc8fa41e380e601540024081800a01cc933407f8ae24c7a039c00507ce492c039871d000a0f7410184a511a627c4221925680e700141f48e24803f022c047802a801315f401d907d0f4210843ce81cd0ee61e6485881e3003e22f2002c00500e600245e48271190201a42328c49251633a4682830b05be4a82004c009059201fc0048c6104aa02040fb8d068103002403982ca801301fc18d82c700fe0024040825480134adc1a38008810301a41c2838903ea09342108d6b05263314040824a849b00ec03481fd8b26284a0fac03b00d2164c6428421142500263e1800905f23022004c0690b26095461f87c3256e010412683470f32))) (q (q (ReplayFast.packedGroup 6 0x8060f885290a4e349c69e83ed176200bc02f83c10ff21db45d8854919f507c61ee83e11a79021e101804d0a52149c291869b010e0f741f18bb1090e11b423f8c2f1a6634dc0c78d2d07fa200440984bd02ee33ea0c7c42d27d234bc95e4087809a080c34d85ab010e349c0268523090e11b423f8c351aa23554095819f22f2352c2a7841b227a2abc1fb8ab2810f1a6c2b9802924e9020e02680830906021a041c585010601340f8840b031d07c61f383dd03e2121c98a8c3483e3161441985290a4e07c493a83c100be2f2a0f8c7f50ea61ffc41a840103e2048c66141f18b2215b42c2869b0b5e121c315931525b2306a0c7c487262a30ea043c0830a52149c00e808707da0f845d88d2700be0f043fa87ff0c864b648818cb1080234b2043c083009a14a469e869b010e10e43568abe810f148c3568acc810746340268083010b120c23f8d36810701348c6818f003a02140ec820103a2184413e8483185e11b46998595228a07c43488087048234f40418cb084fb120c693420183b200740e88085231a013410084cf0497080c2368d328407120c0264201890630ba0ecc6470dd2183a0e8c63b2669063e8c68255009a120c6964085890e013203dc74502a101360268da700f6021460581678c96059a0b8cd8108ae14dc30e4085810a322c0b88d77009a369c2c3840a810b0214665804d1b4e048e32582b0810b05c46bb808517a6063c6a281231aca079458a87f8824702145e9807b009a369c0918de7085a329c00c92df0d9236820c7c07b009a46346d3417180f601346d38171231a35120b8c08517a601346d3841507f620143f8864b0f461f9c61e8da10afe09cc96c8c8b0496332a042c171010a302a0b8c04d1b4e01ec0c7806b021a074432585ba810b01346d380851aee2fcc6a2827102e2322a0e8c10d1282002c06b418f8402063c6b2804d1b4e2fcc6a292750fea1ffc0428d7702e2100460593f9199502160268da717e635140268da708fa11ac042407b809a369c03d82551aed02166c585cb1b2d01ee0268da700f636841f683e10afe190c5e98d6503ca1fd43ff92d90802332a03dc1d1181601ec5e983e327f235946658083a4ea42ac200407b8106322c03d8ccb08024834402407b8106322c0ec8d450afa0744605804d1b4e080c27b81a70096343402b82f70be601ec04241d983a2302c02690ad1b4d07460418c8b009a369c0b88d4517e60f741f38bd31aca36849e4927482e315f43fd40838a46020c21c8aaf009a369c2c3840b1aee2bf4605841503b1020e2948525157201346d3858708162bf46058083162235dc1388bd30a5214349788d97229a015c686841902e227b2041c5290a462aea026c04d03a235dc47a8d450106322c0488c0b084210b42948aaa83a3020c645827d1a8a15d43fd841303a2302c3ff87eb0f66044c277805684fb01340418d67191501366b2804d17a6020c100c271191501360418c8b0a52149c02f83c10fea1ffc1008c0b009a07440488d76809b020c6458201181601348538d44840314a4293805f07821d4c3f38083191600bc0e581d990ae35120e5c5752141020e0e58c0b010607620e5c0831a8a072c3cc81130fe207446bb87a10f5e316c20e8d9700b6220c43141e58a52149c9e741d188264f4a0e5c1cb006615dc83e4083839600cc2bb81d1181643348b98da10a521d4c96580831ac907460e88d831b4107460e58529193a1e643a987f125960ff46b288f51aed072e5e981cb181607440ecc1f71a8907460e58c0b007215dc1f58da103a235dc47a8d6503b209ac65341d98b2214a4293806320fa2b241e341d18396302c29483fd27b620120e5c1cb243e35120e5c1cb081e35da0e5c5290a4a175420983f9255e20120e2c29d10a907068328a7083771c34336419386023d6a0c8cf2f08423cea0b3c1130a3d056e349827c81d32df422f40b980162b0204dc6450b310236451933f172d01be10b8782801701bc005809722dd01be03781430282002c22191e5043a0054011820102be05740b081790c26023404d81d503a214ec5ca870705720dcc21c834101722d846148d2e811b47245cc88570119026e0378683001605e448e815f0402050c22191e5002a0ae404d90a30a9e16043fe849d096629cc7e08ac51295026e00a821d0016110c0af806f0d060ae448e80230286184c0ae820123ca183c04d8d691f822b1407481d30ccd03a6037868323ca057c10e800b002a110c307820102ba008c0a18613123a0ae404d8d691f822b140b08c7325ee23e41d9409b8b1a02dc1428ac51626227c521408d8a9623ba037c8cb0017002c10e809b0402060400a802300ca242c387808d03aa1a0c28784d525ee074c038806f23ca4e4c074823303b103a643c8af4813701bc005808d013601f428784d5043a1734431409b802a008c007801902ba072c47d408d8016022c005821d002a15e4038853b0e163afc5ca8023011a01f40c085db02b6010c48f802b086e02ac0b3407d802a008c0a18179059101c610e80150046080403280e900f901be8fa800b843a002c0378071271e4fdc40f83b90a96187a038c21d002a002c2bc806f085a3afc8f2860f00e22a6c099855b24aa05841ef93f680e301bc10e8c6d03061e9c8c2861f164609e2037c00b00de2d6c10e853b0e1600542bc9191086e) (ReplayFast.packedGroup 6 0x13403384811ff5019e03383e707d20f747ff8dfb015a215c79e40ad809a05cc7f3805f048a24941dd876505de1d4c9fe826f1fe9019e033921f1bf5019e6c18079231a4004026817303061ab44f289eb0c9a3fd40cf91ab1d16106c730404d809a22647678067015a3b6c325852b10ae118402b40ad91323b3c0568067009a09140a98e210226015c815846082a73b642b5804d11323b3c90f80391b82327423687990f421e743f88773039a0efc769819f0c9a3b52033c8991b063b3a030c3e300cd01360268edb07b238841268ecf007601840a98ed903961fa43ab857504ce3abc2c9823b0b65054e1398060809b018423a80610b0e102c769828d1b8217c41ec8e21049a3b3c76b8c27091a02849dd87ef0eea06b43f387f10f4a15bc01d841f0b2601743c8919f2586096426883ab0e5e03d40a986810c3201340f685d907fd093642b80619dae018423e8ece80c30f647108ea31dae105c76d81691da623d476880610c56193c76c921f059a3702030c4171db63a8c1ec8e211dae09340b48ed311ea3b448ef87990ea60b1476c921f1b82474c96580f300c10b1620b8edb1d460f647108ed7049a05a476988f51da20e7c8ef87990f4a1d4c2bb823504da4ea41f58eaf00263704864859712ea0b149c292c8858b0c2485885d7258e1e5c19c82c50ca60b6c75d4417a31a093675184171b82093476783e71db215c4236424d9d460f64710824d1dad11b61f383dd08d9105e1ec8e211d460a341f48edb03ee3b3a1ecc9c92356013c76991731db23b5c1f483dd1b82060c768849f00ae1ab434d849d24ba12448568edb082e1b444f883d91719127e8b98ed907ba3b441f48dc1093a4ff492e8ed5092203a224ed1731db20fa46e087f90f463274056c8571d45013e056804f21d912361338eae88eb09cc76c428d84e22fcc1468ece85130054011854b0aaa0a22146cea3003a0a342058e2126ba3b4a230c90908c111b67688cc91db100a601493fc88c33b64356925e87bf19ec02b4035807600d40208dac82730f7c09c898888bf2afc4d2833315210f6e10b8211133d0c6686783db0b4a0c62208c587172608f2202c3fb0d5a10142e783fa880b0fec39d8fa50d561a2c7a8440187d23d3a1fdcfa51919078e32781e285770aec9f840a58e520fec42c80a50d4a21a4381863087f71ca442588670c650f96113816127da0f945a543f983de226a1fbc0451016042c40c81c3014e13821f6c46317b2078209cc139027a26ea1efc139027628521ebc66510c50f1e2838441055a0adc5bd872083c7236c13c40d594ce078c4d0406f8e6601ba054c3e30152060c22183c7261d02a621d83dd07c60adc02580d101aa0adc06b80eb038e02a424c82af03e90f1e32783c708760f5c59a8558878f0f5c3a183c70d4d0f5e15b855a878f1c4434485a0872b2b741ca897a8133004400c870f01310ee62978f2e8213347c02189410386042424643b5886215421c4c2f707110ece11488d6872302ac90742a58e3218fc152918e86af26544c3832f13050d068b489e8860300547d282b885a70b4c19384a911e10b4e2968327065a12a445a404d809a4432164c04d0ebd0a76026882a84fb3fec79b82ed1f31079625d893c831f0f8c035894081a71454069920f00ca482a0b8c01501a5021e28d8aae810b127c4b784a081070adc03b860e80cf10b4035817080b7014429c86cb001611d2026c04d010e016c033848717ad019e033808700b6020c5ce83e9271d020e043805b00ce49ec600804d010630142b9938f07ba1a6c5f892c12166079202dc06701060134294804f22e6021490f83b510ae428c1ee8569188a2e8c9f5846d0d36121c6278c41182230d402d8235006647f42c8805f187619c4169408582260214236804c810b019c90f9173031e1d4c9c783dd010a2edc5e5408580ce063c3a9827d271e013c851854f228a3bbc1ee84ef22e6020c02681e51abe356c293852324ea31c434d80850f42205425e847f02de4d646aa427d80ce487c8b98527177e35fc92e8d5104070f749c7418f80ce13bc90f91730106013429385230f3220440c78bbf1b0a35fc63c869b21b612f468a816f1c71063e41a88110f32019c90f9173009e020c026938f21460f742b4854f228a3bbc0c78203010a36741258d5e8407019c02790a30ad24e3c1ee84ef026e45cc026820318e2092e34d92c0831f149c2918bcb0d3612f423f816f26b22f12042d0db17f2346c4ea924119a9019e026818f0109019603380650821080e62584ef1905063e0268203031e121c617418f84964a7c0c7424b84960132120c11311050806216858309a6360429c800083e30434981418f810e080c5f5411b825630c2043c087009a080408d8483188a4e3c69b411b83e2021c02682410906046c9c7812b04fa34b495e818f08c215743318c37240618a213ec5290baa106c1fe87f1107a09f46358c312266344a13ec3fd100a1e8c2b987588237120c2438529185e01546c1819f182247d49f58c3b1746046c64e424184964e3c243864d1881080623f804c83e3020c1018d3f010e020c0268487271e313a043c203010601340438d3f07ba0f9c6af8d9d24ea15b434d8028810f080c02685290a4e021c0f8820107ce0fa46ad8bcb00be0f043fa87ff07fa35c49f5846d08fe45e46bf8b9f1b21)) (q (ReplayFast.packedGroup 6 0x33d41c085cf15490e0625c8ad0863b12dc565420d857a2b4c54a872d041a2a1c1ad8a7085df058c55842e3877629a2170c39705710b3e17782e105f20b8a0c9cbe9156502d605a800b008e064c37a82711b69064e1a580b5845e1d3429d868322e21a0c73f8e5704e602d402a82b3056a1ab40c991e51f362a9c6c382931491064e42282da816b215c21c827304e208bc3a6853b0d06395c73f824507de1ab41678193016a133443142cf84e61ab4167837500990b3e4d18e7f056a0b1c15e91e505b604ec0e040b5816a0b3a0d0c20b017e0682180c7a71b6a0eca0c9c37f13b647bc358819285d301f4465428f80fa0874461414b80fa176a0a1c53d028503c60a5807d08ce27a421a80f0828736dc7058e188283364c0a040b986020c7203ec0b90d5a01f20a0c58f0cd20992076c2e9070101f60a08143001600540118403012e022c03e80ed089902e614785cf043a025c05c4403843a02e688a80b8851f193c005828e876b12fc567436d86be0af204ac2b70129054e20d8152820b04141da407180e236d214dc68705350c4611b8310859708ac590418f86da317a086c10d031d082610482ca87ff11cc32c43fb873e166a0b6c16d08c90fae1a88b2c836713d40d942f3867a298a171c2e305f63a82170c057001a0b841774027804e0cf41798e4087b329ec1928ab2877f058c4b143bb82c6253a1cdc5f70a0a33e49b8439189fe42da1c1c2bd0a122e0a13ec27d05790d2615e8149069109f60a4827c840705cc026404986aa01241018d6e8093080c157804906aa0e0c04b88cb0476078c8bc854b0722291c1918ec687230874842858e8407080c2218383a43e3a32101c355088645f2024c04904060d541ee93c3087e29fa101c26b0406060a024c1e300924f721aacd830d590d26163804c866b0aac132432d885a360426984570a7214dc000861c834317dc0d0431585f60be4755406580860e4459880650379085630c87770efa446c428821504a609e42d5863686034574347931c85eb26541968a2e85e70b8c71842e78e8a171429042db969a3bdc243904c806b00d42a08dd1005e38da16cc3eb0d590b561e2837884fb0b1c062425984b209f2167c40716321022166c64b089e021422842c58e661cbc54a428b8e5a21b436e41c78d6e212436d41bd9176453c05581bd038e090c015828b0542119a146c94b0d5a0b9a044c719011210da123c6830e960a3a023c04700a2060a10fc183117622a402188fa82b7056c15a80810dde17020b1c0bf0579056e0ad809b0d5a26dc00b415b810209b410f409b8dde22ec372809b0c0e18140ad409b81021bbc0b180cb0b82026c04086ef02c6032c819801682c71ba43728b7b0e6d026e37788bb0512058c04d83830ee1026e04d828d0dde22cc04092d9057219bc6bc844e81370a3404d86ef1166020445d854f0c0e161c33782b9231e457413c87191bc2023c045824700560b3c20142478042091c16c42b1a63a091c121428d8512020437788bb028e032c0b1c63d1061051e2e7877081031b9404086ef0dd2051c00b844716f61cdc00a8f50828f020400b86ef088e1ba40a385550a9a177400a89e7062a273a0a3c01d1119020615b8066802f02043568017028e058c7cd80d714622a9a0b1c6ef088e10a400a8147002e0204356864b17de076c374918d0fca279c301801d266a0c5445582d50692452435e8354828f192c033401781021ab432586ef1176019c8f289e9167e0874180911502c2022c00b40818c8a019c37486e5098a15fc9318645010211540a380151e4617ea0a3c3c7028d0206377868323ca22ec356857f0102035c7cd8e51144a058c5a092d9238207ec12640818dde22ec15b81db0102463439d85fb0d12180c35088aa84c3052494d8c8d0099096619e8f2884570bd41798056843f048c3258067089e11546bc8e7f057107d605483ee83db192c049918c83b315dc7f041bf873637320cac1bf0392081a05ac457016a4df40ab8194815b0c0c1c480ac8397183422885e10df50256307809507c2021400a84f8812b025404983ef0b9e0054042930e8127215c3078093002a0f9c04284f881270f9c5f98f4f17de0f749b58335010a114448b86fb03f607cc6da849b0b1e336c65f40678396019c00a81490396019c29581f5123a02140ed8bef002a024c139889c812707641158429010a145c974801d03a2184404a843d07de07b448e8015010a47a4007801301260b6434a89b70d7a3a4a0f6c279055a07b20fac91d03b208ac21480850a2e4ba41f3931510ae242413040678396005410f801d0a56076430781d122ce24741fd81070c92019c98a88aa80cf0134431848700cd072e48e81ca810b110c1468085088a1a0c15c826b04b207d2146c28d0dde2c42146c4451cfe021422182b904d607d6221801d162235ec39f8918810b11140fa801d0c960ac458881d108162fbc0ed860d0e7e182414686ef172a14ec15c81ef03e618e490c86ad0d2e0b141ee8084858b1ab41f7808908d10a36588873f088a0074325802304b228ca042c6df0109096622281f50d5a072a11dc0970f4d07d6322857f03ea111496c8b4104762e5429d81f3049b0ae413686228477111432285cf039507d6322873f0c1d07b6075849703e9072e580860e835b037407f90f32479054e2bb817a815b) (ReplayFast.packedGroup 6 0x82c0c68617036a1e2484e416d809606f2038c16d012e01c20b6c2b50c9e1ab40ec816b13c205b421d82b700f207740a18abf035a258a0eec2af02da10ec0b582b7054e01e495287e10efa295c0f2814283b30ad4646864f0ca20ad40b593df1f720b4a0a1c16b159a2a4c39982b700f205b4643843b028506b610c91e710e901c60b6816b1b0208cc03e807107f2185459f416d82d627a43278f2702d7487c327816b08860ad4356810682d7110c21f82b5056e193c13882af058a192c0b591ef153505ae15b83f1151a255454e8a53042e051e0d692392705050e549895f114e2aea09dc05303b9045605f91e08227099c18b4107820e044c59f4107822a041c1578a52822b0adc4aa41078c9610fc81982b7151a2a745538733151a002c0838a9b1f3647845ee877706a2313440486f71541044e0898115087e27a208ac8d10651044e08981150652192c83c8c1d217e2344219842d271e194426781331221044e194811327c50456671832882272f640b5807d068d041e1058217145503de2ab826313a9037606e80df15b5036e157928881ab192c04940ad815a0132041c6ad0b9e1ab42c083b705b2060a040c2931c22121c6e2407790c609bc07b405b802a020403b89a3096e020403b805b155d020606a80810566036c02d8015080a041c39d83c509c6044c8d68327028e22fc3b880830461044e1a8833b127501de00a805b022601dc53789ab0276013203bc0db00ee00540a48629022a107c040851100b60054204843d18fd045606d8081002a05242b280771cbd044e2af80d4820f035404082b300b600542028c8713de0bd4444836d1d250356159805b1526005415984b7133d020615980150102323448e80d48103036c03b80812002120c7f04081856e020448e884481e71c541b084f081b7025402d80150fca036c8f6857f012a0f1c02d80150b7a3c8c32040db812a0ec2040c05b0101020e1e3929c81030adc121844b032501de1aa846e80b7111454d805b23da020403b405b89d2016c22282b3002a48c47a8405b8e8a016c1568113045a110408a82b701e60d5472f91ef1442064422b84d303b20a6c06d88650e6e186c115405b8286016c22282b3002a09cc4f98f5080b7041c0a180830a6e111402a8113045a110400a91ef02da133402d8ce68287111402a82b3055a044c22080150286273c8f783f114a62a3455382071341050e222844107a630741124083888a044c08a822d273a01540a18083002a09cc52081770d4627aa103c213254a1f84406923d153905b622b84d308120c3c0ab8207003200840b64269821e3d6a057c369015d095603e8404821704841344065821601920dbc3f3036d091e1c0930483eb193c0fa4243802a17f44d1422b9c8a3ddc2108f72802f06ec00b926a8377397c12a83a68107020c2208e5f05660254546855f1545020e72f809501063602078c13b07bd01b6214868301e201b40dd881d0c52014c42b82431fd106ee078806d10ae10a4341889d01e310a43418227048e025c245406d84560acc21486830292088407884471d2639c451f826f0cd6118c61283ed0682126403681ba888f111c0f08fe8888f22ac25381df05e23a4a078c22b02920aac1108629056610a43418051173209c4078422b888e31a46c3822b08521a0c74944479196091a21ac06708a910a61ab86ac81ef0a4c07b43579612173c32785c085eb271c1ab833105e906460c88e32883f044c8f7441781de3ef2201c3d914d10f9603e87691e0d0eee03e88ae870713b41c1421b842e086c4af41d98afa07621d9cc1f08d204ac51643978bd221d21a2c34508910e0603e9098864716dc03e832283cb07944b1433b819a1b045a743378e7617e43544321829223f4026431d80fa4fda182d2710f4e187a177c99f127a22844d242c581ae156c0058940857701f42b041b7831a02fc0db92b50f0a1bf440b84ca851f01f40c1428b9a72482c37184e4825f081c0978336840b16746a74125824a3a6a0eec129242a053603e814c83731ab453941618d6e21f207ec0fd02c22d4a07ec161158603f415e800b051503f614782bb15a6077400a89611562069c10282ef04162a9421c8abd01be03f43bc8787037204f453842bb834e00544b082ef1562082c0b08ac305762b1c5528439157a037c1f980fd0efe132215dc22911990a3e0b08ac3051712a456541dd86ca29c20bfc50b1269058618e89ad02c201f40ee8323271e0f74763416183ba0c744d68161051e2b2c114921f02fd077618e89ad051e2b2c0b081dd0e9a2e5414585ad112a0f9486b88ed099d0a2e18e89ad051e2b2c53881dd15a219dc00580b5222e231413b8387008a00340a7814d05be083609588aa83bb0c744d6800b002a258454a81dd15a23b1419d8a7d14e2138c15e820b06da0c841c687e105de1e2a0eeca95063a26b400a896100160af410582c507022b4c0ee850918f619cc3ee828b0f922b1c1068a7106f204f419782bb06090e0618e89ad00160af4114801512c223348a68ac705de138c0c692b506da29c2147c28f057a13f41cb8a9510b60e0418e89ad067629f41908a70872f0ecc1cb831d135a058411384b515a2355c5c743b38d120e021cbcad309f62a941c0828f063a26b41f28a9503ba46b21c0c4b515a10a3e18e828f13590c7618e83810d12)))) (q (q (q (ReplayFast.packedGroup 6 0x3e949598089019d044e325813517de0a5c0e881db0222081c0e580ef24320f2433c40cf857607fc53940898126192c09a801d03a22fbc48e80cb0c4a102c0ed82e3022206940ff8089019e3a641e58e5b05f64bc47144089a5b6090c8bf887303f207ec0138113011107fe5c48a30834b192c09a891d05aa12d404340938c9604d400e81d1123a102c0ed82e30222024c139826d082e3ef410381fb1f4a211c88492b3034a07fc12c931d0689069615d8a73034a3a6434f8e5a85ab0b5455940938c96024c09a41e983d23eaa014c0291e7d0be6325862b1fc23e2c7978dbd1ca506560ca8b8685df089c04b911485cf23bc00083ee81234794959405b80b602420b6c05b02d9086e02d821a85c7016c21a402380b60bba00fc023003d0b8602d83208517016c145412f804604ba16cc05b05c10b3602d82cc85ab016c1df42d380460b9a162c0230a410aee02d82e2849b016c12641cb80b6072a15cc05b1921026602d809881a7016c069410980b60422152c05b05490ade02d8410810f016c043401b80b6006a034c02300d10ace01185668337008c0cd42ad80b619ba153c05b09350a5e0118296847b016c11e429f80461b6214dc05b054d038602d80e08533016c1ff428d80462f3a065c05b019505d602d81748507016c7cd426f80461b12132c0230e25098e02d8de48203008c080424f80462482121c0230d8508ce02d93d6833b008c0ce42318046244a116c05b128d070e02d81c2844b008c238420780b60ae20fec05b12d507ae02d89688057008c01541e580b625920eec05b129d076602d895e83af016c49e41bd80b6254a0dcc05b12c506d601184f2835b016c4a6419f80b625620c7c05b12ed063602d895c82cf016c4ad416180b6113a088c05b08a1041e02d895681af016c4bf402380b6008a04ac9bf027a2632048c3d5118a114a01fc045048d00ee09580450576493a018c1071bfa00c40f68e04806302540838dfd00624e3c0484031820e37f41ee8dff1b9e00fc6d8811100aa381c01d848705da00c204ac107031d019e0288246807f019c037811100aa00fc6e7857100ce18ac0548dff0b2202542d8883b0f46336204ac03f1b9e381c17c8dea80cf016c06b806703a6024606284871c0d019e0338e05031a044402a8e070df21a6c0c940678222192c0b3860f00ce025201fc1610122215c01f409181223804209818f90ae37f201fcdfd00b613bc01f8deb0222015413381fd1bb1063608886ac82c32bf47024111820e360c6fe41079c0e0eb42418dfc80bb01bc07e403b807215dc127879b0eae092c7034031818a04ec6ef40158ad6331c3f4875703ee00546f58dcf0bda099c6ec401582de10842b583ab00ba00542418f80802b099c0b781f70076331c3f7876d176a041c2b58421075601643f487570fce1e9485880151e8200c487a85a904ca18ac87c866e820f099c79640dda0020bb47ce407f887601be47182af04662a9c03f806f00164caa03fc2b7046606341c5810700fe01bc1a880dd0fc21df49ba84e312aa294c4f48ca30176052a037c07f046606341c581070c960adc1bc8f9b0e7a01bc088839510b6138c16a406f831a0e2c15b8f9b0466041c21f806e80ff06340c7807e81bb0e3c1c6821712f901fe03f80bb0466063415b8955154e067c529407f846606341c581070c9e192c31580dd14ce2a9c0c780551ca23cb47e98f89007201fc04f85d70f322ff426e90b1084619d40b08282831f299c1c5864b2726075c1a9818f1505037606080dd031a0e2c0eb8233020e192c15b862b1ca23cb47e98fcd02ea23a206ec0c1046606341c581070c96069c0d68bf501ba192c4eb41ad834e0304119818d0716041c325818f01bb4e4c7288f2d1fa6054c7e6406f92aa2a9c06e806e833f1ccc5ee418d856a2a320a6c747092904d602d845481d315ac017829881ab119c90a4029805207b47a5402980524e3c6c1828c80530f9c1ee8f41005220e402a8ef11e9900c614a8c39259a3c6c14f8f16805300c490f83e707ba3d040148e3500aa373c3fb880324ba4ff42488f45033e3d0c074841b076900a61f380550ad60f740148f40806303547a340299a8e015490f8dcf0052031401884c28053430c6a38f4d00aa487c6e78f2d03d600a424891451e89035623f8f4c80ab3f4402a900b00121214062405581aa0154004828c81ab04d406a9026826b487c70183dd2026017c00480c5269a215c7a44009829a380c0048135204e099c7be805d00b613bc736818d201610840bb85b8831b215c0044135a5e200260c68009262a04d20c6c45b204211fc814414d84e2487c09ac135201502563258095074a2e3c0654135826a11f481041359e923f4409a8fa105be252c0dc4135825204d4028814d1ec104d609492651cda00247a48039205215ec7e882f9049e1e643f89315201611dc80d80a3026a405c25f841524de048c7c740099cda04dc7a4902723be1e643ce8753039a06340048f8f035a07dc80541ada43e23d42ff8e032026109c02f83c1259240a4249854310ba406c0cf90208013477c3ce81cd0f3215dc01c81370012402c90f805311ea380c809839f00be40a408f85e71b1205bc810819f20364c140908fa0831b477c3ce81cd0f421dcc3cc87f10aee00e480b810f02d202842ea92d124da0ff426b8601279a) (ReplayFast.packedGroup 6 0x471c157805a81971ef42078e5301960a540608f8b01da0e8c59740ed80763f6a065c03922623e2c45c8e77016e3dcc19c87c5021601640808fda8193103c72980a10f321e947ef80b31f2a004c7f08f2f185a08d417282eb1f96013401d8fdb074619843cb837d0ba63e2c2d38bbb117203042708f73052a0a2c86483e31fad028600980cb1fc101a60358f9500ce02647978c2d1fb201a472993f91f16028483e803d009a092417283f71f9502860358e530f324acc0358fdf00ce02640098fe100e203f4316862f016617541d08f2f185a08d467b90b10f2e1fb432f865b05820a743bb80fb03b901a6035809900263f847ec85d507423e547978c2d1fbe08d467b80392102028406587990f421e743f88773039a0ff403480c925a2437c30080df0d6a082c07f862f0c5a34c43bb829d0b22196c3cb40cba3be3cba052cfdd00c23f5c1cf875b00c60292059c593014902767e58fe11fba1b5c7978fd919e60e8485e87ab2282210c19c86530f4621fc66c400380d602640098fe10dae3cbc01c8c2d1fbe4c7c00187a10f3e1e743b987d5039a032429f809d0c5e170c4828366814b09ac7b9409984e2019a041c303009901ae90f806780ce37b403581ed1bf101ae0338ded00d6215c6e6406b80d637d423f8dfa80d701ac6d780831bee37ec34d8e4b00620bfc369867d0a8a2612035c08300d637da01bc423006d020e0338d831bd901ae2bb803923be1e643f8806b1be217540b4841b02f601a438b90eb1be901ae0338ded11ea37bc8ef879b0eae15dc1258dfa80d3106c5674037835e00dc929406780ce004c6fc4067810601a41d6806680d30eb403483ad00d5019e5cc826700cd020e1d6808280d737b423e8df51bda116c44c40679bda09e4033847b1131019e13c8dd71bee164c11b8ded0aea0e742f88a2100d6026402680671bf637cc6ee84890256195c6fa8c3100621b4c87185d5078637c204cc137010722646f6406b9bf6376c6f685f1144212246fa8083009a01ac034c0691b99020e2478dec80d737cc033811b1bba03b401840699b5e07dc6f6402d80de058200fc06f02c2007c6368229001636d40c2830102ba01a415e802d00d6495404187451d8a048c57f8b7b086e09041398283004d020e57f85ab01fa2c9c5b28b6316560d941928845014901ae005801f1b6a08a4365802d001601a415e801f06021e9c114818502c231b457a874502461abc89c80b301fa2d940c78aff0e52082c1ad8b39069e22e413c402d80d208a400f81851b6a0c04636800b119a4e3c2c486cb25ee00b4356932e805b1cfc367802d0022004c0b088ab03be07442e9840d01661aac32a8d03067a29a2034c229003e36d4233830118da002c03587450106048c03488cd1e0e1b2c97b8e751156077c19e82ba80d308a400f8c6d00d61d140f580831b6a119c009800b02de3c1c2c486cb005a02646b6806902ea21147418dbb039e3a6a04cc06b0e8a02642ae854f05890266114801f001601ac762851d18da1d140f58161228a1884127406b803e31b499740699442064426f822b04da4d541288fd71caa07dc7f2401f803e13840b5827704e205c49c7816100d21ab4218812c80d309c4114800b02f2032c2b0812b271e22ac0ef833d15fd007e00f81812295007e09381fb0e1607bc03484370132007a034c04500d60674114817903de01a421685370e9a1cfc384872503f606240b8813700164e3c1c1812f02660af45478a8504124a041c9412f961e0afc182812f094507be0b5816083d70c142ce85a50d5d07a625c8a72817f140405f81e9105d06d60da82d1051904d6037813483cf1a8443141db801e0064239822904610746835871703bd072e1578134837f004c19b41a5858e0af20c0c1ef03f207ec0c085ef0f4d068e13d8534822b082c08a417d80fa087a082c3e1040102c6058810482b72c44044413182620dbc3a0910a82634794044412d802613aa091c129119d03be327824c8137372c0df408588f228b2010c22d05c10076646817d11f1004e04480130c9602141368e7f040e09dc12f808505a6178c31181f31b6a4e740ad926a8027004c32580891cfe081a009c1230226192c0098d7902c1004e1358113003a09e425982ab04ba09e412986ad0026192c07e80211ce20b7416781e701271e9c1dd40218d5a0ca45398af303d62b9410b935f0fba1f3491289bb0f4e060c03e83eb115e252a00ec2cd01de161c325808925b2076c05a823c802702240618013010a09c400e8301012627cc010866b217e279a010c73f00260214138801d060202d4325815b0a7607cc15b401d8026161c28c80130b0e192c2ae860c8027026c00982d70c96076a009c1a504da007404d86ad0c964b64094812d011202140d1818300264e8473f81e1136e00842ae85df026214ac37f4021825204b40d181830042004c15989e6834b04a40968113034606942bf8278834b022473f812d0252044c0d1864b034a09e496c85eb057106963258160834702248aa91c68137026c089c0850111026e044809b045e044a04dc08901861cfc04d41138226068c06140cb8016032a0d1c0890e7e068c04dc09b0a75068e0448bd9012627cc11489e68227192c15640cb870e0602049d2311a9e0a2410281a313cd0226325860f0c9604d4091801d123a032c37580930226)) (q (ReplayFast.packedGroup 6 0xbd40db845e810b018c8f28683004210e405b850d010a29cc059804d07ea0bd422f835f03662d52042c06323ca1a0c0108439016e1434042804d07ea0bd422f81b3012a299419889dc812b0cbc19989c2810b47943418021087206944fa92e300ef027401d8067063605cc04a401b8d5a018c8f28261016e1ab421c85390e7e479405a836b1c96033c16782ab0035018e46280b70306487c031850d0e7e079a031c34b017602dc0318719010a392c0c1827716de33d405e807714d102f600989db06fe2d646878268810b02dc009873f0de61aec04288570a7209c48c8923b07ad021604280bba43e060a042c32b00261cfc2c580130aa602141e7920307a200b2042c0130e7e021437940b780261be4009873f0de21b048f28b9506e1007e8f2801f029102ce5c88a72816347941ba8348815304f447940a7a5ca41c2052c3ad03220ee420e82411e6d00ee03c803d000611ac1d68271022600ec7f986ff1e6a025c01d8079000605240e981f71cb1015e026869f00ad028e8f2828f123a27c2045c2ed1f2d00660078019011608c2046c29500d101960058b8d151e268c06b806504260ccc21c8b79011a22141de85ab07dd005e00b81928143005c07e409d802e264a04cc0170381006e00b801a810f005c156407f802e0a9a03ec0170ca901ce00b86cc80e3005c50d406f802e2fa2034c017040d019600b8b8a80c7005c217830f0a1a0442030c36d057a2a5c1ac836515121b1c56a405b802e0442027c389062a3d9a024cc33156500d61a88034807b22640014017856a005c315805d08862a4c03f82af007a078c0de8219151e29445488253123a4e0c8728a970f761cc4412877d0a6a10647644017807a18ac02e844300fe0abc15a801704363dd402d804f03c6094c48e8049043a01f400e404984360af403081ad033e43943dc804880c30af410d8049211a1ee476481631556439452a404f86f643f442d87e10fb21df4406804f123a0182027d0fd0fc2203442d81ad033e041c027823e80c3446c2718a571d9202ec07a802f02960af40b182d5035202f455588d514aa12bc16491a521ca16d40aa83fa80b73dd4315805d08862abc1578a5b03b201fc55d803d03c6094c87287bb0efa045402cc2e90579013e91e83f1195206348e8831f03c90126411873909fa14d201ec62b00ba110c03f82b50c9e01e404b8071057a00f402481d9020e075c444850309760d440f281bf0371012632782b500fe18ac02e844300f2025c03882bd007a0a6c1578a57211a208c356829b1ade050c39c9310807b2a440de8a93151e037c07c87310d5a2a5a01cc379169e00c201bd307067e09541b94035837e2d3a00bc62b00ba005c2218ef2802f10ec01c81e3006a005c9598037063a03aa00bc017006a193c32581250876094c01e81630d5a0b5482f841b055e06b49c1819e807b00e41474017802e00d40548036802f00d4325864f04d2290401c80d10c9e0fbc00b80da807300d4327807102d64acc037809707d200e473c848508d638ac9f38e8e8073058c04381d7097612c40dc85c902cd00d6327803500de025c4d1816b155e12ec3568ab2806b238c01c80490c9e00f401a8e3d26b639e201ec64f0c9641249ad8f62806b0ad454782af00de110c01c843b0092193c31580351ea62ff452a8aab020e086c2ea8146806b00d4325864f1ada18ac0fb83af1ba61fac42781cd1e3a03042f28f58807301bc02481f4806f18ac02e88e30c9e4acc038864b07de013c087807320aa3ff470d805f1ab241ca00bc42d115a42fc1f0916b01460c62003cd83002e06ec8f781051caa09dc003826d0455001e0338e331ca615f40318d630bce1e643a984ad21ed000e001827700cd000e03580991e5e019c7ef8c2d00263f8400380031fb200dc72980b304d63dcc02c804d007200f471f82950f321f148588063106e3f5c7c580e70219016605980d300ca025c7c5825703e2027201ccfdf016617541d08c2d046a013471f879921621e5c32992b300e2081c86e8221014e02ac7c587ed067219b201bc00300ce01ac04c801321023f847ec85d5000e3cbc6168fdf04d64c7c0a98bfd11d63dcc3cc820b0b261e943f883fd1a6221d402c91372191000e003806b00ce02640098fe11e5e30b47ef840f1ca600e40018f8b0bae00dc058805b04d64c7c7b982f90f321e742c9820721620d7402c8afb1f963f5c19c839905b22dbc1f1842d07a61aca02dc0131fc2175c2078e531e5e30b47ef81bb00c23f5c2c88059873e00e4135931f1ee61e64031831121621e9408f825b0ca62bec08c8309259d00de0098fe10bae103c729809f1e5e0a541618280800701ac04c8f2f00ce103c7298039000e30b47ef88b901824b747b982951f96164c3e280631fae0f8c1968fdd037606c4001400780d6019c04c80131fc23cbc6168fdf1f2a01a42078e5300720164022804d05d645d43cc87a10f4a1dcc01b8f8b117203047b982950b261f1486480071fae0f8c1968fdd0376432a01bcf2f081e394c0098fe11f2a0164022804d05d645d43d08773023a00e411a803680b3103c7298f9500263f847978c2d1fbe02843cc87a1019202cc3b987a5081e394c01c82350196013408e80591f1600de04f8037014901662078e53007222e406080b71ee60a543e290c900b23f5c01583e3085a) (ReplayFast.packedGroup 6 0x45c41d9405d80060dcc0518370808b010c1368bd9007e00f4001807d263a0cfc15c89e71b6a031c38c9218808700f4122800304f201148b583ef01ee091c021839905560cd487c8263062606540a44043807e008402181e1009f29dc4554045807a0914001827901ee00fc123800f008a0cd487c932c808b00fc02181e101c5010e1228003010e09e201fc03d02521ab45bd803f03c2237c1cc873b06f20754234403f8b9e09b45ec923121ce2d5a01ec2930006060c01e912b005900f60408003807a00840018079003e00fc19e403d800601e400f83890041000e0108079008a034c035804501a6004c0108079007a3bb4026800305fa103c4b6935a807b011406993af0212010c09f81c3007a089c72b8547167d00f602280d3275e00f2022d21f009e011400982470042009e122802700ba07dc03b403d80f232e401e404f8026008403c82450712013c0268003060607dc730406b871201aa039c2ab004901261558056804b00b448e802505de2b02012c025004608bc17791b9012e232c05a804904f20504652404980921a0c04b8db5047646e421c800b000a171c2df8377045e1d34039826e80931a0c11d80b52372002c959874d045e006c1a180c10c36100409640258e9a006c00280571346002c8a58439057a138c07080a1156a041c559804915560bbc8dc80970c32082c05a8aad14f6085433f815910ea008433a802507b217d479e84df0389015e52a80a714a6025403480990042015c117874d0046002c8dc8097087202d46da8073004e058c0d640a7812a001452f816f012a01a404c80210e9a03c42638148813b05cc00f4095812a2474529409594b612d404a8ae0813302644cc809d0036053452c84a914b5027652780991332027404a8a5b0142297c0d6800b057a068452a409d933200147d288b3057a00841a88a5b0142062c39a80a88133026425b8a5a8133006c25c8a5c812b12d452e409182ee080a047c389015902160e480d48107072c034407794520bcc6ea40639ce2008202ec33d01b9013e0278f3b01064002006c7650eda1e9441d92c30d3a0c2418584c100190166010847b07ca202c02c81291ce101661f286d480af015c1b492b280af4acc0cb84c70e0e0d3421592b3032e131c383834d015605f4155865d0aba030438486831666088401a81d302da46240008c9a806b2424010402d9346008e0508035005a008c4d5899f003626ba011c02303ae015c002805880af00d44d5402d806a00b400289aa805b015c016802303ae016615e919b1361015e01a85f7135600144d8402d8e5e075c011803500b200b44c8907500ad00b6002872f03ae008c02e899720ea00b202ec0050186075c0118163256619cc74f40598046075c01a898713be00144f18c5102fe21ac4644057855626ca011c03503ae26ac00289b1004626bc00d899f07b601641cd4023806a26ac00289b10bee015c0108683000a26c44cf8361004610e44d04057804200d44d58005136217dc33a8057133e4b84079405786a200d44d58005136217dc39482ab06d226644ce81c7061900d602b81d7043200d44d8881b0e020e4415589b1133e01661b08020806b00d420280590abe267a02cc2ab00af075c4478893006a086439a89990c32206c4d8806906de04c44d484e70d72068c4ce40358a66075c02d8135006a17dc4d882bd0752266498785330e76059449c40358a66075c0b1813500b6158c15e89990a02231c4108807084a0fc437d83c9127100b615589b4804b1cbc3938849248d0086010800514ea028453485f7004200b4532801b25ca0014533815b004a0aec9598e9e804b008400580a1005a299400d8a73000a00d40ad84390132015c4e58673134626fc2828025014e143c4e14057804200b4532801b03d100d6010800b005a299400d8a73097226ea016c38b004200140618035005a008421c8a6b0042002c01681dd014229a44cd8117063629cc26c91f8806b00840028b4f06f2026415d92b31cdd00b60ee805d0042001410b838b16162bfc9c9839a803308a485f8c6d11a21c1400c8265011e066c46b402194de008425b899b00b2299a010c02114e629bc0508735005a00d46cc835103ba02fc5344035805a0084539874702a229b2016ca65004229cc53784fd034e00b4532802114e629bc10780a109fa44d441487e3006a07f426d81be806b29942818a6e805b00d464f4021896a29ba00fc03b00cd006e05a86ad172a48c43418e7d00f600146c180e50d0a006c8a281e1059e026416d401b972a1d342e7802d275e171416286831b0601ec43181d5000a076c28e86ed0c41001600280b70a72479400f938f243e215c6c180530872006c30582a30531006e00d801f800a02dc286853923ca007c1c281490872025c48e8233081208c48dc91151b6a01442e6812d080622aa00dc00523ca487c1c2829e800b015c010804d016e006c13b8d8300c6004c39f88630102001404889db02ee268a02bc021016e006c6c180630026143429c873f23ca1c6443186a10c9206ac03d81572352276c0584021a3ca018c94d401b80c6006c010804d0d5a015c5398077009a02dc8f28683016a392c16a83891c3d01de031903280af018c00d80570043479409c401b80c602dc28684e323ca10e4356801b0d060084042827d018a02cc4fa8077012a))) (q (q (ReplayFast.packedGroup 5 0x3a473140159efe3dec00a8e46804b0a54012400380060292020c003029d00fe1438056807b000c797403780063cb201ac0031e7500ce0018306805f000c720402b80063c52014c0031e79008e0018f4c803b000c0144009800600240148f4b002a38d2007ce5100aa3f4c00a8fca80031ab40008097191a00ea000c00f0d5a0004646802104ce060c8e4854f003a00dc8ae8a7680030004002800f09f2215c1f7806904ce060c147804723920dc42a7801d050a008c106802a80470f3402d401d9b6a060c034809305520a944ea400f8002003c3568030801f09e4034825d00021ab447c84b30d9e05bc0c18093001e000c0338f3b1e3238cc11c85d7005e027c4378f2f07ba014c1918f31048e3cd41cf805f1e3e04840cc40018d5a0de4147930f0046215c1f78379051e0dcc0cb826700d2088c000801d00a24724019854b05420a1411282e6803b00b400e802680670de402891c903aa153c91687070e160ac46214023804201a413c8295096609741b9833906f20a3c3568003139a3ce479d8f190ad6175c13f87b10f5a1ebc3ab80331e5e3c841d78023097201ba019c0031e720f74798814f2581009e04e804c802300b425c8016800f12cc02b4003804201040098059004e00840018d830079000e12280030b5609e401a82ab0042001c009801100b2009a003c021000e000c122803301350046001803f0306024400840358042001c1228e71004201040098035004e001c001880b174e024a020c007048a0b3a013c007004d00fe01f80070006019c17b8dbe807b001c19e8458806b00d40108007048a39c201ac2450006360c003803500a601a403f84b30126051404288ae806732743cd87570f421dac3cc8753006615c4003833d020600f40458fe6807f0b7c175804c807b0f7403a4035848a001c1678020800f0084003813b011d00c6002930e801f012c12340078062010c01f800f00060914155826d006a001c1478c8d07da22aa018c043001e0d5c0df8021000609b42e7803d00824ab43d093930061010e01f82ab001e000c122827904ba00840f086ad007a11ac47c84831fe900fe007806d00d1001e010803d008209140098187000641f43d0803105e20bfc0338f79200224b426f81f702de036400340318ed600c42418f8108ba3f5201ec9050a62403a008c0251341003e01e8003048a00fc021826d048e003c008805d008a0aac02789d5240e02bc038814902de0092027c03d00062f6487c9171172a27c2022c03d048e004402e804304da0fb401f8045009e008202ec33f17f60a42022c043008a171c2df826d17b200f4001806900ba0b440da86231b6a) (ReplayFast.packedGroup 4 0x2400381348013247409a4007809200940b7930e800701cc000c02100560004005800515320de400182730039000e0158001001600141bc80130006060c00382670019001e010802b0002002c0028a9906f2004c0018183006e0024025801e8007008401580010016001454c837904e2025c01b86ad197100060448021005605bc04680011b0609d413b826d030e060c6da80830b8e173c0018a7702be274c05c803f01dd00060448021005600b404b800104760ba4465800704ce215c23d891d001a154c8c784c12286033453b800e801b11ec010885700562a6401c8055001e0054021800d0ba1001e01582e90476000404b808d004209e400380870d5a29dc01b8a991d0e0332016c6ad18cd00ae01582730046173c6c18c8d006900ae0108013007609c43568033000200c40108c8d10ae09c40198013261e10e40168027239211ec2a6802b18e6101c8f78ab300ca363c547402b991a004c15e8a9917ca00aa019cc8d13d2019c0028aa9151a26849c986e7243a05cc3e3803280771ab40108013265a00040468c8d007600dc13c8007010e004c165804100c635a40304035807a120c014402b95662ad41b18a8e8023004401a4023a65a31fc03d8a9e803f36d411485888007007c01a803d0056000c5a2401d8046120c00e4043a01a)) (q (ReplayFast.packedGroup 2 0x41a001c001000e00245ca86830042006c002800302de002c56a833122e2009a005c0010012001c002800302de004c05a801b01421ca400880010422001c00484390042006c00280a10662005c55f8177072d002600080070d06395c05a801b000a0084011800b147600bc014932f02c600641ec40078002) (ReplayFast.packedGroup 1 0x1000e001405080210d060d445ca800303ca1ca40058869109a012430c80090c69002e000800503ca006c0dc867509c6028437080098bee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27686 : (runProg 6 (evenMask 217) (s27686,get4 s27686 0) p27686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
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
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h84 h86 h88 h90 h92 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R (R Z7687 u92 92) u122 122),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z6091,Z1897,Z1897⟩,⟨(R Z2778 u22 22),Z6831,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4020,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1046 u22 22),(R (R Z5352 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6222,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3025 63),Z7006,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4560 u36 36),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5543 u36 36) u90 90),Z1307,Z1307⟩,⟨Z2363,(R Z6478 u92 92),Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z7149,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4905 u22 22) u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5809 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6664,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3403,(R Z7352 u122 122),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7727,(R u65 Z28 65)⟩,⟨(R u79 Z787 79),Z5116,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1943,Z6118,Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R Z6889 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4092,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2237 u108 108),Z6286,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3089,Z7040,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R Z5599 u102 102),Z1395,Z1395⟩,⟨Z2401,(R Z6530 u122 122),Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7216,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4942 u22 22) u36 36) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6707 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7585,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7758 u122 122),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5185,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2065 104),Z6147,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2896,(R Z6916 u122 122),Z2896,Z2896⟩⟩,⟨⟨(R Z268 u22 22),Z4180,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1242,(R (R Z5404 u22 22) u86 86),Z1242,Z1242⟩,⟨Z2300,Z6338,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7098,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z486,Z4738,Z486,Z486⟩,⟨Z1481,Z5704,Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6564,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z7239,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,(R Z4973 u90 90),Z704,Z704⟩,⟨(R Z1787 u36 36),Z6008,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,(R Z6736 u92 92),Z2684,Z2684⟩,⟨Z3559,(R Z7622 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,Z7815,(R u1 Z101 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2131 u106 106),(R Z6186 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z6981 u92 92) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4298 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,Z5504,Z1291,Z1291⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨Z3202,Z7119,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4796 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1513,(R (R Z5757 u36 36) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z6596,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3335,(R Z7289 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z723,Z5010,Z723,Z723⟩,⟨(R u104 Z1850 104),Z6050,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2732 113),Z6808,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,(R Z7650 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,Z7693,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z5083 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R Z6098 u122 122),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2800 u102 102),Z6840,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z172,Z4044,Z172,Z172⟩,⟨Z1069,(R (R Z5361 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u42 Z2153 42),(R Z6230 u122 122),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3050 127),Z7013,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z390,(R Z4580 u36 36),Z390,Z390⟩,⟨Z1341,(R (R Z5548 u36 36) u90 90),Z1341,Z1341⟩,⟨(R u42 Z2367 42),(R Z6488 u92 92),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3249 127),Z7160,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4911 u36 36),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5813 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6670 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3455,(R Z7423 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z7731 u122 122),(R u65 Z32 65)⟩,⟨(R u79 Z791 79),Z5136,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2001 u40 40),(R Z6124 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,Z6897,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z225 65),Z4108,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1181,Z1181⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6292 u122 122),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7050,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5611 u36 36),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7223,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z680,(R (R Z4947 u22 22) u86 86),Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5970,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6712 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z7591,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7766,(R u65 Z65 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z5192,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z2076 104),Z6158,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2900 88),Z6943,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1257,(R (R Z5410 u22 22) u86 86),Z1257,Z1257⟩,⟨Z2317,(R Z6346 u122 122),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z7104,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4752 u22 22) u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1495,(R Z5715 u36 36),Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z6570,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z7245,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z709,(R Z4977 u90 90),Z709,Z709⟩,⟨Z1796,Z6018,Z1796,Z1796⟩,⟨Z2690,(R Z6747 u122 122),Z2690,Z2690⟩,⟨Z3566,(R Z7632 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R Z7839 u122 122),(R u65 Z117 65)⟩,⟨(R u84 Z999 84),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6194,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2956 113),Z6986,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4308 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R Z5517 u90 90),Z1295,Z1295⟩,⟨Z2351,Z6438,Z2351,Z2351⟩,⟨Z3217,Z7125,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4816 u36 36) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,(R Z5774 u36 36),Z1529,Z1529⟩,⟨Z2541,Z6608,Z2541,Z2541⟩,⟨Z3353,(R Z7320 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),(R Z5017 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),Z6062,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),(R Z6817 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7663 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,Z7697,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z5087 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,Z6103,Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6847 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4058 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u86 86),(R (R Z5365 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z7025,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4602 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1366,(R (R Z5555 u90 90) u102 102),Z1366,Z1366⟩,⟨Z2384,Z6494,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z7171 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4917,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z5858,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6691,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7450,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7742,(R u1 Z37 1)⟩,⟨Z810,(R Z5151 u36 36),Z810,Z810⟩,⟨(R u104 Z2007 104),Z6132,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2880 u40 40),Z6904,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4126 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2249 44),Z6311,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),Z7057,(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4704,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z5652,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6546,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7229 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,(R (R Z4951 u22 22) u86 86),Z691,Z691⟩,⟨Z1754,Z5991,Z1754,Z1754⟩,⟨(R (R Z2670 u20 20) u36 36),Z6720,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3524,Z7597,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,Z7774,(R u65 Z69 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5316 u22 22) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6164,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6971 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4270 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,(R (R Z5415 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2329,(R Z6404 u92 92),Z2329,Z2329⟩,⟨Z3194,(R Z7109 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z512,(R (R Z4786 u22 22) u86 86),Z512,Z512⟩,⟨Z1500,(R Z5723 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z6579,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7251,Z3317,Z3317⟩⟩,⟨⟨Z714,Z4985,Z714,Z714⟩,⟨Z1808,(R Z6026 u122 122),Z1808,Z1808⟩,⟨Z2694,Z6754,Z2694,Z2694⟩,⟨Z3589,(R Z7640 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7851 u122 122),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u42 Z2141 42),Z6199,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2975 42),(R Z6991 u122 122),(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨Z349,(R (R Z4384 u36 36) u90 90),Z349,Z349⟩,⟨Z1299,(R Z5531 u90 90),Z1299,Z1299⟩,⟨(R u42 Z2355 42),(R Z6446 u122 122),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3224 u122 122),Z7131,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z579,(R Z4850 u102 102),Z579,Z579⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5778 u36 36),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),Z6619,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,(R Z7332 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),Z5043,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6067,Z1871,Z1871⟩,⟨Z2753,(R Z6821 u92 92),Z2753,Z2753⟩,⟨Z3642,(R Z7674 u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7710,(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z5110 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,Z6110,Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z6879,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z189,Z4078,Z189,Z189⟩,⟨Z1142,(R (R Z5372 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨Z3071,(R Z7033 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4620 u102 102),Z406,Z406⟩,⟨(R Z1389 u92 92),(R Z5577 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2397 u106 106),Z6522,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R Z7190 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4937 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1647 88),Z5882,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2621 113),(R Z6700 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R Z7574 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z7747 u122 122),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2061 104),Z6138,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2886,Z6909,Z2886,Z2886⟩⟩,⟨⟨Z244,Z4160,Z244,Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5392 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6318,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u63 Z3140 63),(R Z7081 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4732,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1447,(R (R Z5663 u36 36) u102 102),Z1447,Z1447⟩,⟨(R u104 Z2495 104),Z6556,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3274 63),(R Z7235 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,(R Z4968 u90 90),Z696,Z696⟩,⟨(R Z1762 u106 106),Z5998,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,Z6728,Z2678,Z2678⟩,⟨Z3540,Z7609,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7806,Z88⟩,⟨(R Z940 u20 20),(R (R Z5321 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2084 42),Z6174,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2926 49),(R Z6976 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4282 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5421 u36 36) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z6410,Z2342,Z2342⟩,⟨Z3198,(R Z7115 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4791 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1506,Z5748,Z1506,Z1506⟩,⟨(R u113 Z2532 113),Z6590,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7269,Z3324,Z3324⟩⟩,⟨⟨Z718,(R Z5003 u102 102),Z718,Z718⟩,⟨Z1815,Z6032,Z1815,Z1815⟩,⟨(R u49 Z2717 49),Z6768,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3614,(R Z7644 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3911 u22 22) u86 86),Z141,Z141⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R (R Z5342 u22 22) u36 36) u86 86),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u42 Z2145 42),Z6211,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2983,Z6998,Z2983,Z2983⟩⟩,⟨⟨(R Z375 u40 40),Z4462,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1303,(R Z5538 u90 90),Z1303,Z1303⟩,⟨(R u42 Z2359 42),(R Z6454 u92 92),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3228 u122 122),(R Z7136 u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z593,(R Z4862 u36 36),Z593,Z593⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5795 u102 102),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),(R Z6628 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R (R Z7342 u92 92) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,Z6080,Z1892,Z1892⟩,⟨Z2774,(R Z6827 u92 92),Z2774,Z2774⟩,⟨Z3651,(R Z7683 u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7688,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z6094,Z1911,Z1911⟩,⟨(R Z2779 u22 22),Z6836,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4028,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1048 u22 22),(R (R (R Z5353 u22 22) u36 36) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6223,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3031 63),Z7007,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4568 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1308,(R (R Z5545 u36 36) u90 90),Z1308,Z1308⟩,⟨Z2364,(R Z6480 u92 92),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z7150,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4907 u90 90),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5810 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2571 113),Z6666,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3417,(R Z7411 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7728,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R Z5117 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1944,Z6119,Z1944,Z1944⟩,⟨(R u127 Z2847 127),Z6890,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4098,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5378 u22 22) u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2238 u108 108),Z6288,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),(R Z7041 u92 92),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z429,Z4676,Z429,Z429⟩,⟨Z1397,Z5604,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6532 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z7217,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5959,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6708 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z7587 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z7763,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5186,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2073 104),Z6148,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2897 104),Z6919,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z269,Z4184,Z269,Z269⟩,⟨Z1247,(R (R Z5405 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2303,Z6339,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z7099,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,Z4740,Z496,Z496⟩,⟨Z1482,Z5707,Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R Z6566 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),Z7240,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z705,(R Z4974 u90 90),Z705,Z705⟩,⟨(R Z1788 u36 36),Z6014,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,Z6737,Z2687,Z2687⟩,⟨Z3561,Z7627,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R Z7816 u122 122),(R u1 Z104 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2133 u106 106),(R Z6188 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z6982,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4300 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,(R Z5510 u90 90),Z1292,Z1292⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨Z3203,Z7120,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4797 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R (R Z5759 u36 36) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z6598 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3341,Z7290,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z726 15),Z5011,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1851 104),(R Z6054 u92 92),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2733 113),Z6810,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R (R Z7651 u92 92) u122 122),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,Z7694,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5084 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R Z6099 u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2801 u86 86),Z6844,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z175 84),Z4048,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1070 u86 86),(R (R Z5362 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2154 42),(R Z6231 u122 122),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3051 127),Z7014,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4584 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,(R (R Z5550 u36 36) u90 90),Z1343,Z1343⟩,⟨Z2368,(R (R Z6490 u92 92) u122 122),Z2368,Z2368⟩,⟨(R u127 Z3250 127),(R Z7162 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4912 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5815 u102 102),Z1606,Z1606⟩,⟨(R Z2593 u122 122),(R Z6671 u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3456,(R Z7424 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R Z7732 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R Z5138 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2002 u40 40),Z6128,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,Z6898,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),Z4112,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6298,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),Z7051,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z5615 u36 36),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6538,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7226 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R (R Z4948 u22 22) u86 86),Z682,Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6713,Z2647,Z2647⟩,⟨Z3517,Z7593,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R Z7767 u122 122),(R u65 Z66 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5313 u22 22) u86 86) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6159,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6959 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4259 u22 22) u86 86) u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1259,(R (R Z5412 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2319,(R Z6347 u122 122),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7106 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4754 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1496,(R Z5716 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2525 113),Z6571,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7246,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z4978 u90 90),Z710,Z710⟩,⟨Z1797,Z6019,Z1797,Z1797⟩,⟨(R u84 Z2691 84),Z6751,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3572,(R Z7633 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R Z7842 u122 122),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6195,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2958 113),Z6988,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4310 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R Z5518 u90 90),Z1296,Z1296⟩,⟨Z2352,Z6442,Z2352,Z2352⟩,⟨Z3218,Z7126,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),(R Z4825 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,(R Z5775 u36 36),Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z6614,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7322,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R Z5019 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1860,Z6063,Z1860,Z1860⟩,⟨(R u113 Z2744 113),(R Z6818 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R Z7664 u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7702,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z5104 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,Z6104,Z1930,Z1930⟩,⟨(R (R Z2805 u86 86) u102 102),Z6860,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4059 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1075,(R (R Z5369 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u44 Z2191 44),(R Z6246 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),(R Z7026 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4604 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,(R (R Z5558 u90 90) u102 102),Z1381,Z1381⟩,⟨Z2390,Z6495,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z7172 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4918,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z5864,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6694,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7567 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7744,(R u1 Z38 1)⟩,⟨Z811,(R Z5159 u102 102),Z811,Z811⟩,⟨(R u104 Z2009 104),Z6134,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2881 u24 24),(R Z6905 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2252 44),Z6312,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3124,(R Z7067 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4708,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R Z5653 u36 36),Z1413,Z1413⟩,⟨Z2454,Z6547,Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R Z7230 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,Z4962,Z693,Z693⟩,⟨(R (R Z1759 u102 102) u106 106),Z5992,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6721,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3525,Z7599,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,Z7791,(R u65 Z70 65)⟩,⟨Z917,(R (R (R Z5317 u22 22) u36 36) u86 86),Z917,Z917⟩,⟨(R u104 Z2081 104),(R Z6166 u122 122),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2912,(R Z6972 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4272 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z5416 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨Z3195,(R Z7110 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4788 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1501,Z5739,Z1501,Z1501⟩,⟨(R u113 Z2529 113),Z6580,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7254,Z3318,Z3318⟩⟩,⟨⟨Z715,Z4987,Z715,Z715⟩,⟨Z1812,(R Z6027 u122 122),Z1812,Z1812⟩,⟨Z2700,Z6761,Z2700,Z2700⟩,⟨Z3595,(R Z7641 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R Z7852 u122 122),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2142 42),Z6202,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2977 42),Z6993,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z353,(R (R Z4388 u90 90) u102 102),Z353,Z353⟩,⟨Z1300,(R (R Z5532 u36 36) u90 90),Z1300,Z1300⟩,⟨Z2356,(R Z6448 u122 122),Z2356,Z2356⟩,⟨(R Z3225 u122 122),Z7133,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4855,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5781 u36 36),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z6622,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z7333 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),Z5045,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,Z6070,Z1873,Z1873⟩,⟨Z2756,(R Z6823 u92 92),Z2756,Z2756⟩,⟨Z3644,(R Z7676 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7720,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z5111 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,Z6111,Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z6881,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R Z4084 u36 36),Z194,Z194⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5373 u22 22) u36 36) u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,Z6270,Z2231,Z2231⟩,⟨(R u44 Z3085 44),Z7034,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4628,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1390 u92 92),(R Z5583 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2398 u102 102),Z6523,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3258 127),Z7191,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u92 92),Z5954,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2622 113),Z6702,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7575 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7755,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2062 104),Z6139,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2888 104),Z6913,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z247,Z4168,Z247,Z247⟩,⟨Z1235,(R (R Z5393 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u44 Z2261 44),Z6326,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3151 127),(R Z7095 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4733,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1452,(R Z5666 u36 36),Z1452,Z1452⟩,⟨(R Z2503 u108 108),Z6558,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3291 127),(R Z7236 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,(R (R Z4969 u36 36) u90 90),Z697,Z697⟩,⟨(R (R Z1763 u102 102) u106 106),Z6000,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2681,Z6729,Z2681,Z2681⟩,⟨Z3542,(R Z7611 u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R Z7807 u122 122),(R u1 Z89 1)⟩,⟨(R Z941 u20 20),(R (R Z5323 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2095,Z6176,Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R Z6978 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4290 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1287,(R Z5465 u36 36),Z1287,Z1287⟩,⟨Z2343,Z6412,Z2343,Z2343⟩,⟨Z3199,(R Z7116 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4793 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1507,Z5749,Z1507,Z1507⟩,⟨(R u113 Z2533 113),Z6591,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7270,Z3325,Z3325⟩⟩,⟨⟨Z719,Z5006,Z719,Z719⟩,⟨Z1817,Z6034,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6781 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7646 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z146,Z3976,Z146,Z146⟩,⟨Z1023,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1023,Z1023⟩,⟨(R u42 Z2146 42),Z6212,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2984 42),Z6999,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4516 u36 36),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R Z5540 u90 90),Z1304,Z1304⟩,⟨(R u42 Z2360 42),(R Z6455 u92 92),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3229 u122 122),Z7142,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z602,(R Z4864 u36 36),Z602,Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6660,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7343,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5075 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,Z6086,Z1893,Z1893⟩,⟨(R Z2775 u22 22),(R (R Z6828 u92 92) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,(R (R Z7684 u92 92) u122 122),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7689,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R (R Z5080 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z6095,Z1912,Z1912⟩,⟨Z2781,Z6837,Z2781,Z2781⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4032,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1063,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1063,Z1063⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6226,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u127 Z3045 127),Z7010,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4572 u36 36),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1311,(R (R Z5546 u36 36) u90 90),Z1311,Z1311⟩,⟨(R u42 Z2365 42),(R Z6482 u92 92),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3247 63),(R Z7151 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4908,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5811 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6667,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,Z7413,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7729 u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z5125,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1948 u40 40),Z6120,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2850 127),Z6891,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4100,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2240 u108 108),(R Z6290 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,Z7042,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5606,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6534,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7219,Z3264,Z3264⟩⟩,⟨⟨Z669,(R (R Z4944 u22 22) u86 86),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6710 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7764,(R u65 Z63 65)⟩,⟨Z864,Z5188,Z864,Z864⟩,⟨(R u104 Z2074 104),Z6155,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2898 88),(R Z6920 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z270 u22 22),Z4188,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1248,(R (R Z5406 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2304,Z6342,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z7101,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4747,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1490,(R (R Z5708 u36 36) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6567 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7242,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z706,(R Z4975 u90 90),Z706,Z706⟩,⟨(R Z1789 u36 36),Z6015,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2688 84),Z6738,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3563,(R Z7629 u122 122),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7817 u122 122),(R u65 Z115 65)⟩,⟨Z969,(R (R (R Z5329 u22 22) u86 86) u90 90),Z969,Z969⟩,⟨(R Z2134 u106 106),Z6190,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z6983,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4302 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1293,(R (R Z5511 u36 36) u90 90),Z1293,Z1293⟩,⟨(R u42 Z2349 42),Z6428,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3211,Z7122,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4798 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,(R (R Z5760 u36 36) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R Z6599 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R Z7291 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5012 u36 36) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1854,(R Z6056 u92 92),Z1854,Z1854⟩,⟨(R u113 Z2738 113),Z6812,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7658 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,Z7695,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R (R Z5085 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),(R Z6100 u122 122),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6845,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z177 84),Z4052,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1071 u86 86),(R (R (R Z5363 u22 22) u36 36) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2155 42),(R Z6232 u122 122),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3056 127),(R Z7015 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4588 u36 36),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1350,(R (R Z5553 u90 90) u102 102),Z1350,Z1350⟩,⟨Z2377,(R (R Z6491 u92 92) u122 122),Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7167,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4913,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R Z5816 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R Z6672 u122 122),Z2594,Z2594⟩,⟨Z3458,(R (R Z7433 u92 92) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7733,Z35⟩,⟨(R u79 Z793 79),Z5144,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2004 104),Z6130,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2860,Z6899,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6302 u92 92),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z7052 u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5623 u102 102),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6539,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7227 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z686,(R (R Z4949 u22 22) u86 86),Z686,Z686⟩,⟨Z1712,(R Z5982 u92 92),Z1712,Z1712⟩,⟨Z2652,Z6714,Z2652,Z2652⟩,⟨Z3519,Z7594,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7768 u122 122),(R u65 Z67 65)⟩,⟨(R Z888 u20 20),(R (R Z5314 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6160,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 Z2902 104),Z6968,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z275,(R (R Z4262 u22 22) u86 86),Z275,Z275⟩,⟨Z1260,(R (R Z5413 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2326,(R Z6348 u122 122),Z2326,Z2326⟩,⟨Z3175,(R Z7107 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4784 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1497,(R Z5719 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6572,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R Z7247 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,Z4980,Z711,Z711⟩,⟨Z1798,Z6022,Z1798,Z1798⟩,⟨(R u84 Z2692 84),(R Z6752 u92 92),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3575,(R Z7635 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,Z7849,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6196,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u42 Z2968 42),Z6989,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4340,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,(R Z5519 u90 90),Z1297,Z1297⟩,⟨(R u42 Z2353 42),Z6444,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3219,(R Z7127 u122 122),Z3219,Z3219⟩⟩,⟨⟨Z562,Z4827,Z562,Z562⟩,⟨Z1536,(R Z5776 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z5021 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1863 104),Z6064,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),(R Z6819 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7665 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7706,(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z5105 u36 36) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,Z6106,Z1931,Z1931⟩,⟨Z2806,Z6861,Z2806,Z2806⟩⟩,⟨⟨(R u84 Z186 84),(R Z4068 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,(R (R Z5370 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u44 Z2197 44),Z6250,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3063 127),Z7031,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4616 u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,(R Z5561 u90 90),Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u106 106),Z6511,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R Z7176 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4919,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),Z5868,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2606 49),Z6696,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3465,(R Z7568 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7745,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),Z6135,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6906,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4152 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6314,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u63 Z3127 63),Z7069,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4716,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1416 u20 20),Z5659,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2478 u40 40),Z6548,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7232 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z694,Z4965,Z694,Z694⟩,⟨(R (R Z1760 u102 102) u106 106),Z5994,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6723,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3536,Z7601,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,Z7794,(R u65 Z71 65)⟩,⟨Z934,(R (R (R Z5318 u22 22) u86 86) u102 102),Z934,Z934⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6168 u122 122),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6973 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1283 u90 90),(R (R Z5417 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,Z6407,Z2338,Z2338⟩,⟨Z3196,(R Z7112 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,Z5745,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6587,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7255,Z3319,Z3319⟩⟩,⟨⟨Z716,Z4989,Z716,Z716⟩,⟨Z1813,Z6030,Z1813,Z1813⟩,⟨(R u49 Z2706 49),(R Z6763 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,(R (R Z7642 u92 92) u122 122),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1012 84),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u42 Z2143 42),Z6204,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2978,Z6995,Z2978,Z2978⟩⟩,⟨⟨Z354,(R Z4420 u90 90),Z354,Z354⟩,⟨Z1301,(R (R Z5533 u90 90) u102 102),Z1301,Z1301⟩,⟨Z2357,(R Z6452 u92 92),Z2357,Z2357⟩,⟨(R Z3226 u122 122),Z7134,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u44 Z583 44),Z4857,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1550 u86 86),(R Z5784 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2547 49),Z6624,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R Z7339 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),Z5052,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1874,Z6072,Z1874,Z1874⟩,⟨Z2764,(R Z6825 u92 92),Z2764,Z2764⟩,⟨Z3645,(R (R Z7677 u92 92) u122 122),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7721,(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R Z5112 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1941,Z6112,Z1941,Z1941⟩,⟨(R u127 Z2837 127),(R Z6882 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4086 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5374 u22 22) u36 36) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,Z6272,Z2235,Z2235⟩,⟨Z3086,(R Z7035 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),Z4640,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1392 u92 92),(R Z5589 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6526,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3259 127),Z7199,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4940 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5955,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6703,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7576 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,Z7756,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5178,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2063 104),Z6140,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2889 88),Z6914,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z249,Z4172,Z249,Z249⟩,⟨Z1236,(R (R Z5394 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6328,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3152 127),Z7096,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4735 u22 22) u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1470,(R Z5671 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6559,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R (R Z7237 u92 92) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,(R (R Z4970 u90 90) u102 102),Z702,Z702⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u84 Z2682 84),Z6731,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3553,Z7619,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z7812,(R u1 Z91 1)⟩,⟨(R u84 Z948 84),(R (R Z5325 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2099,Z6182,Z2099,Z2099⟩,⟨(R u49 Z2929 49),(R Z6979 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4292 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1289,(R Z5469 u36 36),Z1289,Z1289⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,⟨Z3200,(R (R Z7117 u92 92) u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4794 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,Z5752,Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6594,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7282 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z721,Z5007,Z721,Z721⟩,⟨(R u104 Z1845 104),Z6040,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2727 113),(R Z6806 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R Z7648 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3980,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,(R (R Z5349 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6218,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z2987,(R Z7000 u122 122),Z2987,Z2987⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4546,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R Z5541 u90 90),Z1305,Z1305⟩,⟨(R u42 Z2361 42),(R Z6456 u92 92),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3232 63),(R Z7144 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4866 u36 36),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6662,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z7350,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5076 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,Z6088,Z1894,Z1894⟩,⟨(R Z2776 u22 22),Z6829,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3663,(R Z7685 u92 92),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,Z7691,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R Z5082 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6096,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,(R Z6838 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4040,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1064,(R (R Z5360 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6228,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u127 Z3049 127),Z7012,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4576 u36 36),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1314,(R (R Z5547 u36 36) u90 90),Z1314,Z1314⟩,⟨(R u42 Z2366 42),(R Z6486 u92 92),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3248 127),Z7159,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4910,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5812 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),Z6668,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,(R Z7422 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7730,(R u65 Z31 65)⟩,⟨(R u79 Z790 79),Z5134,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1977,(R Z6121 u92 92),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6893,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1167,Z1167⟩,⟨Z2241,(R Z6291 u122 122),Z2241,Z2241⟩,⟨(R (R Z3118 u108 108) u122 122),Z7043,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,(R (R Z5608 u36 36) u102 102),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7221,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R (R Z4946 u22 22) u86 86),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6711 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7589,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7765 u122 122),(R u65 Z64 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z5189,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 Z2075 104),Z6156,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2899 104),Z6921,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4254 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1256,(R (R Z5409 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2316,Z6344,Z2316,Z2316⟩,⟨(R u127 Z3164 127),Z7103,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4749,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1494,(R Z5713 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z6568 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z7244,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,(R Z4976 u90 90),Z708,Z708⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨(R u84 Z2689 84),Z6745,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3564,(R Z7631 u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,Z7837,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2135,Z6192,Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6984,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4306 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z5515 u90 90),Z1294,Z1294⟩,⟨Z2350,Z6436,Z2350,Z2350⟩,⟨Z3212,Z7124,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),(R Z4815 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1526 u22 22),(R Z5762 u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2540 113),(R Z6600 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z7292 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R Z5015 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1856 104),Z6058,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),Z6814,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R Z7659 u92 92) u122 122),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z7696 u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z5086 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6102,Z1923,Z1923⟩,⟨(R (R Z2803 u86 86) u102 102),Z6846,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4057 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1072 u86 86),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2156 42),Z6234,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3057 127),Z7024,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4600 u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,(R (R Z5554 u90 90) u102 102),Z1364,Z1364⟩,⟨Z2378,(R (R Z6492 u92 92) u122 122),Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z7169 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4916,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1628 u24 24),Z5837,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),Z6690,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7441,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R Z7740 u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z5146,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2006 104),Z6131,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2870,(R Z6900 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2248 44),Z6310,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7056 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4700,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5646,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7228 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R (R Z4950 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1735 u36 36),Z5990,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6719 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R Z7596 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7773,(R u65 Z68 65)⟩,⟨(R Z889 u22 22),(R (R Z5315 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6163,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6970 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z284,(R (R Z4266 u22 22) u86 86),Z284,Z284⟩,⟨Z1273,(R (R Z5414 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2327,(R Z6402 u92 92),Z2327,Z2327⟩,⟨Z3177,(R Z7108 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1499,(R Z5721 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6578,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,Z7249,Z3316,Z3316⟩⟩,⟨⟨Z712,(R Z4981 u36 36),Z712,Z712⟩,⟨Z1799,Z6024,Z1799,Z1799⟩,⟨(R u84 Z2693 84),Z6753,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3585,(R Z7637 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R Z7850 u122 122),(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6198,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z2972,Z6990,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z346 79),Z4352,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R (R Z5522 u36 36) u90 90),Z1298,Z1298⟩,⟨(R u42 Z2354 42),(R Z6445 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3223,Z7129,Z3223,Z3223⟩⟩,⟨⟨Z565,Z4836,Z565,Z565⟩,⟨Z1542,(R Z5777 u36 36),Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6618,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3373,(R Z7331 u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z742 79),(R Z5027 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1868 u108 108),Z6066,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2750,(R Z6820 u92 92),Z2750,Z2750⟩,⟨Z3641,(R (R Z7666 u92 92) u122 122),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7709,(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R (R Z5106 u90 90) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,Z6108,Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z6878,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z187 84),Z4072,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1141,(R (R Z5371 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨Z3068,Z7032,Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4618 u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1388 u92 92),(R Z5573 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6520,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z7177,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4920,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1646 88),Z5871,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2610 49),(R Z6699 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7569 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7746,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z6136,Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z6907,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4156 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5391 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6316,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u63 Z3128 63),Z7079,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4720,Z459,Z459⟩,⟨(R Z1418 u20 20),Z5661,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u104 Z2494 104),Z6555,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3273 63),(R Z7234 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z695,(R Z4966 u90 90),Z695,Z695⟩,⟨(R Z1761 u102 102),Z5995,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6727,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3539,(R Z7604 u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R Z7795 u122 122),Z87⟩,⟨Z935,(R (R Z5319 u22 22) u86 86),Z935,Z935⟩,⟨Z2083,Z6170,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6974 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5418 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,Z6409,Z2339,Z2339⟩,⟨Z3197,(R Z7114 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,Z5746,Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6588,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7256 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z717,(R Z5002 u36 36),Z717,Z717⟩,⟨Z1814,Z6031,Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6767 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7643 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5341 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u42 Z2144 42),Z6210,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2981 42),Z6997,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z364,Z4426,Z364,Z364⟩,⟨Z1302,(R Z5536 u90 90),Z1302,Z1302⟩,⟨Z2358,(R Z6453 u92 92),Z2358,Z2358⟩,⟨Z3227,Z7135,Z3227,Z3227⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4859 u36 36) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5788 u36 36),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),(R Z6627 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z7341 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z5054,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1879,Z6078,Z1879,Z1879⟩,⟨Z2767,(R Z6826 u92 92),Z2767,Z2767⟩,⟨Z3649,(R Z7682 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R Z7722 u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R Z5114 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1942,Z6117,Z1942,Z1942⟩,⟨(R u127 Z2840 127),Z6884,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4088 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2236 u108 108),Z6280,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7036 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4644,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R Z5598 u36 36),Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u106 106),Z6528,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z7215 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4941 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5956,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6706 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R (R Z7577 u92 92) u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7757,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5183,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2064 104),Z6146,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6915,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z262,Z4176,Z262,Z262⟩,⟨Z1239,(R (R Z5395 u22 22) u86 86),Z1239,Z1239⟩,⟨Z2295,Z6336,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7097,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z480,(R Z4737 u90 90),Z480,Z480⟩,⟨Z1478,Z5700,Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6563,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),Z7238,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z703,(R Z4971 u90 90),Z703,Z703⟩,⟨(R Z1786 u36 36),Z6007,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2683 84),Z6735,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3557,Z7620,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7813,(R u1 Z92 1)⟩,⟨(R u84 Z949 84),(R (R Z5326 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2130 u106 106),Z6184,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6980 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4294 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1290,(R Z5477 u102 102),Z1290,Z1290⟩,⟨Z2345,Z6418,Z2345,Z2345⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4795 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1512,(R (R Z5755 u36 36) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6595,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z7287,Z3327,Z3327⟩⟩,⟨⟨Z722,Z5008,Z722,Z722⟩,⟨Z1848,Z6042,Z1848,Z1848⟩,⟨(R u113 Z2731 113),Z6807,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,(R Z7649 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3986 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1045 u22 22),(R (R Z5350 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6220,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u63 Z3024 63),Z7001,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4556 u36 36) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1306,Z1306⟩,⟨Z2362,(R Z6472 u92 92),Z2362,Z2362⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4875 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6663,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3399,Z7351,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5077 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z6090,Z1896,Z1896⟩,⟨(R Z2777 u22 22),Z6830,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3665,(R (R Z7686 u92 92) u122 122),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27686 ok27686)
