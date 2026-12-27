import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008885487811166224) (lf 57349) (lf 57349)) (node (lf 11745452175) (lf 918834384642506806) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951382) (lf 1098983324385181746) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 1098976173398786098) (lf 3285391) (lf 3285391))) (node (node (lf 11476885643) (lf 900822184887795736) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558553) (lf 8265069196502723313736) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 1098955282677071880) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 10182836929063844724740) (lf 963856087936139292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11953832472922519257092) (lf 108858027065352) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1657395039200723052) (lf 801717703244398604) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342701)) (node (node (lf 188431) (lf 917568) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 14965588004) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315739) (lf 6174326820) (lf 16846315739) (lf 16846315739)) (lf 13423370312))) (node (node (node (lf 1335431) (lf 10469212184) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 9150593966940080570422) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 1004411581171810364) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 1098987168514752568) (lf 3375377) (lf 3375377))) (node (node (lf 112710479093893) (lf 1135017065582231576) (lf 112710479093893) (lf 112710479093893)) (node (lf 138001394393259) (lf 963882477960216652) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 6174310408) (lf 7315693605) (lf 7315693605)) (lf 3293511)) (node (node (lf 14429642887) (lf 9298077833243826683932) (lf 14429642887) (lf 14429642887)) (node (lf 118211393167559) (lf 105012756004876) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224480056519836713138) (lf 882782498953134092) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321)) (node (node (lf 1318945) (lf 136353133035596) (lf 1318945) (lf 1318945)) (node (lf 13893197967) (lf 111063492804644) (lf 13893197967) (lf 13893197967)) (node (lf 141304224719037) (lf 909830483788398628) (lf 141304224719037) (lf 141304224719037)) (lf 136352529055808))) (node (node (node (lf 2483200005) (lf 13422362648) (lf 2483200005) (lf 2483200005)) (node (lf 33538930286629) (lf 918844280247222336) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 1099000917779185732) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522847) (lf 909830486070214716) (lf 3522847) (lf 3522847))) (node (node (lf 13892706443) (lf 123152819290136) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810909) (lf 8265123242996786741326) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892553) (lf 134148203675656) (lf 1892553) (lf 1892553)) (lf 3277139)) (node (node (lf 12550627475) (lf 136351119769646) (lf 12550627475) (lf 12550627475)) (node (lf 13490512069) (lf 122604942491660) (lf 13490512069) (lf 13490512069)) (node (lf 16980549861) (lf 846758097832951828) (lf 16980549861) (lf 16980549861)) (lf 1335320)) (node (node (lf 319523) (lf 16912449648) (lf 319523) (lf 319523)) (node (lf 123159128408208) (lf 12818251814) (lf 123159128408208) (lf 123159128408208)) (node (lf 2105591) (lf 882803388063301670) (lf 2105591) (lf 2105591)) (lf 123158389456992))) (node (node (node (lf 40133852274697) (lf 918833285130780696) (lf 40133852274697) (lf 40133852274697)) (node (lf 134153036538034) (lf 981902372551442496) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827023) (lf 7248535644) (lf 1827023) (lf 1827023)) (lf 3359023)) (node (node (lf 3422724115) (lf 136349911810076) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 105012755791880) (lf 1564847) (lf 1564847)) (node (lf 68727060930637) (lf 666609713080860684) (lf 68727060930637) (lf 68727060930637)) (lf 3342685)) (node (node (lf 86322065875085) (lf 123157516910646) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 860290892853379092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 7305757411287486660628) (lf 16577650871) (lf 16577650871)) (lf 138551552344088)) (node (node (lf 10994736874783047434250) (lf 9150404814656219037748) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443400389) (lf 93464864456746) (lf 16443400389) (lf 16443400389)) (node (lf 8658067553) (lf 9002893906963499352106) (lf 8658067553) (lf 8658067553)) (lf 702640711002193936)))) (node (node (node (node (lf 548869) (lf 7896125277042280857616) (lf 548869) (lf 548869)) (node (lf 1425552) (lf 1116992771199598646) (lf 1425552) (lf 1425552)) (node (lf 8120967255) (lf 108858027065400) (lf 8120967255) (lf 8120967255)) (node (lf 3350935) (lf 945859281344233528) (lf 3350935) (lf 3350935))) (node (node (lf 1155085) (lf 113254932676632) (lf 1155085) (lf 1155085)) (node (lf 66524816023605) (lf 9150548940839411433544) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 846758097832804360) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 12147925139) (lf 7527172387765978988572) (lf 12147925139) (lf 12147925139)) (node (lf 13758963909) (lf 12818546696) (lf 13758963909) (lf 13758963909)) (node (lf 7852679251) (lf 882782497342423052) (lf 7852679251) (lf 7852679251)) (lf 3457393)) (node (node (lf 1319063) (lf 113263120072776) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601153036) (lf 122607492284452) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846119099) (lf 882803388063301668) (lf 16846119099) (lf 16846119099)) (lf 14631067738))) (node (node (node (lf 1597579) (lf 85766202163224) (lf 1597579) (lf 1597579)) (node (lf 8929061900174174208146) (lf 963872580610555962) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 909834889686761540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 115454895603768) (lf 3195157) (lf 3195157))) (node (node (lf 918820095555379338) (lf 1008918473160097816) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9224227824150620029082) (lf 981896876469731404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2007269) (lf 93462246801416) (lf 2007269) (lf 2007269)) (lf 3244363)) (node (node (lf 1677893641) (lf 9150548916650155622428) (lf 1677893641) (lf 1677893641)) (node (lf 127008023109831) (lf 122604942196748) (lf 127008023109831) (lf 127008023109831)) (node (lf 112434676557187077582389300) (lf 909804097791148044) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3416479)) (node (node (lf 6509830173) (lf 136353267253326) (lf 6509830173) (lf 6509830173)) (node (lf 13893214409) (lf 122609640030244) (lf 13893214409) (lf 13893214409)) (node (lf 140754468946108) (lf 1098981670956531748) (lf 140754468946108) (lf 140754468946108)) (lf 1135017065582231587))) (node (node (node (lf 13221601413) (lf 14630469656) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 1135017065582231616) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718491165) (lf 108858899685446) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260709) (lf 7453376426261984362564) (lf 3260709) (lf 3260709))) (node (node (lf 1187857) (lf 1135043453861691416) (lf 1187857) (lf 1187857)) (node (lf 139100905971869) (lf 1008919573745631310) (lf 139100905971869) (lf 139100905971869)) (node (lf 136354878750920) (lf 103360267517960) (lf 136354878750920) (lf 136354878750920)) (lf 3178841)) (node (node (lf 14698373275) (lf 12080119860) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 1098955282677751820) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 6936741465019331723284) (lf 8121147479) (lf 8121147479)) (lf 107214866432024)) (node (node (lf 1466531) (lf 900815590502498350) (lf 1466531) (lf 1466531)) (node (lf 63228026183699) (lf 122608700391462) (lf 63228026183699) (lf 63228026183699)) (node (lf 2056439) (lf 6174474278) (lf 2056439) (lf 2056439)) (lf 1135043458626453624))) (node (node (node (lf 9740205143286557491204) (lf 1008905279020367896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772796967) (lf 1117015860944044096) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821409) (lf 134153237332076) (lf 17248821409) (lf 17248821409)) (lf 3309875)) (node (node (lf 10403094675) (lf 6715425576528734748700) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705601568) (lf 12818087944) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 9002677717688710758412) (lf 7584211051) (lf 7584211051)) (lf 3440993)) (node (node (lf 103914654638229) (lf 12482773050) (lf 103914654638229) (lf 103914654638229)) (node (lf 8043708269824413548682) (lf 891794096455729172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872528070710259515448) (lf 846758101054357524) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 981891931620196380)) (node (node (lf 129204361715851) (lf 1008905279020466228) (lf 129204361715851) (lf 129204361715851)) (node (lf 16376283332) (lf 860290894866645042) (lf 16376283332) (lf 16376283332)) (node (lf 8658034753) (lf 1098976173398360114) (lf 8658034753) (lf 8658034753)) (lf 109960827043856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043708236831480463376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 63225878470707) (lf 900819988549009462) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120885273) (lf 115461539381304) (lf 8120885273) (lf 8120885273)) (node (lf 3293449) (lf 891820483057057848) (lf 3293449) (lf 3293449))) (node (node (lf 9887797105876965343236) (lf 136347495432216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1531963) (lf 9298167929425630068808) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 81371108376584) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 810733704834072708) (lf 8265042150715703230492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13758931077) (lf 7248535560) (lf 13758931077) (lf 13758931077)) (node (lf 16846332147) (lf 76971988418572) (lf 16846332147) (lf 16846332147)) (lf 3178869)) (node (node (lf 1269911) (lf 13422690376) (lf 1269911) (lf 1269911)) (node (lf 13758931085) (lf 14965735460) (lf 13758931085) (lf 13758931085)) (node (lf 68727329366109) (lf 107756703383588) (lf 68727329366109) (lf 68727329366109)) (lf 16644333688))) (node (node (node (lf 1089541) (lf 1008892084880637976) (lf 1089541) (lf 1089541)) (node (lf 31339638579237) (lf 7600977394952135344186) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331868826) (lf 1004418178778546244) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3424537) (lf 134148204101688) (lf 3424537) (lf 3424537))) (node (node (lf 1140973575) (lf 981897974504865816) (lf 1140973575) (lf 1140973575)) (node (lf 35738222026805) (lf 9298167931624653324364) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449927719) (lf 97862709297160) (lf 7449927719) (lf 7449927719)) (lf 3391821)) (node (node (lf 84626873552489231146975240) (lf 1116978477548830748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 891789698409218060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905641320629) (lf 81366410887188) (lf 136905641320629) (lf 136905641320629)) (lf 3383707)) (node (node (lf 4362346513) (lf 136353804124246) (lf 4362346513) (lf 4362346513)) (node (lf 13893181585) (lf 12818677796) (lf 13893181585) (lf 13893181585)) (node (lf 1056879) (lf 107759387836452) (lf 1056879) (lf 1056879)) (lf 1008919579315667022))) (node (node (node (lf 2617319431) (lf 16912449560) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299797) (lf 1008918473160097856) (lf 64325524299797) (lf 64325524299797)) (node (lf 105181121531399715726917660) (lf 122609103241290) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3211559) (lf 9002920942854914785348) (lf 3211559) (lf 3211559))) (node (node (lf 1224996691971768328) (lf 10469507100) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138551150198940) (lf 1008923971792142422) (lf 138551150198940) (lf 138551150198940)) (node (lf 7181262891) (lf 909834881834975240) (lf 7181262891) (lf 7181262891)) (lf 3342681)) (node (node (lf 33537050976269) (lf 123157382692916) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291179273090748661770) (lf 105013292875796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130803) (lf 846758097833099284) (lf 16712130803) (lf 16712130803)) (lf 112163272884248)) (node (node (lf 10773348927598900822020) (lf 8265105211006091182126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470512453668770955282) (lf 12818546726) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023663) (lf 909834881834975270) (lf 2023663) (lf 2023663)) (lf 819734300642705424))) (node (node (node (lf 5033271307) (lf 100059853537304) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418967) (lf 7600977402648716738632) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 76968229961736) (lf 942181) (lf 942181)) (lf 3408183)) (node (node (lf 14161207443) (lf 819740898383806492) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 97862910623752) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 882782497342259212) (lf 7449731119) (lf 7449731119)) (lf 3539297)) (node (node (lf 720662262378037388) (lf 123157785346106) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1679437) (lf 945837291984273428) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 9002902902068126203924) (lf 2056315) (lf 2056315)) (lf 11678277678)) (node (node (lf 1053937981793255562) (lf 9298059832039456702516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134154513055892) (lf 1004411580500721714) (lf 134154513055892) (lf 134154513055892)) (node (lf 17249050873) (lf 882803390747803698) (lf 17249050873) (lf 17249050873)) (lf 9664593936)))) (node (node (node (node (lf 1335429) (lf 9150548910053085855760) (lf 1335429) (lf 1335429)) (node (lf 100617462112403) (lf 9150503894947532996662) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120770585) (lf 134153237332024) (lf 8120770585) (lf 8120770585)) (node (lf 3244301) (lf 1098986069003108408) (lf 3244301) (lf 3244301))) (node (node (lf 86321394720907) (lf 981894675969933336) (lf 86321394720907) (lf 86321394720907)) (node (lf 94905178124558541550600218) (lf 8043708269816829296716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 107756703219720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439)) (node (node (lf 5838921751) (lf 7896125283639350624284) (lf 5838921751) (lf 5838921751)) (node (lf 98530627489893313900199942) (lf 860268902083624972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577880243) (lf 7453331359479384997900) (lf 16577880243) (lf 16577880243)) (lf 3342709)) (node (node (lf 1237135) (lf 117661435084876) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339945998) (lf 122608700391460) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 114852675792889672658419804) (lf 7248216100) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107214598045750))) (node (node (node (lf 4630585349) (lf 12080021528) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299827) (lf 9298077849736501100602) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 107759388057668) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490077) (lf 882808888305942588) (lf 3490077) (lf 3490077))) (node (node (lf 9731956875) (lf 117655261069336) (lf 9731956875) (lf 9731956875)) (node (lf 68723570860061) (lf 8265105228598277226574) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892551) (lf 108856349229064) (lf 1892551) (lf 1892551)) (lf 3539279)) (node (node (lf 10537361555) (lf 11677466670) (lf 10537361555) (lf 10537361555)) (node (lf 4899528773) (lf 945860934504169484) (lf 4899528773) (lf 4899528773)) (node (lf 16980582645) (lf 882786895388770324) (lf 16980582645) (lf 16980582645)) (lf 1008913528579162128)) (node (node (lf 15100813469) (lf 15033303136) (lf 15100813469) (lf 15100813469)) (node (lf 15101173905) (lf 134148203995172) (lf 15101173905) (lf 15101173905)) (node (lf 974959) (lf 115455969345572) (lf 974959) (lf 974959)) (lf 1117010368419266646))) (node (node (node (lf 13355901063) (lf 1116988373152940056) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460787) (lf 963883575726948416) (lf 134702859460787) (lf 134702859460787)) (node (lf 778319) (lf 115455097012306) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 1098989367538319434) (lf 3162411) (lf 3162411))) (node (node (lf 1187981) (lf 117658213859356) (lf 1187981) (lf 1187981)) (node (lf 516151) (lf 9150593986731289870426) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 108858899480584) (lf 16846250155) (lf 16846250155)) (lf 3178845)) (node (node (lf 85835946946058649289785356) (lf 102266795671606) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129206509478091) (lf 1004400583371014164) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880279) (lf 81370034929684) (lf 16577880279) (lf 16577880279)) (lf 119859854393368)) (node (node (lf 10847144907794593103878) (lf 7379517383576880857140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309248211) (lf 122606955462698) (lf 16309248211) (lf 16309248211)) (node (lf 1958079) (lf 108858899480614) (lf 1958079) (lf 1958079)) (lf 1008885487810838544))) (node (node (node (lf 11476770955) (lf 1008906378532012056) (lf 11476770955) (lf 11476770955)) (node (lf 135252682399894) (lf 918844282663174216) (lf 135252682399894) (lf 135252682399894)) (node (lf 942115) (lf 909804095508938760) (lf 942115) (lf 942115)) (lf 3391803)) (node (node (lf 1220629) (lf 8264979100320919928860) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 105015977410568) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 76973061996556) (lf 16040911023) (lf 16040911023)) (lf 3309923)) (node (node (lf 846764701413179532) (lf 13690830912) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 59929625469003) (lf 105013293449236) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980599027) (lf 1098959680724369428) (lf 16980599027) (lf 16980599027)) (lf 12483584058)) (node (node (lf 25841409253391) (lf 8265105214304626065460) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038389123694614) (lf 122607492628530) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 909824987438334002) (lf 3187075) (lf 3187075)) (lf 810727102059282448))))) (node (node (node (node (node (lf 90117) (lf 1116971880478670864) (lf 90117) (lf 90117)) (node (lf 16040452267) (lf 927841584031465526) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 107764957872184) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 882808885621522488) (lf 3293443) (lf 3293443))) (node (node (lf 13624369291) (lf 1135009369000722456) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 9150512912042392404040) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 81366276538376) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 10182836931262867980292) (lf 1008892084880932892) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97926681079912863791333380) (lf 111057050353672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 202318730371182) (lf 7231925394598193938444) (lf 202318730371182) (lf 202318730371182)) (lf 3285391)) (node (node (lf 778255) (lf 16643981376) (lf 778255) (lf 778255)) (node (lf 59928551661581) (lf 105014769303588) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315707) (lf 882798990016725028) (lf 16846315707) (lf 16846315707)) (lf 13691543628))) (node (node (node (lf 1597575) (lf 810733698323546136) (lf 1597575) (lf 1597575)) (node (lf 6863008549520194945170) (lf 1116992771199991862) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 103360469106748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457297) (lf 111056849027128) (lf 3457297) (lf 3457297))) (node (node (lf 702640716170477700) (lf 927853678659469336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816351084699) (lf 9150548943038434689100) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 7248052232) (lf 7852564549) (lf 7852564549)) (lf 3342663)) (node (node (lf 14429905047) (lf 7896134290838605381660) (lf 14429905047) (lf 14429905047)) (node (lf 113812943986823) (lf 76972189597708) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007157) (lf 882782500026875916) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 2214830105) (lf 138552156323916) (lf 2214830105) (lf 2214830105)) (node (lf 16040714439) (lf 111057050353700) (lf 16040714439) (lf 16040714439)) (node (lf 140754468946164) (lf 945859281344233508) (lf 140754468946164) (lf 140754468946164)) (lf 1008916278633300040))) (node (node (node (lf 4630683653) (lf 13690830872) (lf 4630683653) (lf 4630683653)) (node (lf 33538930286613) (lf 963880277192015936) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057741) (lf 945864779774967878) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178789) (lf 9002920938456868274236) (lf 3178789) (lf 3178789))) (node (node (lf 11745222791) (lf 1117015860944044056) (lf 11745222791) (lf 11745222791)) (node (lf 103916399665309) (lf 981897975981359182) (lf 103916399665309) (lf 103916399665309)) (node (lf 2040037) (lf 882808885621522440) (lf 2040037) (lf 2040037)) (lf 3293523)) (node (node (lf 14698111123) (lf 138550143057966) (lf 14698111123) (lf 14698111123)) (node (lf 13490512069) (lf 105012756578316) (lf 13490512069) (lf 13490512069)) (node (lf 16980549813) (lf 882786895388786708) (lf 16980549813) (lf 16980549813)) (lf 1597464)) (node (node (lf 352291) (lf 138555109113976) (lf 352291) (lf 352291)) (node (lf 123159128375440) (lf 14965735462) (lf 123159128375440) (lf 123159128375440)) (node (lf 2105583) (lf 1098976173398310950) (lf 2105583) (lf 2105583)) (lf 1117015865977405536))) (node (node (node (lf 9739988966106397196292) (lf 927840484519739416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 134152566751380) (lf 1008923970718318656) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 14966161500) (lf 1843297) (lf 1843297)) (lf 3506479)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (node (lf 11806208975238779568160) (lf 76972189384712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429734148749317144652) (lf 666609714423037964) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3318163)) (node (node (lf 103914386186389) (lf 12214730806) (lf 103914386186389) (lf 103914386186389)) (node (lf 129206509461643) (lf 882810540257738772) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150697582724241866934) (lf 7453331363877431509012) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10940022812)) (node (node (lf 10994736881380117200906) (lf 9297978767246163886132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14161584277) (lf 122606955757610) (lf 14161584277) (lf 14161584277)) (node (lf 8658067521) (lf 846774590507515954) (lf 8658067521) (lf 8658067521)) (lf 98965710602256)))) (node (node (node (node (lf 90119) (lf 8043699229632225706000) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 1135007169977516086) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 122608834625592) (lf 6510272537) (lf 6510272537)) (node (lf 3178761) (lf 103360267518008) (lf 3178761) (lf 3178761))) (node (node (lf 15944059559947) (lf 117653516058648) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279119897) (lf 8265123239698251857992) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892547) (lf 882786895388639240) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 10537312389) (lf 7600959364060951412764) (lf 10537312389) (lf 10537312389)) (node (lf 15369576645) (lf 6376095752) (lf 15369576645) (lf 15369576645)) (node (lf 7852679219) (lf 891789696731381772) (lf 7852679219) (lf 7852679219)) (lf 3482023)) (node (node (lf 1319055) (lf 117661166649416) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601103884) (lf 4228317220) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2072701) (lf 97862709297188) (lf 2072701) (lf 2072701)) (lf 15033720928))) (node (node (node (lf 1335443) (lf 900805692213133336) (lf 1335443) (lf 1335443)) (node (lf 8929061901273685835922) (lf 1008908577555349562) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 115455969345592) (lf 3277077) (lf 3277077))) (node (node (lf 918820095555379332) (lf 112157702848536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9224227824150619963546) (lf 9298140910026889052236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876165) (lf 97860293378056) (lf 1876165) (lf 1876165)) (lf 3260747)) (node (node (lf 3825410069) (lf 8265123215508996046876) (lf 3825410069) (lf 3825410069)) (node (lf 118211393151111) (lf 882810539720867852) (lf 118211393151111) (lf 118211393151111)) (node (lf 13724918087124272316468) (lf 9002920912068589207564) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506557)) (node (node (lf 2214797329) (lf 138552290541646) (lf 2214797329) (lf 2214797329)) (node (lf 15101190349) (lf 12818546724) (lf 15101190349) (lf 15101190349)) (node (lf 139105000128700) (lf 891820483057057828) (lf 139105000128700) (lf 139105000128700)) (lf 1008918479804039244))) (node (node (node (lf 13221666949) (lf 15033171992) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 927853678659469376) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492374438441861196) (lf 1098987168514957382) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3309861) (lf 891820485607211076) (lf 3309861) (lf 3309861))) (node (node (lf 1224988445433233416) (lf 95667980976156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916332548252) (lf 9150593980134220103758) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925227) (lf 103361341259784) (lf 1925227) (lf 1925227)) (lf 3211609)) (node (node (lf 8043618171440365453450) (lf 109963242962996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 105013292859412) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 801722101290909716) (lf 8121147447) (lf 8121147447)) (lf 13086752792)) (node (node (lf 1315079680977813508) (lf 9150485876150976970798) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12470512453668972421186) (lf 111063492804646) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056431) (lf 7248216102) (lf 2056431) (lf 2056431)) (lf 702640708586242064))) (node (node (node (lf 1138699) (lf 1116991671687872536) (lf 1138699) (lf 1138699)) (node (lf 65424633258023) (lf 1135030259721961536) (lf 65424633258023) (lf 65424633258023)) (node (lf 140752589668512) (lf 134148204101727) (lf 140752589668512) (lf 140752589668512)) (lf 3326259)) (node (node (lf 12013707411) (lf 810733699129049116) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705568800) (lf 6375637000) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 801717702841630732) (lf 7584211047) (lf 7584211047)) (lf 3473761)) (node (node (lf 103914654638221) (lf 109963645616186) (lf 103914654638221) (lf 103914654638221)) (node (lf 8634004080183119200394) (lf 1004411578487455764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130805) (lf 9002857866071852417044) (lf 16712130805) (lf 16712130805)) (lf 1008913529384468508)) (node (node (lf 129205167022219) (lf 1116991671687970868) (lf 129205167022219) (lf 129205167022219)) (node (lf 14094467220) (lf 882810542271004722) (lf 14094467220) (lf 14094467220)) (node (lf 8657969249) (lf 9002857882564526833714) (lf 8657969249) (lf 8657969249)) (lf 113259361976336)))) (node (node (node (node (lf 1106053) (lf 8265069165716397735952) (lf 1106053) (lf 1106053)) (node (lf 92487031301390908245950482) (lf 9150485880549023481910) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120967241) (lf 122609640030264) (lf 8120967241) (lf 8120967241)) (node (lf 3326217) (lf 909834881834975288) (lf 3326217) (lf 3326217))) (node (node (lf 9887797112474236461066) (lf 138546787123224) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33539064487979) (lf 1117002666804641864) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 1098959680723648520) (lf 1925283) (lf 1925283)) (lf 3260741)) (node (node (lf 1237015) (lf 9150485866255372320796) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 134153237331976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443662547) (lf 76973062160396) (lf 16443662547) (lf 16443662547)) (lf 3228021)) (node (node (lf 1269903) (lf 136352864600136) (lf 1269903) (lf 1269903)) (node (lf 112713499443340) (lf 105015977410596) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727329366077) (lf 108856349229092) (lf 68727329366077) (lf 68727329366077)) (lf 16912769148))) (node (node (node (lf 872488965) (lf 1116978477548142616) (lf 872488965) (lf 872488965)) (node (lf 31339638579221) (lf 8043699252721969889338) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126021967331803290) (lf 107758515617860) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490073) (lf 7305793462074738245692) (lf 3490073) (lf 3490073))) (node (node (lf 3154255887) (lf 1008919572671741976) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026781) (lf 1117004865827897420) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 1098976173398310920) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 3959660571) (lf 9298275991627431346204) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 1004411577950584844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980549875) (lf 801722100888141844) (lf 16980549875) (lf 16980549875)) (lf 3539327)) (node (node (lf 6509830161) (lf 123159932829786) (lf 6509830161) (lf 6509830161)) (node (lf 15101190289) (lf 7248535588) (lf 15101190289) (lf 15101190289)) (node (lf 1056863) (lf 1098986069003108388) (lf 1056863) (lf 1056863)) (lf 1117005970372755534))) (node (node (node (lf 4764803079) (lf 927837185984806936) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 112157702848576) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 111057922941002) (lf 794719) (lf 794719)) (node (lf 3260711) (lf 107759388033092) (lf 3260711) (lf 3260711))) (node (node (lf 9731956877) (lf 109961632350236) (lf 9731956877) (lf 9731956877)) (node (lf 138551150149788) (lf 9150593984532266614870) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040943819) (lf 107758314094600) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 51129237020685) (lf 12080513076) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233316286277107722) (lf 765693306889125908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712130791) (lf 882786895388934164) (lf 16712130791) (lf 16712130791)) (lf 113262784528408)) (node (node (lf 30239724199943) (lf 9150548926545760272430) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698602707) (lf 14966030374) (lf 14698602707) (lf 14698602707)) (node (lf 2023647) (lf 107758314094630) (lf 2023647) (lf 2023647)) (lf 79169132363792))) (node (node (node (lf 5033517067) (lf 900819985864507416) (lf 5033517067) (lf 5033517067)) (node (lf 104465887019158) (lf 7896125307828606435400) (lf 104465887019158) (lf 104465887019158)) (node (lf 876647) (lf 76969572139016) (lf 876647) (lf 876647)) (lf 3424567)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 12818251784) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 909804095509135372) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 846764701413228692) (lf 12483166266) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 51132458688581) (lf 105013293318164) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389615707) (lf 9002920916466635718676) (lf 8389615707) (lf 8389615707)) (lf 12080930868)) (node (node (lf 1053944578863022218) (lf 7896125296833490157620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376168596) (lf 1004418177570586674) (lf 16376168596) (lf 16376168596)) (node (lf 17249050849) (lf 9002893911361545863218) (lf 17249050849) (lf 17249050849)) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 1008885488885170192) (lf 1597573) (lf 1597573)) (node (lf 133602945179827) (lf 8265069186607118663734) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248956272712) (lf 134155384815672) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3260685) (lf 909835981346619448) (lf 3260685) (lf 3260685))) (node (node (lf 112710479093899) (lf 1008916274136809496) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916399648939) (lf 9150512914241415659596) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 108856349065224) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 12282159251) (lf 8043699236229295472668) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 666609717040283660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315731) (lf 846753703007846412) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 1564823) (lf 119860458373196) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339913230) (lf 108864469516324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 114852675792889672658288700) (lf 134148203675684) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116999922186387510))) (node (node (node (lf 1409392645) (lf 12214255640) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 7896134307331279798330) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555816989) (lf 122608700719172) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522845) (lf 9002893916859104002108) (lf 3522845) (lf 3522845))) (node (node (lf 9731956871) (lf 1117010363385823256) (lf 9731956871) (lf 9731956871)) (node (lf 35738221977629) (lf 963883577471844430) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 111055640920072) (lf 16040911047) (lf 16040911047)) (lf 3162451)) (node (node (lf 10537361547) (lf 112161863598126) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 945832893937762316) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028021) (lf 81371108507668) (lf 139104933028021) (lf 139104933028021)) (lf 1116999919636250640)) (node (node (lf 15100813457) (lf 136354475212896) (lf 15100813457) (lf 15100813457)) (node (lf 15101141137) (lf 105014769303590) (lf 15101141137) (lf 15101141137)) (node (lf 909407) (lf 7248511012) (lf 909407) (lf 909407)) (lf 1135024766928781398))) (node (node (node (lf 108861718642823) (lf 819754091852234776) (lf 108861718642823) (lf 108861718642823)) (node (lf 134702322573461) (lf 981897974504865856) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843423) (lf 122609640112210) (lf 1843423) (lf 1843423)) (lf 3244331)) (node (node (lf 1319057) (lf 119857237147676) (lf 1319057) (lf 1319057)) (node (lf 516143) (lf 9298167939321234718810) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 111056849027080) (lf 15772246187) (lf 15772246187)) (lf 3244381)) (node (node (lf 85837127537679366701088780) (lf 12214337590) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 113813212455051) (lf 105013293023252) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 81371108671508) (lf 16577880247) (lf 16577880247)) (lf 123158389325848)) (node (node (lf 10847144912192639614982) (lf 7527091336166825705524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698569875) (lf 882810541734133802) (lf 14698569875) (lf 14698569875)) (node (lf 9445859000902036996286) (lf 7231925411090868355114) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 79172353589264))) (node (node (node (lf 13624254603) (lf 100063074762776) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 9150503904843137646664) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 945832893064773640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)) (node (node (lf 29139004497941) (lf 9150422815860589019164) (lf 29139004497941) (lf 29139004497941)) (node (lf 1728707) (lf 107764957872136) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 1098955282677268492) (lf 16040714415) (lf 16040714415)) (lf 3178861)) (node (node (lf 270351) (lf 13825065024) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 81371108990996) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980599019) (lf 3758407716) (lf 16980599019) (lf 16980599019)) (lf 1335360)) (node (node (lf 61026049810471) (lf 9298122882434240004148) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 105015306715186) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 9002920932959310135346) (lf 3195139) (lf 3195139)) (lf 819734301314039824))))) (node (node (node (node (node (lf 155653) (lf 7527172381168909221904) (lf 155653) (lf 155653)) (node (lf 1071961176664260750) (lf 1008906378532094006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 107758515421240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 891816085010481208) (lf 3318163) (lf 3318163))) (node (node (lf 13624500363) (lf 109955995140120) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136281) (lf 8043744296414825070664) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 765693303332175880) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 10182836931263069331460) (lf 1116978477548437532) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11953940559313576148996) (lf 115461539381256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 202318730371180) (lf 9002812825677532119052) (lf 202318730371180) (lf 202318730371180)) (lf 3375473)) (node (node (lf 86441664369572614215221262) (lf 16912449600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625468941) (lf 93464864047140) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250203) (lf 97860293378084) (lf 16846250203) (lf 16846250203)) (lf 13825761358))) (node (node (node (lf 1204363) (lf 819740897712504856) (lf 1204363) (lf 1204363)) (node (lf 8929061901273753084066) (lf 900822184887844922) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961290) (lf 891820484734795844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490065) (lf 111057922768952) (lf 3490065) (lf 3490065))) (node (node (lf 7526974222789667537028) (lf 963882476215304216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010609527555859234970) (lf 9298122895628379537484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 134148203511816) (lf 7852564517) (lf 7852564517)) (lf 3162443)) (node (node (lf 963870385950048390) (lf 8265069172313467502620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023060679) (lf 801717705861644300) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727597867061) (lf 9002893890470824935436) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 2214830097) (lf 123159127523406) (lf 2214830097) (lf 2214830097)) (node (lf 13893165199) (lf 115461539381284) (lf 13893165199) (lf 13893165199)) (node (lf 1153060609606975676) (lf 103360267517988) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1008916280780783688))) (node (node (node (lf 4630814725) (lf 13825064984) (lf 4630814725) (lf 4630814725)) (node (lf 64325524332597) (lf 1008916274136809536) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555702301) (lf 108858027245638) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195173) (lf 103361341521980) (lf 3195173) (lf 3195173))) (node (node (lf 13892706439) (lf 1135030259721961496) (lf 13892706439) (lf 13892706439)) (node (lf 139100906021045) (lf 9150566958536455831630) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876169) (lf 891816085010481160) (lf 1876169) (lf 1876169)) (lf 3342675)) (node (node (lf 12550627467) (lf 100067638165556) (lf 12550627467) (lf 12550627467)) (node (lf 1646791) (lf 76973062479884) (lf 1646791) (lf 1646791)) (node (lf 9298276040563618513076) (lf 1098959680723795988) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107214463729688)) (node (node (lf 417827) (lf 963865983540789294) (lf 417827) (lf 417827)) (node (lf 123158994157712) (lf 107764957872166) (lf 123158994157712) (lf 123158994157712)) (node (lf 2105567) (lf 103358120001574) (lf 2105567) (lf 2105567)) (lf 1135030264486920288))) (node (node (node (lf 79791760533807327459983364) (lf 963869282075574296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 134153036538004) (lf 1117010363385823296) (lf 134153036538004) (lf 134153036538004)) (node (lf 8657838173) (lf 134153237332060) (lf 8657838173) (lf 8657838173)) (lf 3162419)) (node (node (lf 5570453523) (lf 7379481341585722294300) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705601592) (lf 81370235961352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788191944845590604) (lf 6936642381429482881036) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375457)) (node (node (lf 103914386186381) (lf 136351656640566) (lf 103914386186381) (lf 103914386186381)) (node (lf 129207314768011) (lf 882786897200971796) (lf 129207314768011) (lf 129207314768011)) (node (lf 2039929) (lf 7748479269057321205780) (lf 2039929) (lf 2039929)) (lf 10469531676)) (node (node (lf 102816082649227) (lf 900818886352961588) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400341) (lf 105015306289202) (lf 16443400341) (lf 16443400341)) (node (lf 8658034801) (lf 882803388063350834) (lf 8658034801) (lf 8658034801)) (lf 100065222246416)))) (node (node (node (node (lf 155655) (lf 9150503874056812068880) (lf 155655) (lf 155655)) (node (lf 32439284441139) (lf 7896107283534492270646) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120885321) (lf 111057050353720) (lf 8120885321) (lf 8120885321)) (node (lf 3211529) (lf 103361341259832) (lf 3211529) (lf 3211529))) (node (node (lf 42333143965709) (lf 123151745286168) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023577) (lf 9298140907827865796680) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 891794094777597960) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 12147990677) (lf 7896107269240841109532) (lf 12147990677) (lf 12147990677)) (node (lf 13490495621) (lf 14966030344) (lf 13490495621) (lf 13490495621)) (node (lf 7718199347) (lf 909804095509299212) (lf 7718199347) (lf 7718199347)) (lf 3506545)) (node (node (lf 1564833) (lf 119860189937736) (lf 1564833) (lf 1564833)) (node (lf 13758980293) (lf 12818251812) (lf 13758980293) (lf 13758980293)) (node (lf 68727732084845) (lf 1098976173398310948) (lf 68727732084845) (lf 68727732084845)) (lf 15033983072))) (node (node (node (lf 1597587) (lf 963856087935844376) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1116994970222854202) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 945863686705791044) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293461) (lf 7248511032) (lf 3293461) (lf 3293461))) (node (node (lf 1171471) (lf 1117004865827602456) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 1008918474234003532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 882803388063301640) (lf 16443547845) (lf 16443547845)) (lf 3293515)) (node (node (lf 2214797321) (lf 9298140883638609985564) (lf 2214797321) (lf 2214797321)) (node (lf 8486466157489772093634) (lf 882782499154460684) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13724936101522781798452) (lf 76973062455308) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539325)) (node (node (lf 4362346521) (lf 123159664394326) (lf 4362346521) (lf 4362346521)) (node (lf 13893214353) (lf 6376095780) (lf 13893214353) (lf 13893214353)) (node (lf 140754468896956) (lf 909834881834975268) (lf 140754468896956) (lf 140754468896956)) (lf 1117004870861127756))) (node (node (node (lf 107762072780933) (lf 917528) (lf 107762072780933) (lf 107762072780933)) (node (lf 33538661720085) (lf 963882476215304256) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839366271999406604316) (lf 945866978798223434) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3326245) (lf 909834883042984004) (lf 3326245) (lf 3326245))) (node (node (lf 1224996691971784716) (lf 98966515908636) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138551150198964) (lf 1117005965339525198) (lf 138551150198964) (lf 138551150198964)) (node (lf 7315742795) (lf 1098981670956531720) (lf 7315742795) (lf 7315742795)) (lf 3277145)) (node (node (lf 1286173) (lf 112162266251316) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918146) (lf 81370236092436) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986798647) (lf 801722103706828820) (lf 7986798647) (lf 7986798647)) (lf 109964249595928)) (node (node (lf 1315106070263537698) (lf 9298059828740921819182) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12470404365078690807826) (lf 115461539381286) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056415) (lf 1098981670956531750) (lf 2056415) (lf 2056415)) (lf 9663873040))) (node (node (node (lf 1006739467) (lf 1135006070465789976) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 136347495825472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 134155384815724) (lf 843877) (lf 843877)) (lf 3391797)) (node (node (lf 14161191059) (lf 7600869292068403839004) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 12818104328) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 76969572335628) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 103914386137229) (lf 112162668904506) (lf 103914386137229) (lf 103914386137229)) (node (lf 8634058123378647646346) (lf 909808494965243924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17249018101) (lf 7305793440084505690132) (lf 17249018101) (lf 17249018101)) (lf 1116999920441557020)) (node (node (lf 837765199679471754) (lf 8043681235024925491252) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16376283284) (lf 882803389875388466) (lf 16376283284) (lf 16376283284)) (node (lf 8657969217) (lf 7305793456577180106802) (lf 8657969217) (lf 8657969217)) (lf 119856431841296)))) (node (node (node (node (lf 1138821) (lf 9150512881256066826256) (lf 1138821) (lf 1138821)) (node (lf 92487031319405306755432466) (lf 8043699250522946633782) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510157849) (lf 7248535608) (lf 6510157849) (lf 6510157849)) (node (lf 3178765) (lf 107758314094648) (lf 3178765) (lf 3178765))) (node (node (lf 9887797112474035109892) (lf 918844280247222296) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94905178124558541550665770) (lf 9298276015816687157320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 3758391304) (lf 1990851) (lf 1990851)) (lf 3293509)) (node (node (lf 3691192343) (lf 9298059818845317169180) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 134148203995144) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 1098955282677432332) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 1564827) (lf 138551887888456) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 107764957872164) (lf 1695823) (lf 1695823)) (node (lf 68727329235005) (lf 115454224302116) (lf 68727329235005) (lf 68727329235005)) (lf 963877534721294388))) (node (node (node (lf 1409359877) (lf 1134992876326060056) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864371) (lf 918836586081779770) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 122608700588100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 7453367414664683094076) (lf 3391773) (lf 3391773))) (node (node (lf 5301739535) (lf 1117005965339246616) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311931) (lf 9298276018015710412876) (lf 68723839311931) (lf 68723839311931)) (node (lf 1958119) (lf 103358120001544) (lf 1958119) (lf 1958119)) (lf 3408207)) (node (node (lf 6107144219) (lf 98967723868206) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 909804096918732812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104664576181) (lf 81367618846740) (lf 139104664576181) (lf 139104664576181)) (lf 107212047581200)) (node (node (lf 6510092321) (lf 14630649946) (lf 6510092321) (lf 6510092321)) (node (lf 15101173961) (lf 14966161444) (lf 15101173961) (lf 15101173961)) (node (lf 1007735) (lf 111056849027108) (lf 1007735) (lf 1007735)) (lf 981902379597906006))) (node (node (node (lf 4765048839) (lf 963865983540641816) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 1117004865827602496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778331) (lf 122609103372362) (lf 778331) (lf 778331)) (node (lf 3309863) (lf 1098986069003436100) (lf 3309863) (lf 3309863))) (node (node (lf 1187983) (lf 112160655638556) (lf 1187983) (lf 1187983)) (node (lf 532543) (lf 1117010363386036310) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 107759387836424) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 51131384569877) (lf 136351522422836) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385788735498) (lf 860285395295158292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 891794094777892884) (lf 16712130775) (lf 16712130775)) (lf 117658683621400)) (node (node (lf 56628540203047) (lf 9150593962542034059310) (lf 56628540203047) (lf 56628540203047)) (node (lf 16309215443) (lf 12818677798) (lf 16309215443) (lf 16309215443)) (node (lf 2023615) (lf 107759387836454) (lf 2023615) (lf 2023615)) (lf 918813493921251344))) (node (node (node (lf 9597722763) (lf 927841584031383576) (lf 9597722763) (lf 9597722763)) (node (lf 135252682399922) (lf 8043699260418551283784) (lf 135252682399922) (lf 135252682399922)) (node (lf 942183) (lf 846753699786227720) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 14161240211) (lf 9297978754052024352796) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 6375800840) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 945832893064970252) (lf 16040943791) (lf 16040943791)) (lf 3228003)) (node (node (lf 846764701413228684) (lf 138550948364346) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 59928551710789) (lf 81370236551188) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389615675) (lf 81371108966420) (lf 8389615675) (lf 8389615675)) (lf 12080144436)) (node (node (lf 8633913991695749628042) (lf 7896134304032744914996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 105015306584114) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 891810588928819250) (lf 17249018081) (lf 17249018081)) (lf 138548129792016)))) (node (node (node (node (lf 1138823) (lf 9150593946049359642640) (lf 1138823) (lf 1138823)) (node (lf 133603213615283) (lf 9150512902146787754038) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549291054145536024) (lf 882810542942093372) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293453) (lf 108857825738808) (lf 3293453) (lf 3293453))) (node (node (lf 86321394720901) (lf 109958679560216) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916399648923) (lf 8043744298613848326220) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 111055640756232) (lf 7852630117) (lf 7852630117)) (lf 3227975)) (node (node (lf 14429642899) (lf 8265060165114212745244) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 105012755988492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846315699) (lf 7305793435686459179020) (lf 16846315699) (lf 16846315699)) (lf 3424633)) (node (node (lf 1826967) (lf 123158993305676) (lf 1826967) (lf 1826967)) (node (lf 13893198023) (lf 108858027065380) (lf 13893198023) (lf 13893198023)) (node (lf 114852675792889672121417788) (lf 882808885621522468) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 102265520652346))) (node (node (node (lf 2483134469) (lf 12482723864) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 9298167921729048674362) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605901) (lf 1098986074036666436) (lf 68725718605901) (lf 68725718605901)) (node (lf 3359007) (lf 7748524327043827548220) (lf 3359007) (lf 3359007))) (node (node (lf 13892722831) (lf 1008926169741606936) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311925) (lf 9150548944137946316878) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 6174474248) (lf 16577781959) (lf 16577781959)) (lf 3195219)) (node (node (lf 12550643867) (lf 119858445107246) (lf 12550643867) (lf 12550643867)) (node (lf 4899528713) (lf 105012756447244) (lf 4899528713) (lf 4899528713)) (node (lf 16712114405) (lf 1098959680723779604) (lf 16712114405) (lf 16712114405)) (lf 107212852920344)) (node (node (lf 123156108116112) (lf 138553498501216) (lf 123156108116112) (lf 123156108116112)) (node (lf 123159128408264) (lf 105015306240038) (lf 123159128408264) (lf 123159128408264)) (node (lf 115457138689183988937637950) (lf 134148204101668) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1008926176385433690))) (node (node (node (lf 13745036271621) (lf 98960341893144) (lf 13745036271621) (lf 13745036271621)) (node (lf 134702859460757) (lf 1008919572671742016) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827035) (lf 115455969452114) (lf 1827035) (lf 1827035)) (lf 3309867)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 1117015860944175200) (lf 1564859) (lf 1564859)) (node (lf 1126030764498567338) (lf 111057922768904) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277149)) (node (node (lf 85837127663781805736280084) (lf 109963377180726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314784459) (lf 81370236256276) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781975) (lf 1098959680723943444) (lf 16577781975) (lf 16577781975)) (lf 13087146008)) (node (node (lf 1400875) (lf 7896026217641687826484) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 882798991828877354) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105473) (lf 9002812842170206535722) (lf 2105473) (lf 2105473)) (lf 1116971880478343184))) (node (node (node (lf 11476787339) (lf 1116992771199516696) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813337) (lf 7896134315027861192776) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 76971988058120) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 10182728842672787832836) (lf 900805692213428252) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1613893) (lf 107758515421192) (lf 1613893) (lf 1613893)) (node (lf 1076488969238724782) (lf 76969572352012) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3244397)) (node (node (lf 778273) (lf 14362001472) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 1098983322371915796) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980599003) (lf 107756703236132) (lf 16980599003) (lf 16980599003)) (lf 1597504)) (node (node (lf 11142328850567594852366) (lf 7527109351664846848054) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951430) (lf 122607492759602) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3219847) (lf 945853784457363506) (lf 3219847) (lf 3219847)) (lf 9150404794865009737744))))) (node (node (node (node (node (lf 286725) (lf 7896107262643771342864) (lf 286725) (lf 286725)) (node (lf 1433745) (lf 100063074844726) (lf 1433745) (lf 1433745)) (node (lf 6510272585) (lf 122608700391480) (lf 6510272585) (lf 6510272585)) (node (lf 3326211) (lf 909830483788398648) (lf 3326211) (lf 3326211))) (node (node (lf 7453250302387237781643) (lf 112155286831128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953542169) (lf 8265105225299742343240) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 81367618715656) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 10537312403) (lf 1134992876326354972) (lf 10537312403) (lf 10537312403)) (node (lf 11953940561512599404548) (lf 115455096930312) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990771) (lf 846753699786588172) (lf 1990771) (lf 1990771)) (lf 3441009)) (node (node (lf 1319067) (lf 112163608428616) (lf 1319067) (lf 1319067)) (node (lf 12249052438445024641036) (lf 105015306240036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250171) (lf 846774590507466788) (lf 16846250171) (lf 16846250171)) (lf 14362632278))) (node (node (node (lf 1335435) (lf 837755296490422296) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 918836583665762362) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 1004411581708681284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3522833) (lf 1098989367538040888) (lf 3522833) (lf 3522833))) (node (node (lf 918813498284261508) (lf 981896874993221656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227824150620029098) (lf 8265123241897275113548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 107756703236104) (lf 6778560549) (lf 6778560549)) (lf 3195211)) (node (node (lf 31337759285257) (lf 8265105201110486532124) (lf 31337759285257) (lf 31337759285257)) (node (lf 118210990497927) (lf 105012756152332) (lf 118210990497927) (lf 118210990497927)) (node (lf 13724936103172250681444) (lf 909804096717406220) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869)) (node (node (lf 4362346525) (lf 13825343566) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 115455096930340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153060609606975676) (lf 103361341259812) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1117002671837872200))) (node (node (node (lf 10000375941) (lf 14362001432) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1117002666804314176) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 122608834805830) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227941) (lf 1098981670956924988) (lf 3227941) (lf 3227941))) (node (node (lf 13892968591) (lf 136347495825432) (lf 13892968591) (lf 13892968591)) (node (lf 139100906021021) (lf 9298140911126400680014) (lf 139100906021021) (lf 139100906021021)) (node (lf 2040009) (lf 909830483788398600) (lf 2040009) (lf 2040009)) (lf 3424599)) (node (node (lf 14698111115) (lf 102266661453876) (lf 14698111115) (lf 14698111115)) (node (lf 1646789) (lf 122604942622732) (lf 1646789) (lf 1646789)) (node (lf 2023543) (lf 765693304271880212) (lf 2023543) (lf 2023543)) (lf 107214597963800)) (node (node (lf 1400995) (lf 7600959373956556062766) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 107758515421222) (lf 1728595) (lf 1728595)) (node (lf 2105535) (lf 107756703383590) (lf 2105535) (lf 2105535)) (lf 136352529055856))) (node (node (node (lf 9740205138888510980100) (lf 981883680853491736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 123152819290176) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 134155384815708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227955)) (node (node (lf 10134659219) (lf 9297942725255005323292) (lf 10134659219) (lf 10134659219)) (node (lf 96718788228421268288241696) (lf 122605478772744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 666609717912698892) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 88521223348365) (lf 138550679928886) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478226456770) (lf 1004410478975811604) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121131065) (lf 846758099980615700) (lf 8121131065) (lf 8121131065)) (lf 963877533110681628)) (node (node (lf 129205167055019) (lf 918833285130879028) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443285653) (lf 122607492333618) (lf 16443285653) (lf 16443285653)) (node (lf 8658034785) (lf 97863783088178) (lf 8658034785) (lf 8658034785)) (lf 9664200720)))) (node (node (node (node (lf 155659) (lf 7896134284241535614992) (lf 155659) (lf 155659)) (node (lf 32439284424723) (lf 8265042165009354391606) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839069209) (lf 122609103093816) (lf 5839069209) (lf 5839069209)) (node (lf 3260681) (lf 1098981670956531768) (lf 3260681) (lf 3260681))) (node (node (lf 42333143932933) (lf 7516717080) (lf 42333143932933) (lf 42333143932933)) (node (lf 11511308765289750364184) (lf 9150593976835685220424) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990891) (lf 81370034634760) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 12147925125) (lf 8043681221830785957916) (lf 12147925125) (lf 12147925125)) (node (lf 15369609413) (lf 12818677768) (lf 15369609413) (lf 15369609413)) (node (lf 16577896691) (lf 945832893065134092) (lf 16577896691) (lf 16577896691)) (lf 3539313)) (node (node (lf 1826977) (lf 123158724870216) (lf 1826977) (lf 1826977)) (node (lf 13758980237) (lf 6375800868) (lf 13758980237) (lf 13758980237)) (node (lf 70926889558125) (lf 103358120001572) (lf 70926889558125) (lf 70926889558125)) (lf 1335408))) (node (node (node (lf 7158066364012550996100) (lf 981870486713761816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286643) (lf 9298059835337991585850) (lf 33538930286643) (lf 33538930286643)) (node (lf 999919527894007962) (lf 945863680263340100) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326229) (lf 134148203970616) (lf 3326229) (lf 3326229))) (node (node (lf 1140973579) (lf 1135019264605519896) (lf 1140973579) (lf 1140973579)) (node (lf 1548349) (lf 9150593979034708475980) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 891810587452260360) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 3825410057) (lf 9298167905236374257692) (lf 3825410057) (lf 3825410057)) (node (lf 7896134315035445444742) (lf 1004410478438940684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712114419) (lf 1098955282677858316) (lf 16712114419) (lf 16712114419)) (lf 3359103)) (node (node (lf 6509830169) (lf 14362214486) (lf 6509830169) (lf 6509830169)) (node (lf 15101190345) (lf 14966030372) (lf 15101190345) (lf 15101190345)) (node (lf 1056891) (lf 107758314094628) (lf 1056891) (lf 1056891)) (lf 963883583041880142))) (node (node (node (lf 1105927) (lf 16643981336) (lf 1105927) (lf 1105927)) (node (lf 64325524299813) (lf 981896874993221696) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861148) (lf 111057050501194) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162407) (lf 909834884116725828) (lf 3162407) (lf 3162407))) (node (node (lf 1224996691971784712) (lf 100066027552796) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1135011022429913244) (lf 8265123247394833252438) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315742763) (lf 891820483057057800) (lf 7315742763) (lf 7315742763)) (lf 3293529)) (node (node (lf 51129237069837) (lf 113261777895476) (lf 51129237069837) (lf 51129237069837)) (node (lf 99739700883462732043010058) (lf 122605478903828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 9002812830075578630164) (lf 7986667575) (lf 7986667575)) (lf 112161125400600)) (node (node (lf 1315106069256880132) (lf 9150503890549486485550) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512451469747699730) (lf 122609640030246) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056383) (lf 891820483057057830) (lf 2056383) (lf 2056383)) (lf 810727101253746704))) (node (node (node (lf 2885787659) (lf 837769590141796376) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 1135043453861691456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 666609712007053320) (lf 876645) (lf 876645)) (lf 3359031)) (node (node (lf 12013723795) (lf 7896017197248293535772) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 93464864047112) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 846753699786424332) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 113262180548666) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058124478159274122) (lf 945860935041040404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140754200477940) (lf 9002893894868871446548) (lf 140754200477940) (lf 140754200477940)) (lf 1135014318951071772)) (node (node (lf 1053944579064422562) (lf 8265042163909842763828) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134154513055892) (lf 1004410480989077554) (lf 134154513055892) (lf 134154513055892)) (node (lf 8657838145) (lf 882803389674061874) (lf 8657838145) (lf 8657838145)) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 8265105194513416765456) (lf 1204357) (lf 1204357)) (node (lf 102816619602099) (lf 8265060179407863906358) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120967193) (lf 14966161464) (lf 8120967193) (lf 8120967193)) (node (lf 3195149) (lf 107759387836472) (lf 3195149) (lf 3195149))) (node (node (lf 9887797112474236461060) (lf 963880277192015896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 94905178124558541550665754) (lf 7896134317226884448332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 103358119837704) (lf 1990819) (lf 1990819)) (lf 3342661)) (node (node (lf 5838675991) (lf 7600977378459460927516) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768226848834) (lf 134155384815624) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577880275) (lf 7231970430594467725324) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 1826971) (lf 113263388508236) (lf 1826971) (lf 1826971)) (node (lf 12322848423038629232654) (lf 107758515421220) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792364093) (lf 6174474276) (lf 68726792364093) (lf 68726792364093)) (lf 1008913530995081268))) (node (node (node (lf 2483101701) (lf 11677319192) (lf 2483101701) (lf 2483101701)) (node (lf 33538661834789) (lf 9150503897146556252218) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555817037) (lf 107764958199876) (lf 53332555817037) (lf 53332555817037)) (node (lf 3473693) (lf 882808887232200764) (lf 3473693) (lf 3473693))) (node (node (lf 5301985295) (lf 1008923970718318616) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860085) (lf 8043744299713359953998) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023655) (lf 107756703383560) (lf 2023655) (lf 2023655)) (lf 3490127)) (node (node (lf 6107389979) (lf 100067235512366) (lf 6107389979) (lf 6107389979)) (node (lf 1646665) (lf 1004413776973873164) (lf 1646665) (lf 1646665)) (node (lf 16443662517) (lf 846758097832935444) (lf 16443662517) (lf 16443662517)) (lf 10939924496)) (node (node (lf 10805813393) (lf 138553095848026) (lf 10805813393) (lf 10805813393)) (node (lf 13758963857) (lf 134153237332004) (lf 13758963857) (lf 13758963857)) (node (lf 1007727) (lf 111057922768932) (lf 1007727) (lf 1007727)) (lf 1008923977362178134))) (node (node (node (lf 13355835527) (lf 1008901980485435416) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995733) (lf 1135019264605519936) (lf 103915996995733) (lf 103915996995733)) (node (lf 778327) (lf 1098989367538212938) (lf 778327) (lf 778327)) (node (lf 3326247) (lf 111057922916426) (lf 3326247) (lf 3326247))) (node (node (lf 10805715085) (lf 113260167282716) (lf 10805715085) (lf 10805715085)) (node (lf 516155) (lf 9298276023513268551766) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 1098986069003108360) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 51131384569869) (lf 138550545711156) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410416455883) (lf 801722103908155412) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 909808493555810324) (lf 16712130743) (lf 16712130743)) (lf 117660831105048)) (node (node (lf 10846928735012479320070) (lf 819754092523339828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430134419) (lf 134153237332006) (lf 14430134419) (lf 14430134419)) (node (lf 1958111) (lf 1098986069003108390) (lf 1958111) (lf 1958111)) (lf 963849490866044944))) (node (node (node (lf 10403029131) (lf 963870381587218456) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220161174) (lf 8265060189303468556360) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942187) (lf 882782497342062600) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 14161436819) (lf 7379535384781250838556) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 14965735432) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 76971988254732) (lf 16040911055) (lf 16040911055)) (lf 3260771)) (node (node (lf 846763051944411276) (lf 13422362688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336231399437) (lf 122605479362580) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255135803) (lf 1098959680724238356) (lf 8255135803) (lf 8255135803)) (lf 12215148598)) (node (node (lf 1433647) (lf 9298086853637220974644) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 97862910967858) (lf 5839151175) (lf 5839151175)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371)) (lf 6715425569931664982032)))) (node (node (node (node (lf 1204359) (lf 1116971880479064080) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 1008906379606097974) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248956272664) (lf 882808887433527356) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3326221) (lf 108858899480632) (lf 3326221) (lf 3326221))) (node (node (lf 112710479126669) (lf 1117002666804314136) (lf 112710479126669) (lf 112710479126669)) (node (lf 103916399583387) (lf 8265105227498765598796) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 115454224138248) (lf 7315693637) (lf 7315693637)) (lf 3260743)) (node (node (lf 12282159239) (lf 9150503880653881835548) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 76972189581324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16309182643) (lf 7453367388276404027404) (lf 16309182643) (lf 16309182643)) (lf 3449251)) (node (node (lf 8191210140627507527822) (lf 13691125836) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714443) (lf 122608834625572) (lf 16040714443) (lf 16040714443)) (node (lf 139105067245757) (lf 891816085010481188) (lf 139105067245757) (lf 139105067245757)) (lf 1116999922454822970))) (node (node (node (lf 4630618117) (lf 524312) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 9298276008120105762874) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398229021) (lf 1098986069003329604) (lf 51133398229021) (lf 51133398229021)) (node (lf 3490079) (lf 909830484996472892) (lf 3490079) (lf 3490079))) (node (node (lf 11745222795) (lf 1135026961187029016) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311901) (lf 9298122896727891165262) (lf 68723839311901) (lf 68723839311901)) (node (lf 2040039) (lf 7248216072) (lf 2040039) (lf 2040039)) (lf 3227987)) (node (node (lf 14698127515) (lf 123156980039726) (lf 14698127515) (lf 14698127515)) (node (lf 4899512329) (lf 76972190040076) (lf 4899512329) (lf 4899512329)) (node (lf 16712114357) (lf 81367618863124) (lf 16712114357) (lf 16712114357)) (lf 286744)) (node (node (lf 303139) (lf 16643981424) (lf 303139) (lf 303139)) (node (lf 113263389507728) (lf 122607492284454) (lf 113263389507728) (lf 113263389507728)) (node (lf 2105595) (lf 882798990016725030) (lf 2105595) (lf 2105595)) (lf 1135026965952036954))) (node (node (node (lf 40133315338245) (lf 900818886352863256) (lf 40133315338245) (lf 40133315338245)) (node (lf 103366241173652) (lf 1117005965339246656) (lf 103366241173652) (lf 103366241173652)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (lf 3326251)) (node (node (lf 1543675923) (lf 10469900316) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 1135043453861691504) (lf 1564855) (lf 1564855)) (node (lf 62129722662989) (lf 7248510984) (lf 62129722662989) (lf 62129722662989)) (lf 3293533)) (node (node (lf 85837127663781805736280076) (lf 112162400469046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206375243915) (lf 122605479067668) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781943) (lf 7231970434992514236436) (lf 16577781943) (lf 16577781943)) (lf 136352529055768)) (node (node (lf 58827831894059) (lf 8264961099116549947444) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1004411579963850794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658067569) (lf 882798990016839722) (lf 8658067569) (lf 8658067569)) (lf 85771570872336))) (node (node (node (lf 13624270987) (lf 102258876825624) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 8043708267617806041160) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 76973061799944) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 10182836931263069331474) (lf 918820090991345692) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11953940561512800755778) (lf 122608700391432) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 202317723713644) (lf 882782497342275596) (lf 202317723713644) (lf 202317723713644)) (lf 3260781)) (node (node (lf 221199) (lf 15033172032) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 12818104356) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980598971) (lf 108856349081636) (lf 16980598971) (lf 16980598971)) (lf 13423108168)) (node (node (lf 11142328850567594819598) (lf 900819985864589366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999917328870719638) (lf 1098976173398417458) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227907) (lf 1098976173398655026) (lf 3227907) (lf 3227907)) (lf 918813493921579024))))))
set_option maxRecDepth 524288 in
private def p22020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ce38f86729ddb1a5438b40c3818602fc017430585da0c12775c1a7056604cc0ae4ee983521bc40ae863b8d1618ea773c57f054d1c7638f871c991f3b9c647815502ae31ba647cc8f02a231f2773cc8918ea054c6644d2b86ea0e0c6954ee58b8217242d14ee385da010c0808ed306093b8617d82f507dd0c9622f855d064a100a76fc2f909b61262154c2dd0551197e33e865e842707141094edd8afe0aa2308c6e30c213b6e05981fe85570b741554ed985ba15fc1554d47827a05d2694c4db010a07ca693c4f909ea12620f1c1c300de078a691c419150d2a3e208840b081e2a3a690c12f0252338a4f5c9eb1a4634841ba8d2c9a4727ac69383731a45349e1bc89ea9a3f0e7c1b749eb9a52349c1bf8d1e93c332a40948d4690d709fc43589eb13ae0a344f049eb85020a144f5486b84fe21ac42d828310b9394e1bd83771ca53b5e01f83069dab070c03981e2860f127c18345f98706127c26782ed038601bc01f85f88d2b1b8c34a462d8dc618b2769c6970c5f19f43174ed186fe0e0463f4ecf8bc60b9a766c4530bd6119a765c49d006e3a3a764c49d0b261392763c4a1099e070c0378e7d03c21bec3214ec59d5617c42ed4ec380e60782332c7230cc93b064ce84e113793afe75f84a50942395275fcdb1093a36ca75ec0f707bd09b616c826c9d7718343474e9f85aa3a7a75cc03906053ade17b8057018e0cd275ac07b06d13ace09f813b06d13ac622f8e67005e04e40cf46618e6219820adc45308ce056c757c6e70c6b1ca431a4ead8a063a0e74186b29d5715ec2bc84988157134c27e40a9815200540554ea982fe0332753c57d0b513a9627785029d4701ec1b643d98b020f642184ea188a606d474f84670d0e1bb637786ec9d3f06d41754e9d8aee04dc14b446b88b611aa74dc45d05ba16242ed4e9980960c4a2d3c5390b4d05e628f80f7044d05de0bb818702f13a5e259805506393a566c38e9380ce3a46322860d8e4a1832747c1bf049e0742746c0d9014d3a2e37e86469d1316441c284e49cff1a6434642ff85da0bfa73ec1bf007a0742739c2ed060d39be18184e50d221bf638d86fc9cdb093c2c9852c8c0b1a5430286598c96361a300c6010e2a14b22fcc1e30cb217e434683069ccb158409182768d4b1a94391868c9b731a943918642839f00fc0e184a7039d360e2518043060d35f6071810299c3129412981d0976b1584091840091cb1924315c7030c55197635287230c29195e2b5856d0bb5194602483128bfb15f4218459580f2028a02fc2f900bd039e266837909c9017e26d808506d50176088802500ba035c051405d81d2039c0cf400981920174004805f0bfa00dc1c88035006202ac053807700f62ed469d8db707ce05b41f18dbd1b4e126c6dd8db9085e165421188be8bfb00e401b8db080bf00dc0198cf8801339bc059805f016a0324056800919c116b617a8341073a0c4c23f836a8b57118427d83a6801300240188e74893716ac2df85ac801300e401b8d7d0936195c1b8803700720e3c73680090d4e17f432886a50bf21c442668daf006a34e400380011d1207640eb8dab08da11d42578267068a13242b28d9104d236243568db30cba164429481dd048a39f40b68d9c8d5b072412d8e64893700dc01c8d7d007200dc254849b090a120c23f865706e20e3c73680090d4e17f432884cd006a34e45ca8b990062001c0008e8903ae36ac13383450cba077403c81f31cfa04f40b3819f01ce016473381248cbb00e401b80351a722e546c1865d1b3a05b4472890b09f6081232bc039006e00c4053807900f636bc6c18dad06f21ab473980098012000c73f46098c12195a744c009000e000425981d906363a1e32a86a18dc61a82670c0b519c13a162de85030e5e3a0e39887049d031c8c35246998bf21a6237dc7230cb11ab60038003099e078232ec009000e000c0f086590cba17e430286fb0d5a13941a885931ca11b0630086c09ceb12ac73a469b8bfa1a6a737c14d016a03247378e7c9cff13341a84e7d807200dc0188ce10156028c03c83911b05338601c8037006600d40188009000a000c3338ce119e20bd41a3831307c60f9c1b8838d19ea33dc67d8cf319f2142421184cd06a20f4473dc6a90e361afa737c14d016602d40648e7b007200dc0188009000e000c73780ab09a20dc40f083511ce739cc32e4e7b807200dc019803500620024001866719c233c417a834706260f9c1b8838d19ee33ec6798cf9093a1644268835109ca1a9439186fa9cf3177c2814e778e4a194273ac2f5068e0e441894e738c0a1ab2333c4ab19e1193e391864e8cb7199c38d865a9ce3002400283ce9cdf02ac051807b1cdb0e446d64e6b81a239a637586238e16188a733c11d024200ba504c11f023600ba174c2d505d109fe7338a09051609fc4384a099cce282413e88909ccf0a2413d828710f939960758515044d398e0c4819102e939864568aaf08162a8a72fc13b027e0db272ece5d1c4a0e0c7094e5d86fa0ddc70b4deb870638d26f4c18b032605d26c3c1bf039d08e611c8de91b0e36a41188dea847308e4122822f048236326c3c2350492361a6f4ce5d047337a411c824f1b0937a66cd82371bd139766c78de3047a383a180c2ed0601396e72d8e5d006600dc6704e5d9cb6320c01e8c6e9cb700d401d804118e1) (ReplayFast.packedGroup 6 0x236e46d89b70876238a46dc439088e236a72bc4151cad3d7e0918404951310e441a48979ebe2a2420b88969ebf1024205889e9caf104c20388ba9c9b27ac3858e4d0706395a07ac4171cc103c607a80f1033d3d7627089c2925b110c222843712593d6e42884e110993d661e983fc9eaf11041a94f55827a0b0c0b742e7835a0af42f1828705cd3d4e16e813d033d3d4609e82aa9ddb3bb429346798cf21a0276cc2c71db13b0e0da8ec29dbb04f476e4f178cfe0baa397c44909c2177c0d48f170e5e39b2670c1a50c4a18e46704e699cd203327a7c3d30801188e0d2862302b13d360d48f16844703ac1114f4b8246100a736c5e11cd939ae735831c9e930bec17c842e9e8f04f40b94f458302033a35cc01f022118f631e86b88c431884067472f8dd616dc3974f43808e028a7a0c61f0d2d3cfe25e83329e7b0f9c24d4f1d9e3a0e6279dc6d50dcd3ce6174815f0c721a1a79bc0b501993cd678583049e6713843984eb1813a3ac2798c139027600ba741ce8307311ad636a86b49db304f476c4f2f8272041c0b94f2d8d4a0c12795c3e707253ca62e085c90b513c7e2f98f1e9e4f15642ed4f25869613c627883988a3314642ed4f2389e207f2790c58705553c7e2bf85a88e6302cc27787309df70afc77d4f1d8c42033278dc0b301993c662e882049e2f111c2f0831c9e2b0afc782459d8bc60ba42ce8f138df21a02788c57d1df13c3e2f9846a9a3f06d468f4eff89de17b477f417f82fe3c02786c1d11e17193434b4f098aee0d2c2154f07941209e2782c1a7088e347a781c04701493c061748ecf01993bfe7798ea10a0118ee31d872c853304dc2bb82989daf198433b8ed703f90f661ec8ea29dfb0e441f54e6d9cda0c7277dc5e305d13be609f84329def13b41cc44e59d161392282c1490b1210ca27fc5050b6213fa77ac1a906393bce0d38ef18bda0ba276dc59d0b6e140276bc5b705313b3e31286869d8717bc1744eb981120d241c94d1f8bde347a757c7030a053aa60af8eaf06393a86344870e8c6718cc34346ed863a1ace376870c8c4f189c06746218d6618820ffc4f103fd3a5606786378c4e140a311c0d10c4618da744c6c10d2539be2b984289cdb1674735c6f90dcd347e68f82e89ca70b9c68fc6870dda0c72670cea902bd1cce7358ecc8e63033428086278c4e1c3a397c7030a011ca607b851f04510176023805c8e4f0be468f472585da39ba0adc1a902b51c8e01b8e948e3f1294736471b893a3a2238ac2d51d411c2e1be8e528e130e0c76b46ef85b63b6a371c2d51d9d0c1e17683068daf0bb475c45ad89a23b0a2d3c04119c1119e2f885a686ab0e342d641cb837e072a175c2d505d507f616d81fc83c3070c0f0435185e20d5218ec45308cd0c5e177831685af0bbc18e426f85b209ba0edc1c103b507660e081d883af07040eb41ff85b607fa14ac2f106a1085616b8294839b06fc0e641d1837e07420e2c1c504290b9e16a82e685cb0b5417242e385aa0b8a181c2ed06051a2e0218300879f0bcc1e7431985de0c6218dc2ef06350c7e177831e87970bcc1e543cd85e60f32213c455084d10ae22a842a873311641cc442588aa109231ec68b0c791a2634586888c4f1a2c31341858dde061231cc6ef0c711ade37786b68cfb1bbc36b46258dde1892319c6ef0c65004633e80108c9b19f4326461f8cfa187a309c67d0c2519ae33e866a8c071b8c30146df8dc61b7a367c6e30d9d1876371861c8d871b8c36147038e161c22363c71f0d8d1be639487268dab1ca436a46b18e521ac233cc7290cf119b6394866c8deb1cc437a46078e62181a369c7310da51ace39886b28cef1cc433b466f8e6219ba37bc7030e291b7638186dc8d9b1c0c36646758e0619d236dc71b0db51aa638d86a88c331c6c30c46cb8e4a1b2a320c7230c8117de39185f68d771c8c35d45bd8e6616f237ac72f0b7911ee37b847a8de71bd423d46418de611ea31fc6f908f5061631f81848c7b19040c246078c7a0612008c6070021180e30180108bff17fc00845fb8bf600422fbc5f700210a5e16b829685330b5c14c442988aa10a21fcc45707f10e5e22c8396873711641cd434f85e20d3a1a9c2f106a50d36178834c87a30bcc1e84ee785ba3b9a2fec45d0bf93b7e0e38ede9dbb0b7476e4ecd83663b3274fc5ef1d3d3b562688ed49d670be47594eb585f23ad275ec51f1d793a8e17c8ea29b070bb46c14e7d894239f274ec1b908d53a6616b8e9c9d2f0bbc74b4e7585ea3a62328c2f50ca10f6622e83d8840b0b8410243a788c20e9a0f6c1c703d907c60e381f083df071c0f7431385ea0c4a216c45d08590dbe17c836e86d30be41b4436785f20d9a13ac2df04e909e616f8278855b0b7415642a785ba0a9a152c2dd054907ce0e381f28447072411142278392089a1efc2fb07bd0cce17b8332880b117c202440388be100a200c45f080109ce16f827284ef0b7c13b422b839208aa112c1c9044908a60e4822883eb071c0fa433585ee0cd2198c2f706610cb617b832c865f0bdc197436b85f20daa1b6c2f906d90ff622f83fc87ff117c1ff443588ba10d2218c45d086110be22e842e886711742194e5f85f2397a694c1c71a512ed622f8bb482f307240bc4e6585be3992024c0491ce93bbe25485448c631c7c3184ed39da60c12771c0e31dc5)) (q (ReplayFast.packedGroup 6 0x7d45c1848109123e1c5d28509045a0bb426581c1099e1c4c0028f8d1696095c5c985930a5a18fc38886950c8239cc18284b306e20dd419b8b9b1742036458cc39d077d1c4e24781f51706133c24084891f0e2e94284822d164e2d2c12b8b930b2614b431f87130d861bf41e88ec908420dc458c4b27891e3e1c5d28509045a2c9c38b8c190a592c9e2848b26983316445d54b6f9f0e0b7416f82231f652c9e34a8b2706e2360a31fc2ed0996070438b863f0a4e12cc2b28b9b16730d142644b278d861a541e88d8308422c661ba8ea317412c4e32781d8960b049c5ca8ae1893e2ec20efc10302aa2eaa093c127094e06562508c36824f3e1c0ef8c65008a2c4c0ca8b391632038c5828b2716de0744325862d0202049c5704b0583be0fc20cacb050329304600b8025014d2c160228f8718d2094c0e8864b0c5a1a546c18c19029a35f40828c11024e2c127d5c01d014d31a60228c5f16de0744325862d0d2a040c739814d18330dc405440a5802e00940524b6f85ba0b7c1168247044a145460c4b5b9d120f3a0cacb5b1f0e2dbc0228c6916c209040e886490dee06545be85090e3e2de20cacb6104820b7416f85150456009400b804503a23eac0ca8371014906560c6819502e53eae32586951ce531a616e82df18d2145412c822498d301145be8fab03a2192c34a8e7316e72de41bf8b729627077c58980d916312c4e7dd8c6503be3ef41f884cb008a032412381d10c96184463486950c5a2c4c7394c5f81ba317a589c371048e01147c382dd05be2c1458980e30a2a040c115814d1f690fc62918f8707e13ef626580450192091c0e8864b0c2231a45704fbb81b22c9a7dcc457079d3e4e25c84c898cb077c5b18f850192082c63280410996300c0e8864b0c222bec634c051024e018a632c22d04a63e020efcf8705ba0b7c3568fa10446141c247822d04ae31945958c2d187a300c60e81f505e62f6c0e686430c96192430886f715f600dc7c284cb00a2193c16e82df0192018c63481df05020a344ac82b50a51077e26581c105ba0b7c4ad896903ab07540ef864098d3132c17081d7050224e2632c2df05ba088c116804518ca1c667c9871883eb0b7417081f498cb0b7c16e8223045a3e8428386ad1f7201140e8864b0d2a39cc2958c6906fe31927dcc2df05ba088c116804503a2192c34a8fa10902122418283370aca13227dbc05100d13ed600b802501b202927d9c2250a2a0fc27d8c0d91f093ebe267871a9d17108c1a944e39d16138a7d6c4a1006e361a7d5c24904a62d6a3f2c2810fc927fe4ff8285148d317e07182dd05be3e1c115851518bd3e3607080e3170e3e1c5d24c2980de01c45ed8f8d18513ea612481d09f4f1a647d2c68d06093e8e142828d12b53e8616e82df1f3f03ac1154f9d80a601a27cdc48f0a893e0616e82df187a3e045f541f580f207d27ccc06f01213e5e0228f351b0d3e561bf8baa9f1b0b741708e6189b602140fa40f59cc22a7c07a88a49eaf134414a4bd597aa2862730c3f51cc2102420888a89e2f121c1b5466f8cde3c5a5eac281050a29525e8c2d708ea0f3a5e5c6c10d3d2f16252823d03a12dfe2088417102d207640c87dd081620725a8c7d105061f4a590c0690c1a19146c34aed825201a242fc39501920efa301c6030c95132e7c68bc517a22dfc7ca8b21007a217c321864b0c8e3a0430e86fd15da0dc41c68bd51796128426580e700e23d5c04a4aed9f1a2f145768b511f1712ac1a38e7490bf2dfc7ca8b2110be08b47c54f959f1a01245e24f8d97a23e345bf8045094e217c1168f0d9e1a39ca7c9c64d03a13e4609780689f1f01c4325861d01292f061ce805e977b01c404a4aed977a2dfc020885f045a2bb47c7864b0c5a04040938bc09f1f2dfc0208f8f16fe12845ea4f8f96fe217c11681d09f1b0dfc5ea4f8b9cfa2f527c4c2b912d12f3632486f70a512ef607180e1179a2ef47c3c2dd05be2eee07b851f0455132e26784cb17753dfe7bf8090940f29b41428a069f0b0b841044f7b85ba0b847bd496593060a044b24f8382da0b2a7c0c51504492f5e037809490bf217c5bf44cb85ba0b8426584cd03ea02145e541e3899e078a42fcbd7177a217c1188bc09eff18643234f7d867e0c127bdc07903d92396020810111ca07427bbc0451ec1279625c833293b3143407283ce90bf2f0416f886b1eee131c42f89d9178a0cfc57649d985be21ac2e785c7031a06541f3853907c22d445e8846b086204ac433c86910ce10e4436485f85be276442f828113c93dde16f8bc110d6171c2ea856e97af0b7416f8225044614545a88bd704a6010425281d10c921bdc7bb856510d62f027bcc1d10a561bdc3244f7785ba0b7c11285070a2a14ac5eb4119856a04642a7820d04f609b4371866f0cfd3c060d88f008b7b1a242de451d808a181417f45198a3a14627bac5330a82349a7b9c46b1ee3170420144f1816e13c22ccce6b0b313dbe04f81b702e93db60348f6b9d2207427b4c1490b1210c27b3c5f10a7215ba7b2c5f50add02ee05c80bb005d3b3e2fa8e9c8aeb3b3c1754297826615d414b4f638bea11aa79bc1b31e6d3d8625383049d832824017821904ed348e276850095a7152c1428568951f3b044dc48b7951e230c44d840d116d2a3e5478d2315a5395e4dd898f0832212a44bce57112d) (q (ReplayFast.packedGroup 6 0xf432c809299b33fac66c833919a93fae19f833d1c953fa607d81309b7336e41a94fe78536098a7f2c3d31ed136de56e88c708162b526d5c0771b5536c66d88cf906ee36da2dec54b0b79025e04b8db71b620dcc6dd47db882e1f6a7f1c29d04513f861e983e8918b004c4624fd59b223f5464a4fdf90963f7620488469fb7105c20889ac9fb3213c4dd840b136136ae0b280a292eb011c4ba46a18caa1a8474b4c9b9b56326419c8c9a9b570cf419f8daa87330df41cc4fd793260a344bb4fd58676364a7e9c28310753f4614f81f29b6b104c4204dad92ae13844a6497582da044401280a2812f025c6d783791b59025e1ba837f1b69024e04b800301251b5e01c80671d761b5a383c71d0e0d0ade15b82bd056225d215bc969056e261268ccd1906ea345a7e7cfcf1b5a0df46784fcf87060dd46794fcd86ee346a72cc079014d34be72a8e5906ee34ba393c4d30e4d1c9624f87248a4f127429345cf807e173a7d9c1b31f65057e21d815e9e4b00f46c34f1380823c4a5f4c03f17d13c2605b8f24826f04dc7844f1b83623c6a7e5c4a71f953bee08f827883eb01140fa429785720a5a384c1a71df50bb617687088b5b070c2d645a7837e169a7e5c04506053f262538f0c9efb128c7be4f4b8ac23d2a7e3c4b5096e176a361c2310d853f1625586509f87152c1364fc1827e10c2197c059065d3efe0c8818902e138fe02b819e832b065459547578a3208a23aac7550eae12623e5c1a7036206b43e54e378db61afa71ace3506fe0dd471f4e359c6e0de471a4255841a09527dec4ed16c13eee27984989f6702cc7348ecc8e2b17bc38a439b816a13b41cd4f0d808a3c327cac07903e53e362e185cb0b453e1e2bf8217058a0aa40c882729edb10dc7664b7389da2dca0afc1350352057a7afc2830502230a7a0c45b08ba2a2c4878447151922be21c88ae96b70fdc28680e516b53ce628983de9e4714542a24f13848e0742764c2590a893af6012801701453abe00083049d471a843254e8d82da3d0a745c53905a518a630686288c17193c3054e778c261a8a4fcc0511ed9219643289f910d12196204841710c9360e06c83c08e6706cc3994d7d844e0ab2293c5910a4d31a601281108e4701443914c6581d604421e4c5f70792190231ec63d07312d2e22f845d1695317e2118710986f1454075825b04513066744871098032f5c7a0830697f70154259831a957b105c55e4bf5899a0de4211834c8c0318043494be986ee39ca080c1010d2d2f9622e8461176f021426d836e974b145411448c5803a028a433c45b08ba219a45fc45f08ba2d0a302c0450c0920be41788c5117a111c45f48c5887611044624b93816e3c8a5c3c45f08ba2a7421c8aa496df06a4365cb6f06391a3e20e86cb0d1d2dfe2f684ed03622de65b082ea96e717ac7668b6f8d66140a5b0ceaf0d092d56789859a969703b41ef49f9882227e25a1c2fb1d792cf62f98e9c82ff112404681a50bbe0afc0bf8f38951316240a482aa90ff0afc15c887e905f20bc5448830903b2dfc40e4b2780aa0762584c07106f63a2a32cc61d0cb12be625c83308c3718ac30d49df89b60db242fc71310be21be038837d01211c4e03884cd0e250a5626682948bf739dc2fd471386fa0a52080c62f0201173e19c847d87060c0a167c5611ebd08de23f847d073a0cc400e836a83eb00f401b8c76832b2cf42538045032a1c820efce891ce5065632586951ce60dfc5a1410383ea049c0ca81df059e040c11b823b16c1040e2538045020607443258695060a0cfc57c4103808a129c0e8864b0d2a39cc182862d059e2dcc070810302aa0cfc58442cf894e01145aa8be9049a0744325862d059e2c9c5f242cf82aa2fd20efc19503ea049c0ef886f04c6129c0228af30c9618b434a8e730b9e0b742e38b730b460b3c0a6810301c22fd41bf8bfa83bf1c4c253804515e6192c34a8e7316e60114579864b0c5a0b744ef8be5164e05340ef82ca964f04ac0824af3894e01140e849df81c2129c02284cb0c9618b434a8101060a2bcc13489de95e70cfc57949df8b8e063416f846b08321054510853f13bd21be4378b5504a63002389c71316f208ec5fd4713894e01143028b7304761c4a0cac1f5024e2fac0ca8b62960b09a46014195808208ec070819503a2192c31681010256300a570c1a71e7121c606c80a890df08f411d8b7c8e2303943884721894e01146c34713894e01145fa837f0c0b181473947118a1a0f42361c269051d19a615a89488ccb1a2439041f5824e2e540fa8b8c8c7f17a417543f1857e25d2117c37f060d07d65708b8707e22c745a5822f03ea04bc574422f85ba08b41178f83172507d65a584cb04d2171c16f85d503ea03945d283e5176e15bc2b3887c8c473aec03441f59696132c1348b1d01b218fc0fa8ba50072143410986690d860f4416f885b05ba0b7c086886f10e21f4441281370566188a0fac4cb04d218fc5d2850d042619a434a81f48c7f132c13483e5176e142c10986650e22159c29543f1970e0384021823302560404315869303eb39cc7ca8bb083bf150c168412785ba0b7c0938b05172a2c745b7822d03ea2edc12d851504b22d2c1158c5f002e00945a58b9303be0dc474641df808639cc34b862f03bd07d60938b95160a2c745b781f51f420fc20facbb1091e) (ReplayFast.packedGroup 6 0x144628885131f81428e0a4858905511cb6396868905d1428673d90808287050c01743dd87ba1564803509f86ba10b221ac193086916062c08585093142761e98aa6a1372f2c18c4e8989463a2284cc64d1fbd425e25b85590931423e22c8455211d1b4632686d089a30f4c54c407388b2115403984d106a1425622c845508ae114c5678321158141e684290792115424e32586df08993b2e7658c1ea12301ec053508f8d3a1a64354868d069e000c181508188b211548404e89860a3a24846c50908aa115c1e54e3788aa115c284908b1c6e0f2a845c45508a6422a844c45508ae14248448306a117164422550899d120f2a843c45708a604a420e907d0d761b22842c45908aa13341a650838d9a1072840c071069d41fe0a9844ca0fb115422b80e3079941ee1a790799d021b6283bc053063141d62668352a0e700cc0334e53836a394a4efc08513bd41c6164849aa0df006401380a68a4b14944c94f798aba100a657c4a51ef1146e65783391959145e28d85170bb5143e288850f0bb541b6083810b018507fe05b81fe8aa7154c2a884988aeb06c42ba506b836202d42f68e9589da3a52834c86f0cba1c4a2bac575019d419e2f885a2a0cb06dc0b850638aaa100a600c38318014186196902b20bf12f42ed505d9f8e13224e3c4ed09de271a82dcd29040941660d890409e333c6413b4f3987e63ce41f5505783620ba282ac1b10bda3ef417450538bca140a828c48d090a132280fc48d203d251e10282088f03252c4bb82bd13291dfe3bf8781005d19a64a3866912ad0b9e15e85e316aa0b9a827c539093541362a1849a820b2e4c27886b70cc503fe082800501fd2dbe0df80510c07180c0e549038bd62dba47cc8f91205173e24f85ce8fc306ac3f045e78bca179a805c55b20153fae2ab8fea9fef0a147fb50018ab240027bec0391ef93f7e2508f249fb715847f54edd858e3b721e4c2f3079118f622c863c9fb33f647ed8fde92db2acc556841711550a8e4bc896d11a9052e04082a301e6052a825c4b509f918ce31982e2a093064421850379ce6112c348c6db0d211bb681b8a688a0317ac37685009b6b36d481c504786ee1472822c9770e2a263a821c4bb074613f2726ce4d12fd41067788db59d4236d27abc0731ead3a4674881ca95e72bcc79ac4a7008a3cd26bfc05100a635fa785caf31e163f2a7b5c0371ed60192296c50b0a5929ee284852c8d9717ac3654a3f947e29ea43ac28310e93a4e02880371d2607426ecc05300a23762020c041191540fe25081d0a07b127c75f48319a3e20fa2ecc8310bb140ee4b2883e9fa717b45b08ef294070a145014a6b92ca3f4c42748f394d623ca7afc9a1082e210a4f8c1ad051a40e22ecc9f10bb125b6159896c92e725cc46f4a6b851a29aa510cf5f14420a3443c4fd79fae21023d0c1ad034e20aa3a5c74b0f4140e62f682eaa06f298c208888ca06b129c28e4a2b8806225a3a5ca2b051a1d2a359c6b309fd291620b84191489393672688dca06704a46a850318a7615ba754c84f082a264a727cea11de125ce15989729c9b0acc4b84db58bda140251fc417112928f672b84171b6920c64f881ad034e20c247cca3d056a0afc47c4a3d947a0acc49744298ae604d4220842891e723cc140883294433d7c51047a18f421d7a47dca3f056a0afc47d4a3f92660acc51f49eb88860c720edc1b303b51c2e4f58e4d0e160e141c08e4e83b702342228ea880ab01540ed4b51821a05da3fec18908d51f860d681a30fc10c7e02a831e8ff71ff45a8828d050a1fea3fec8030fba0a043fe49d38816274a4e8c41708222742076c0ed07d136de3948c3707d50c8e191805a94d720a4141882494571d2c14187468f431e84140879a9207240c51582b914d523de15a88f6917336dc81888b9118140c620b841115a122e620488b89cdb138473645e78bce17a45334ff990f60a0c4474a079ff2281a760c3d7080127c60da81a9035e20a24f7cefb1d8127b64f889ef087227b2817cf4b112d40b62558fbaa05712ec1965029837611aa784c021003a004c504805a916f3c244544897912e22da2ecc88d0346240a2ebc5d90b96175c2e18fc71f7611fc27e50278892110455346d7893e1b5a03ac07700ea067a812c3eb07e6144c2a25023803a0cc23ccc40910ed1d2e3a582850f31408613e895aa03f0084198501d850e255280dc545047140660c885fca02f14fc7b25015808e0442809c1c904e93eee25a84c889ef13dc7dd501191be0afc4e04fcd9c823f3471c49678502259a807c2c111a114c62988f64a01b3dd47c6500b843609d2804c3d5200f10041fe8121066140164bb828112b9400e17d82f707f925967d189648a3f072417d851f09311d0e3a0874309311e363c5878d093140061ea83fc9e1329dc20c8aae8d6b04dc35a8f088c7715cc09a859b0c7605727ffcfff051a0a2441c4fff907e0a2c4a44ffd857e2372774cee906391a863508b269ff7061c2184ff9851a0a045114ff7822a3f0a729c5ef1ca5018e7b580629feb01147394ff3882a105c52349b1881e26c27f8c2870502251272ece5d1a2634241ba8d0c9fdf24e41468836863f12cc18f4fed86ea0c1a7f5c12304f12c4e5898642964f12cc5934fdb9fb63f627f1c0f31fc51b8e0d382bf0dc51b5636a86808cb300f432c8f988127)))) (q (q (ReplayFast.packedGroup 6 0x1eac1db83a90e721f045bf87528cb70bd417d846307d2148c32d840b0f5e1efc29c853f185a1d843a28679087217843be81b5057a39ac2cd465b85f60bd41f48523092a120c248848b0eaa105c3dc87bf0a7214fc61687bb0f2a1ed421c865b0ef91ec63ad84110f851ebe204840b0ebd1d4e3d887af0ea5256615f89589b630afc68f40bd877a0f1405e83a69b1717b42814d4d987a353420a84190f85353661e875b08261d7a62fc10d0a7e3b823acc08d1f6505760d3813502b9166e2b985e30b3519e63ac840b0f79196e24a84830922122c3aa87b50f7615cc17342978cf20a5a0efc045094e0dcc0ef8c5e8527155c13a41c581ca0a4c0e2865b1da92fa6740868d17d132c609e82a48c0b129c3024c678f8a10f43de4c63805a006c0884969842e09d413985c912d1316e1248af298a317242df856e8edf17c4818476b81b21c2a02ac4b300a916962e485a4863b39a418e47698ed21dac3b747b3813e0e4a3d7c41708161ecc61e87ae988f125424182f505f60fac62383e88ed71dac3e247bf805a0bd400d82fb07d60fa429f81108ed710ec3df47698ed2110422387bc8ed31dac21c8768988f04342a24c3d8aaa400a61ac191031205ca616c13f1e9116ae06385aa98532e9439480f30bf93076270850098073f9c1324bf99f9e36c25f5c1a908763ba2045c38d01152f8e2538f9697b73d7c4ce4bd388fe3e6a5d7c11d0c592dde2aa8ec096df17042004b41823a1002595c16d2029206e03880908fb71f6c40d4b0d893e0bfa316c5550801120676980fe88f304bc7ce442180a23e42032c38300ca0e146f743cf810a136c0f843a1a1061a7a03fc07f07420da21aace771f390bce2448481099108de21089de80cb0dc41a380fd070a01946a640fd895639d2045c237073a0c4c00980151e2e0cc2032c371070a0df4045801500ca2c345a0831280cb022c00a838506e203f46ff84ad07c20c4c65880651bf903f61c28cb1070a014c6c58129067a0bca045c37d070a2dbc2438b7701160f846fc8dff025203f46fa8053067a362c179c49d0c5903f61a08baf06a9022e04583851bf9022e5bb8b6f08fe121c1be838506e201941898013002237d4198839d1bf1004609480e305e600ec029833d0021019609480e305e600ec19b83411bea014c008c3f7079e11e423a82d70d4618bc309801101fa022c03243cf8252038c01d805307ee0f3c59586c4975f004c5cac39d06612dde1c28cb096df0e146588371070a0df45b78df91bfa0dac1f08dff073a12746fa8129067a014c6c5862d84a6169c7b5864b011a18b407f4b6f86fa0e141b880e31bf20db41b58421072a0e746588df516c7014c19e83f721360f325a0cdf9046e37d2595c62f0c2603f40468064961b0d046fa4b0585663bca57dc5390b4529ee1068de294d7117c79345198a3208aa14ec29d045505ee2528e8e81a3281c46340cb819605ec068496983220aa24acc5e3026a110457049458362188605a862107351d4618e8f3b08551ace3598ecc8e9f1d443a7802e926f24dc80e88ac926f0a2414688608eeb221c500827d13cd180e25f84c3093106560ca8b1c8bf729ac81d45299eba26fa10cc97913420a34421420f890e11fc26441d5838e08120e9c21904e5049e2fd81d882072e544ac81d5020630a401e820f16c6049c5f58f8104a62c32093c4cb05be08ec09381d31289083e5ca8103007a30a40ea895909960b7416f822317d6049c0e989691289074e0e0820f041a074c3ba8602824f0b7c1708935041a24da081c1d512b20b74595812702063dec5f58bdb05263e0c60e41d583aa2bec60182df025e20ea0eac1d517d62c1426541d5845a25645ca84cb03820b7416f82e11776049c616803d05e629ec5b182571f42096c6018c1d0a0e123c61e81ef094a072c5ed86430c921bdc5a0852903aa24e2294c2b5050614a25a0c22d05be256c15a85291f4620ea53dc2df05ba2eec61682f3172a049c01e8c29045a29ec2654b0d85be0b745dd8c2d05e62e542658127007a30a453dc0e316de2bea4b4c231180525664ac82dd12d2300c140883c92b30b7416f895889c712842718fde8bff0a0442645f792be25e414189a0838706b40d887d880df070c03785f68a3b2ebc2ff851d009230d228ec5ff094e2c34623851d08ba11841b88eb518a20dd463145ff961a2d0401e85ff18ce129453d8c511b0e192c34a8b77186a311c1824b7788ba11841c6836706d211fc00a861894f717fc63384a5168201c41788a7b007a06fc22d84611b0e2f4c321864b186a17dc308861d17f22ddc25590bb00ce024419b83711ce917fe53d85fe97a7129c623904694f701445e945ff968217fc53d8c5106fa318a53dc37108ba11841b3836918c611fc00a8383186a18661a383128bff2d0430c8c5117ca2f8c03790b7186a0f8462d82f30bfd18665a082f100e242dc61a85ff8bfe2fe453d45ff807a06fc22d84610bfe186404890bb819242e61a383c2a16f129c28e8c47866e117c230833b028e311a53dc3e716ed1c66252871914f542d603c90b382da03647a14bf981c603845fc88bf18b542c628483d0a15f129c19f851c96272c4c6c350ad827e06e40b950ab8aaa0ff229ec53d0a5e1262854c2e109f2176a0a3c4b90659050e0a38142a14f160424c83610865429622b83ab1231) (q (ReplayFast.packedGroup 6 0x1b5609a8e6f0daa1b8a0d4c13503521d422acc3fd1e961564113448d891a12e402d802e8e9311ac0c48f4e8e8f110c60e46278356018431390528e8b00d457644bb8976417a301ce87164d006e00d86028a7b006c29e47438036429a2c0c01b0b011cde00d90968287006c0a14731803641b2377c01b1d611ad600d8f308aa7006c2a9467b80363c1a338c01b1e11198e00d89ee89ef006c27b465b8036403231dc01b1ee902ee00d80ba8c0f006c69345b180363b122c4c01b1d5515de00d8a088a63006c733402f803600ba24cc01b0931125e43289548927006c32b84d90a7912262b28a3c890b177c799442b83620baa1eec2bf0b110c8e2778d8a85b712241ee429d8afa168a0eac55103a90836079829c82f700f40bd41c3836a070a0e9c11b03a5022e1a0808a8187006c0fb8119018507fe220863a83ab12248044159818a0c8a0a4c5510a61023e04782b102b23dbc09f809f004e124c1d6836f011e05240bb8f2b093505663c184930292023c15881b702b20364158415986e205dc0ba8e5f1e7a1c2a08bc5eb0419023e3b181170e6e045c0ac81c9038e0524773877b03aa023a09bc43f0d69023e0d381c9038e0524773877902660ee43c181190f1e119c2f68ef10f121a1c2bb843f0cfa10ac5708137011e41a477f41178392071c0a48ee70ef2125c3bd81ff026a115408c81a501660b6c08b8607030a121433f86630cf61ddc82b82e31d3216c413486ee822f072432d87771cca1e1c08b87408cb704543a0449782b205242338788890b046405982db0392181c33f90570bd20a4c3c844678be63a9a0ffc1ff05661dea0ffc1c9038e052477381d50f3905660ac81c9038e0524773846682b31e2c3b181a90392071c0a48ee70ef204cc0ac82b1090a1d8c3bd81191d8619fc33081ff0f0a0bd41d68782890b114c08c82db092e1214249848d03f2196c3bb877b1d861a1c0c281150e85196e08c81f9039239943c3845302320b6c24b8485092612343bd8ec30d0e061408b87428a1708f42858cae82b31e2c0ac81c9038e052477381190cb61dec3b1878f03aa2c1417a867f0f0619845c983ad0f09196e0e481c702923b9c08c877b0ec61cdc0ea813301663b0c76b867e856304640fb820882b307240e381491dce1de20a4c11903921dec3c982b10cb61d8c0d387090d0e1a0431c86b70df219c43b9825f04c203e429185890f1205243bc81331dd60564224844701121e0c3c583e707260eac1a484f10f0919c63bd87930562196c3b187090d021be40e482390ce2148c14985890eee1e243a281490ef1196e39887790f260ac43bd81c90cb61dcc338874505261dda32dc1c90cb51d1613d8a7a8e6307240e38cb085631dec0e481c705620afc152813d0ec519c624b81c9090a08b480d42b18ce21dea08cc1190f161dc410382b08cf317ac27686371e6d19b6184839285631dec3c787370ee219b43c28745011213b42f582b116c23b0a158c771055e19e4398877905622d443b9474589da02d40da85eb0e7b18dc066473b8a8641c239ac10d02e119c615a8778823319c41da8119090a123476784c88cf30abc39884678ef607563b182b30ef106862f68fbd0e11046633887710cda0ed480f81c9038e1cd47b181a10312062c33c906303aa3c642e885cb202e0b2c233877b0f261ddc3bc878702321dca39cc5cb0b511cd61da90508cf307240e38187031619e415647318392071c15282a7032619e62e581d48ce31dc43c18207092619b4013836b20de19c43c78679167a1cdc3b1866d011a06943c2878909da02d41a58f1c8cf317cc2be870b085a0f842d146718f1e19c433687370f0a1e4c05a85df1a461c3438786b70d123bdc1a5878902921de43bd82b520ad19c627087928cdb031c27d81d48cb7043412f45898882166a17ac4451a3d05260a482f48a8f13d41024495837205c2248c13d059a05da245c1b509da0b9a241c07b1e051016548891108822a2a17dc5e316aa0b9217cc4470e290bde01c872485eb07240e3858905590b9e2f68b78859f01842ba425589460c12106c1b30e61077e2ab827883b734bc6958e5106fa3492089ce351c8238e41b98e44805b1744202402983b60234121815a80470b0c7a3401b805a0bd400d82f705f20bec01182cf20060ffc61e85c10b920624235842d1a9a0fa41f580f90052044411685430ed21d2c70a8af31b2d00a617d82f500460fac61e810d188e008c61e82f705f60b3c24a802d05ea089c1f48edd0a4621ac17b82fb00460ffc80181130a8e30f416780290f3625543cf820d03be09b2014c02905ee0bec01183ff02260b3c20b87470e8a1d241068fc303bf19c4336825505621df2014c2f705f6008c1ff818920061704235849509061244245878c8047196c01187b700522cf47678c468053196c011877d0922122c24184950eaa00b417a801b05f20bec3b383e907d61efc08887b90a86097412d828d0f760afc7018e071bc6382c6c781df1c11008e17387bf05ce0bd417d87b100460fa41f5854318c5008e3be80230822103c3d387c90eda0eec3e3873b02fe0ed43d640238efa00b4011802900361d7c3b0873d081a1d341dd875d0e6a05fc1da874e85cf0b9c3d88b3d188d0b9e3be8c2d05ea0bec1f48ecf18be148c29c875b0f7a1e5c3e2840f050e15cc3d282e718ce) (ReplayFast.packedGroup 6 0x5060a28141005d0fee1fd8f3e8f230a041468a188173030405c83c28ba706dc2e9443586c2161421a83a68f1b0f4c84f478985361ca23c3c5c108d51e0e2538ff48ef3030c102476782c2067a3abc53102163efa3aac1a7050e3fa235cc6b9025e04a469a46b9992a04ac64140dd81ba1d5225dc0dd0975124e06e84928a33037428c465781ba42a232ac0dd0ead182606e905c80eb037403a451781ba145a287c0dd0a1d17e606e90608bb703747e345d381ba3d4a078c0dd01e116c606e85b08b9f037432b405d81ba01722e6c0dd0bb5067e06e819e8aa7154c2b745c5925a1e0a295c6990d1a173a28ece7d08eb00f47bf4461826a2faa1fbc3f70631117e01b89f888bb00dc7b08ebb0601116e1c19034866b0cfc5f14301806e3eda0e7c33d0f5906763ec87d708121f720cbc0130d71063e3e8827b0fa5037606e851c8203095c3b340dd8f1a06740cb810101ba2fc41188b9e81bb0404116819d0ef2063c1848c2701ba065c19b837108be11745a183e9186e2e7c7e582410d2e3084326829b17be1d9c0e78b32820306743bc818f0612309c19b83711e162e7a06ec19d032e1de40c78309066e0dc422f845d1e720fac06e801f117e0c046138b6b17e208cc080430188be118419a419d832e1de40c78309033a174c18088bf04ee11d42958b6717de04ac119845b04d22f22295c45f0ef2063c184845d08ea3ce406e8301117e065c19b83710a562d640808247171114ae23a81970a5608cc1188b4e8a57117c3bc818f0612117423a8f3901ba065c19b83710a5604045a7445b88b6117c42d88790f4e1e6443e41018256010c080868a8a571de40c7833706e23c2a23ac47506022d2c28383e5117e065c3bc818f066e0dc42958b1718da04bc01c83071d763e72295c77906e2159c25182ff0d261bdc293852b046a2ff223ac3010ba617141f2856f117e065c3bc818f06122fbc62082350ace25540868779061217342e2845b08ba2bfc09785a3105d0c060c7877906120fac1f4819706021de4184833706e206742e98279179e2e045e486ad1f962d6c5df43018ef20c241f483eb062a0cdc1b8819d0ba609e435683011d2e1e4c3c38c3104d2015432a86951f962ea2180c3e907d61a64346869f0d82174c0ce82790d5a0c543bc837108ea1e1c5f78bf305fe0c042388e7088eb1a8c30482d784d201520cbc18f066e1e2416b8be71786065c3d68c12832f1de41b8818f066e0c24603819707ca306c25182ff0d2e193416b8be715ee00e45e28b9085af1e240cb8779031e0c24603833706e2117c22e8b4307d2304c61b83f705222e447e5868d0d321aec57b805305ae11d41e58423181e2f941c78bd9165217e460b4789831e0d1460541978ef2063c184845f08ba118479c801f032e302c19ac4b90669065e0c783370ef20c24603837116be1a2c34b861300861e247ce8af6831f1e6c3ce8c0b0f3e174c2e2845f08b6065c0c7879d0f2e225c2b7853f1ece2d7c3bc845d0f2227b40b88b9104761eac5f347978f361e74605819d1786174c13c85c50f4a1e5c2b783e50d5a304c5f387ad87ee1e4c5e589d88f4b1e6c3ce8c0b0f3f0cf457b479d8ba6067413c85c50f5a1e943ce87970ade14fc3cf479d8f361eb43ce85d30f5e3d9c3cb47af88b6117444c889b087222823d2c7ad0ba6067413c879b0b8a116c22e8b9f0f2e15bc29f87a50d5a2fc41188f6713d91e962e9819d04f217142b7853f07ca0f9c3d2479d8ba6067413c85c508b6117c44b856f1ece14fc1f283e70d5a1e7422d845f08ba27b413e8a0f081628323d6c7ad025604bc57347ad8ba6171422f845b031e225c2b7853f1ece1de40cb845d105e219c0b887ad169e08cc3d58b888f5b065c0c7845b0ba6117c44b8f6708ba20bc0b887790b8a15bc29f8867048e08c45ac87ab96863bf23cfc33907ca0f9c356879f17311e9e2e285d30a7e15ba3d2c6ad0f3b1e745cf833917311e762e9819d04f21de41b8879f184e1e745f8479f88be0ce45e48bef186209a411883f713b91e7625382311e191e6e22f8461028d1e5e22d845f112d120602184808f2b130424c479387ee3a5a3c8c45b08ba10147a0843b087224523c7d075001e42c2296c4a5047a14b23c6c45f08c212e41a2832c8ee71dcc48a4789825204ac57b41c58a1a07123c3cbf307ee2fc23c2c93714aa221c14589e68ef31de422e87870f121e143bc840b170d1e2622d899c8f0f1de422d845f0b9a171457d80f48f0b22bc45347838efa248421c891a8efb10ec2238aaa8ef31de43be47458c221d123bcc45d08c21de41b3477d88b611846c1877c8eff004c7d5476980a61da23bec77d168e0dec62a477d870a0de459b477988fe11742308eb506d21de400a8313068e1de23bdc0f907d91de63bc8c3b070a2cba3bcc37f07022d1a3bbc5391dc91dce47b88fc8ee321fc41382b510511db62058abc8ed30fdc09480e3083a1b2434c86bb17a11d9e0758b2a8c03128c1bf85910c020c1a3b0c22b044e096454445598ab204741ff475f99da345411e8d008e83094c6a5402b8aaa15ba010c78b0056008401380190efe10543a0475d89c236d236ac4410da91d6622287588eb70f4c1ff475580b238fa3a9c5eb1de91d460468ce08e9f14e42f8829c8e9b1ad40b843c987923e923a5c0c5005d1b8e1e990191e9d))) (q (ReplayFast.packedGroup 6 0x1cc60c5873102e1230e5df8bcf118622325e7c28b050e29a25d7cbaf179e0e041c18e2c979f344c1bf8d10977f25544f4828d10d1230e14488c2962f2f3c5df837f162d2f46083816101ba00ba5e7ce171c5a0dcc7124bcb94aa294420b88869793029480a4bc58a66150424c4b4184562eec5a04bc386fe365a5dfce1506f2384a5d7ce171c2a0e146844a21925a126439b8a209653362411a8db294df37946c8823d1c3128b61308f9f04c9283e5378b29196d220e47c8771082e23ea3b8c771141e224c159888291f723ec5164ba997c6380a5cfc4b9074d124e0e3849297330c9c02d4b91868a016a0f4c1e904092e2627d85ab018e416a5c3c21704e912f62198278865f3f6c196832f097a09e25c0c4fb17010fee13a83fb04e52e06063820496f304341f94a3f947e29da053c38f014d030e0f380c296ef10cc13a44d989aa13642e74b6b82da21c25b3c19304092d86077822a92433acc0ba46298c5203fa069c10f12410176069805c96b713bc5994a6f867e0ce465c498d931e26344ca843920891f263e48d8e9413089c0bc8bae940f281c5044a2d96b628b415c8a6e8187030c2a34b5f949a221c2088a5491472a6c54b8411114525c64de897112fd2d6e47d89049117222c2048890884f04d42134b2f8a7e0fca0b5c16b02ca067a47bcb2f159503ce2e888f681df03bc0794b599a6205546c04b55827e4192559c98b13632acc4d8884e9567103420c884686cf134c1b348ab89a60db226bc8ab1542104455944d389a6135a5a7c28d20392d1e5a384069317262c4208411132516762db859c948b29144bb48af83160e9a16fc2df115d2d2e7518e9693cf09944f38262968f0c243cb4b37858606f255ac5d10b96148427b4a25857e289248fc4330cf5202655a8a55057e247a3eac7d5101a10444044479867a11e20d4c43b03511df6222877c8ec314543b0478d807e300221ac5850f1907062798434823b04745bb41278382049a014c44500512cce2228902965f104455c4b2b8436097a126c24d049e357255ecabd1305295e6a1823b1b8123fe52b844711fd19ee809867a96530cf47084a218a2e100242dca2110b52c5e1ba8e2281e703cc0cf4145804a05146be4b05996e0e0c65f4aff86fa388a57dc48f09b2158c2e64af78a621002517c2b3145d14761be851c940f3fcc503888495db06bc4434ae795ce31e41ba8c7e95cf0e0c1bb8cdc81e30fac0788f38920f110c22289068b3317842cc4ae19ffe213c80e89829377212c4dd828d12fd1fde3fb85cc95573c444d9466992ae2aac4a442b7856e19a241ec83d107d28f651e900f130929ee53d897e94d7020c1b4409d8132027401749ad94d620fa2e9c2d30ba60b32377cf4b080d1ad609086ee880f1ad420389ad10952af647082bf13850fc615983f095570afc46649ad880e103c4d64a9190a2110c421483d90a20ad441e4a7b9ffa26f24b8c2b512e129ae42882bf104129164ca82bf11a528f615e82bb11c5101e35a8407082a211a35ac841131e102c4c541418d6a050248ac4891d52395a09ec13d05991ec6759870a8f2f210c4cc840b133910162028797122a10ec54645778322021c2bb427785be15dc017819f01e609da106c20d0f61287629c906680c700dc03148bf82da22fc1694a1984b23c8a45fc257117d05060a082d093db27b468c4a1385ba0a6c2e7826293db0df46f541ef83de07b423f89ec8ac712dc2b14a0f8ee220d2506c05b0d6927fe0f781ed090e408a141c9ff113e21cc141888493ff27fc140828d142528264468a4514d1256645088851056256444c455b8ab62f52503c41311212076095812f1909160640e8580810302047e84a0189ba12624fcc08103e5275642b89d113a927be25184a7207a36f243fc4a90b3e18222c1c2ad0b0621fa4f6c0150625279e10b82d093bb17442e1856e93b3160c2c3801a925b12e47bc4921821200ba47bc5c911ed246e70b8cbf0676387a47ec5d5033628aa377c0990ddd23de26e843290cb007443248bf855a0b42457c4330b9908fe6cd8d85047e34d23fccfb5202915660bc85588fef29ac2ae84988f9f1fe43e782810fed216e502885b14d1226e0d787d290ff161c24c487985c212ec75b4877825e04ac648481d9a4204ac63747919a2634341bc8d108b033484639455b8f220a1450044338abe156c24c419d903a06720a1c581028610ca433c54b10ed135e26b85cc90cb009409247b18f62067a42dc28511191f7609787dc904f31cc684833b1a150fee02c83fa903732d419f8e028fbb04ac64447d9a06632d20b9c193031605ca3e8c24711c91f2670782531aa11f1e1d383c08f8b0e4432847c3849636a203ac075014d1f06075802e81af035c069819e827b06dc09e81708f7f2e94112811b0f551ef62f887bb8b12168a3dcc53f1d151ede1f083fe8f6b1604216447b88f62eea3d8c0ef02491ebe5dd826281a3281c7fc80d08f5b297c1408a1c8f57077c13c84b709911e9e71481531a1d1e9625084a51af11e7e29883fe8f3b00f440d479b8aaa401a271c4cd09c51e3e29e85528e6b13346dc461b859a1cd4168436f89ae0dba04ac07102a600ec04a861b01fd1476038851c8de71ca423dc50516850bc624e84cd05e2108c28486f308f61aa4360878e8f3333b46cb81531a691e5e2238439121d) (q (ReplayFast.packedGroup 6 0x13b406646319ec60f0a2bac2bb01651466138851888571f6c40f439997120822137c449088a26f2136ccd912560cf419f8e4906fa3472059c0b3104104c618a83fc816702cc63f40cb8bea40a2059c0b311b2104464880b311b2103c46940b38e1e238463b80b30fbe0ee446a88df0766235c0dd833711a206b40658bdf024f0cbc7a540cb88563c3c47140b380c2237c46885ed0196232c05985751fb62f7a065c8df11a217b438788e1035601843ae83ab11aa1d940fb839911c613847f588cf17be04542ba82eb1b6a02bc05886830d0e16e427586310ce61894136813104de032c070803b024d0e6638788e105c223447f583990e1e23842fa85550b9a15ec46f85ed00c206ac3b188cf17be045417586830c623c3c29c8131031203e451084ab07e51d7646f88d711a225145bf83151e962f7a387c8df11a2106446983af11ae1c3c46a84ed019a3212387c419076a234a215c4ed0eb90e661cc88d30856238420c88208857277441088df13e223742e184e70a7e14e446688e30bbe140c814870f0fbe23443448287085527c62318c7f1041033605a81ab01990e6646f8c91104231fc1d788d709ce0ed41dd88d50fbe06ac05a88d1019b0a344f88db50d0e189435b83990199324626388e098ff31fc46e4c8587761f7a63fc41711c2105463bc4c711a531be55983bb1fb131b620a885095db0d1457c452b8a563a5a05bc4ef1d4a02dc7414a61a02609d428a8498852f0a5c3844a299c9e0c8a4e2c3231d423b0a454c9c514a206b445449c5836a2bb22ffc5ff130123ee25288fa920312942538e188bff17fc4b1413794b227145148a61026e24024edc281050e276a39cc5c30e712e5625c834517291d261e9874908d617247fd4b21806e2c82634c3290805319e207892898c720ac22488a093d334a41c9430d861a0132434c843082a26720d7c1af10d206b44f44c5f811e041a62ac70b01e9311e41582bf110931062558312987b13bc820485d80b204920d7c1af036a217261dc2d30ba73efc2e94abd957a10644d64a8f882e2a3a489c913121a10444154c31a0222602616cf791565309e7c48984984325e4729899c86df0e4c14e836f0b45306e20b89be8b6b16d42b44ae7894213947ef4a3d8be640a2495cae7125527be4f78ebe8107020c1b5458384b2160a334ca3d0cd12c160bc83e895f71ddc7b34a9b840a2e0481549ed93da3f324ccc48b1535050602d81408b0b3da469481f30b0a10b246dc999134210344c3487591b6306a0e1c1c310e927560e189d50356200255cc49b059615fc2d14a03830e160a36ac9a311aa25e436a899a93ab070c43a888c90cf1524433492f86ba1262495ccd519a20df463b489b804a0f5c57b45599e96156243ac1b3113501d6054804700e9195e0b181108abf157c32b47cb8f9620a23d6c87511111df670c823d1bc91bce229845708b22ae22e2c6f307d507a60f485c5123a24bc21e892a8ccf27544aa4011802238a22bbc57703bd10fe1208b0482cb0dc40b242f186f20bc21a9ca030f5907a63be843e817f02fc0f44007806e00cc01c8cf11cb60d1c1f38cfb07c633d428480050062199c189838d19e633dc21183d10d820dc4001800719f20bc423986ab06a51f060e487c08f7f14543df47b189aa2bea0b2c1650f6121fe2d0887e983b09247014c1b937a26cc22088dc982f0d142014c13848a319411c4a03851a280a043c1910332021a607c7c902ae05546714bd184f206641024bcd802a31a2083c10b020e00ba56dcebd20291f266a88e0b02a6341a3e1cc1101523b64115424d92aa20e420b8950848b093456d82450f8634da122c245048634f2126c7c9049a366c1288d3497530d141d34159823e05625b3cba91b1d2b6e1238241049235aa558c27504e628be2e087fc93e71fec046828493ab23ac1468822887f409c21f49d39cea05da4e8cb671e41176e2ed83c490c33f8c0b847c7878e1b52314c1290c5102561bd80948bb70d043e342b98bb60ae21f7c95513e6104443043d587aa0fba456c413082a22b247dcbcd039903b61f480ed07bd176e3b8841911f515f62f98f0f0afa06342ed42778ce209da42cc16717a110fe558843f15b510264ea89d1081221624e8c9d513a2274a076c0ed07e518a63148068944b16dc280485589da204a204c409082e2152483c0390086320a47fc90711fd1dce3b9808d0fad20b619f833d1bd91f5e20c840d10591dce20c840d0fad0ae63b98a2f144a0a4415c87728e971ab40bc83ea818303043a54c0b941a042c0bb4c0789ee0efa28cc0ef0a3116962e085a498030efc81483bc919337ec1bb8d04912309542518eec810f021c29842a79122232415f8832854b0a9c15285bf030e11aa517ca2f14912fce5f9903897fb17042e485d10fed2fce75084fe97e3369469b815319dd01d60b3807497df3b4466a838518ed1fbe3f7808d11b92fae1b2802e8f9f007c4f2418f831e1f3a4b5c97712d60ad44ca4be799820cfc70c4be592f20a344d04a0d9cc605d46f48a0c92cf21444b3898497bf208414088ce8fcb1f943e64bd99086257e4bc828112bd120e1c7848297ab212c4bf828112c11f963f287e6979f40144204bbf8706334a582c24f1c31180e3018bfa91e72c14639428591e623c44148285120915de0cc85768fe71f9c3f9828d0f99) (ReplayFast.packedGroup 6 0x83230ec10310fd035e08180d681bb040c06e44bb820612ea30bc1030ca9182608186088a2f040c28b450f8206143a2fcc1030bf116c608185b08b9f040c2e745cd820617320cfc103033d18567a783d32091183606c8ecf118917567018d8f066a32d22e3c24900cd160e7ca89e8899b02cc1f8c3f1184d132e4ed877488bb130c3c743f78aaa3d3a1a9c5f10a7200aa170c58305a108de11b833d0672330a11bce33067e3312036c2e11abe01246728c891a6e35a47ef82e11abe35a469b806d1ac2022c1a9406d9ace0b846af83470c8e1bf432586df0c861a646b48d3700da0e1432b8d63071a11741ca83c508c60fdc03385911f5e112c11b8d4887ef014c1708d5f07c2359419e83f688bb0b846af838d068e01b41df43539ac6195c6b342e1991234dc19f8d51025e11746a0406d80da35a406c8ce5070a359a036c0d919ca01b46af8d6905c234da036c34701b233946448033019235a41a984cb108625e469b81ad1de23f7c33f82070c96198449d861d09de01b2265c0d919ca322401980c91ad20e346b18d67099a21bc30a861f1d021c04584871b1aca0f8403343539322267c42683b9082a26e2160c28712ed0aee0258c64834b0eb4104419b90da0afc411418d831a066c4eb82bf13c5066e16082bb1415063647888e9057a23d2081c103034a066c2e3818d0baa11ac20084068207040c25581a50b8e06342ea83e108d615bc26484b911f90b761a987ad116907f6250845e834b0d1c0814195834a1f843e54103820607f425380451b0e192c34a82dd1f620bb40ca42e1894e01146c3864b0d2a0bb216ec10303fa2f8c19f8b0e83fb040c7d88b1d05ba07f40648f8485bb0e045d541fd89962ba4028803f05ba0b840fe8e6117622e8436b9069066e0cec1ca89ff173507f601f84cb15d22e0c7cc8617171a18343ef4091806a18a2036cf99012201b40fe48e18e6e2bda46cc8d91ad2339c0ab8d7491b323640aa81511a59236668d81531c8923560bb8c8f0165233e4ef90a31a5122ae48a8555080d16d62d785b48e6b39d4132431b80a60cf418d463d84b22e92031c8e5001a018a013c0270c79195e250873489ab135432b47df807223523b4c0c70fbd01d67d880748ecf0cf43b4455d8be60a7227ac55d18d1070e4ea8463038502fe27a80be8147011c05181671f621d9a44acfb1119d21660478c0a85430a8450947bf89521efa3e4c04710b1194632889d28f2b13143ca47a58bca177c54a41a5834606940d387d28eab303c3e48d1102a235620f2c1e50c3518ce0d682bb0c661d52322c26318062eea033cd3d0c8a019c6b78c931a8a3574097845c8c8b019c6b7833f1925019e1a38d3d00ce0e346b98d771af2012467487a50e69019e255831300263f1472d8ce9192622544558067067a35c457c8b95072a35cc8348d7880cf324c03380511a89019e6498fc519d222ac69e8e5b00ce18343228fdf1af122ae06483c4912b22ac6bc8fc519d2324c4708895025e3572455cd7909560c4c00a80131a7a3f146748b7d11c635c425c833315f213241ca85550bea3f7c3a4864311563a0446c48e3867a324a39ac37d00e23f7c39a84cd06fa1c3c2208ae691c30e146bb48df825e2c8246ed0990d5d23663898d72846308c403240a780f6029a139cfbb173e132208fc11f04e5226e44d85c90ba2137439b41e1899e01ac0f041cf9bc632d46e28e09039e381246bcb3d1555234e0d68a2882df3e544fc816e916f079410448ad916e22b451f48d189b2124c1d186578406412a074c0e90cad2326660823d1955217e0d181a7107d1e7616c82d512b514660cf82ab0a32173231ec4990c0e02fa0fdc3e91cea0fb20fccbfd07f904ce012801503ca1de2073c33f15e5037e0aa80fe80df129401b8fa880cb3634468864b0d2a01bc6f988d300de37cc6c68e0109422344325861d0c22037c06480d91966341446480651bee1e7432c8bc11bb9037e6c6806f1be6011470088d10c9618743218e8101be341422d833710be37ec659833706762c646fb40df9b1a01bc6f980451c022344325869501be004c65980e71fda37ea073cd8d00de37cc0228e01094223443258695060a0cec5ca8df681bf01bc6f98d8d1c02234432586950c863a0472c8ddd212237ec1ba8fcb1eae0cdc1ca83be80df01bc0248d0480df037c0378cb281bf38040328d8d0942234432386fd0c863a041c68dfb1bfe01c4073870f088241d2037c3471b1a00f470088d10c9618743218e810c9e370c42f8dfb011637dc59381f700de0f3c6ee406f97fe363446886431d020d1c01e864b0c3a3804250885f1bf6022c6fb8f8b1a9e193c6e18b2705de014403286fb03c62f5c32c806f03f207ec46b8133034a037c31e48d79b861a6419e8bfa91ab0cfc21048d386e21e0a468cd8d11a234147ef8e0091a3363402487211be52326029833b20e51e766828d8d1bf623243ce48cf80ba2b6a466c16d00ba25d2465c129067e1202292c525132921861c780a89043162450045698bd215a2246c051164104e60c9813909191d361588017003e30443a6481f90c205da3efca9b0b5502067ca80808fb7115c22a8a9c810302040b847658c0e08223b1c9df07562eda348c6911ce505d60ba813b18bd1d760478a0c8d6b023c35a8e628e1f00f47c78f248ce73ad45358170819b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c360833900de2c6c029845508ae0f9459d83cb079a11c400283048b4f0c7c591437980de2c6c183c3e500a5095628680e51f7101be5a28379165a010c037837108ae114c18386930d9a09542d3841c84ab04a4571406f86f22cb40c185b300de2cd459f86910d1a1aec83e8b3b168a09541bf859711ba13441d983af073a1f5c5988f0106722012348c379165a010c59f822f1689169e1bc8b2d089f0cfc571406f86f22cb4021806e86f3014c22c83e1167e2cec83e86bf0d52113c59a8bf51689095622a84530086127c1bf903680df05ec5a2405380a6169c12a8b1b168a01bc3f08b3f06f22cd4227c08b16620e84571425580a6169c5a2806f0fc2095459d8b3f1c6e0dc47c543a188ae114c094833d0742113a2d3c04900dd113e22c845720ed09561f1806f8db61a943f0844f094600e434882550dc21bfc2d3871718a60dcc73986df0d2e19340374717808e029a37fc44f0db600e434886a504aa011c630817b014e313a36fc7e10b4e305212ac44f0db600e43f082550dbd1b863f08bad0b4e2eca36fc7e116ea169c5bd444f80a62cb43f08c3918660de461585910d4a115422986df089e053443046df8fc230e461983791856014c59686db0d4a1b8432683f3090605b436f46db8db62bf21bcc37920f11b6e5858b110fc2169c0228aea8d4b1a9406c805315c51a9602986a50db51b7e7658b968b4f128c2d346a580721a9236dc0d916591a9606c86918fc2128c0298b45167e169e1bf8691211514b603d807911e9127601c804315c9095622b84531efa04a419f868e82f721bc3528fec80a71f8412a849d00a600fc1c190891ce61a4c36e895b18b2014c3f08255007e12741c18e730d261b744ad86970c9a1a3437d8bad1cfa05ec116823d18462fdc39487890522078c5f0405384aa1f8446b87ff00a60e3429680f911a114b646b87ff00a60e3436d83e316d9014e36d87ff04aa1f841f18053169a2dd42c8895b0dc21b7436f864d0dfe1c5c73e817b1f5e14b4116806d16a61e245ab40538fc2095446b87ff0db60f8c4688945175a169c32186990116311422c84571616014c3fe494584aa1f8422b8591070a256c37086dd0c9a1bfc2d38faf170a277c4a2855d11b923465d18c4f16da256c46885a68db7235c12a87e113c6313484686bf0db6256c62749e38ffe0e347c583ec93b73d642e0874893af06e47e085bf08d527561ff8a2f07f9274e56c8419117925161e98aa48fff09543f08b970ffe25146178e3718652516619859121161b8436e86df0c9a1bfc38b8e7d02f63ebc296822d183e2f743c48bec91af1f8412a837d08b21c4c35586dd2116235c61948dd88aa115c229909d153d235e1be84590e261aac36e908b0d82423462c8bad08b21c4c357864d0b4e0f8c5ba431f88b2115c18f447d80e2116422a837b20f6237212acb1104aa30e446b8c4908b2115c229833d00a611f418c8c530d3e0e34366841d02523e2c5bd48d784aa30e40458c5308fb01c412a8c390fc2116422a88d7069e1aac36086dd211a31741f1847d16f5235e1bd8c6088fb2374630425588fa1f84251803f11ae314c12a8c49065a2c4462e833f1d1109563f0833904aa1a3434c8944865b116422a84b9073a2c44196833f12eb0f4c53f495b870a422a23ec47d12b60d1c61c495b88fa1f841a38345066e116422b8c2515fa014c18c86a30c9a12747928b968fff0e14619447d868a11f401f82fd066e1f8412a868d0d321ffc43f83831892251619d8b108fff116422a8453076a0ea43ff8ac090ff115c22984d1075e21fc1e98a9e89a3116422a845709a22a5a23ec3370fc200fc7448c5d08fa1a3434c891f068a310a48fc33b160d23f61e986f291eb2f74471c0731855237622a845306f641fa46bc37717d2420239bc7371eb1234632686e0919b17d4015488788aa114c46b47e18fc231aa43fc45508a626ca3ffcfe10de51f863f08bb888fb127c23e47e18fc230fc58a833f0fc230fc79a87fe8677116422b805306760c62437c37521091ffe7d68b148fc31f840248b488fc32c5422c84570fc2312c0298fdf0c861a643fec33d06311f8622c808b0fc2315a3fbc4590fc3237438947d78b76294c22c8a4b08a6294422b8a4d075e290422a8a4f03061f843ff88870c4e1f5c52a47e188b2292c22983b314a11f5e2fa87488f9331c464c83831945185e6d689528b7b164429645a99b220e0c6cc42d985b2289c5198a39146228dc51a82e508aa15cc27685bc80d33764034457f878e10a206ec0dd15f1139625084e51b0d0c3e3eb8912847f15fc11f859f061e2cf42f983b50f7218222bfc23f061e0ee41588b3d0be61f2479485a90e7215ec2bf8f9503e600541f38afb0a86185c43587cb8eaa02ca3e4c5f3077208243a085cb040a062c23547418be616a211fc5f3076a0c3c1dc82b1047e12fc3dd423f8be61ff418784c9097230b211dc23f0e82019c11d80648e8308f43a047b18be6168c2bf849b167a0b2a30bc91f04ea009430b44f989f208123d6cc6710651dd65e882088207040c5b0451982061462380c10311a11b5e08188cc83f3040c0fc46b582061ad202ec10300b9195608187c88927040c24944d982061362077c10301dd05ae081816a89a7040c269436782060d9a078c10301e118a608187b08c3f040c3fb420d8206) (q (ReplayFast.packedGroup 6 0xace22a845313660acc229837b13390ace159845908a60eb44d242b380760bf415984f507860d5c1c944f588b2114c1d489a485670acc03784530fde267223ec06f0b7611460a88fd288970a8c0378b7b02a63182159c2b308a20ea41b882a300760bf422a84531f7e0e4c1ce835708962a2c83189d288a30a8c2dd817d0b66114c0bb82af06f61f5c17486850e06140c55642b388aa114c22c8ac10de60a8c01d82fd07a60faa151c45105660a8c029845708a60f941bb842d085e17240c88f4f1e562a7a228c2b30546014c22a845306ee3cac55344318d82095215ace7b04a90ace151805308aa0f941bb82b307561f5c15a88a70fb62aa45da84510502285215ac4570a0a10b40ab85bf056a2a82159c2a300a60ddc1f2845908ae10c40ab82b3152d10c6151837708b2115454c805305463caa1bbc03b00de0ddc1c08c4e85470dec029845508a60f94151844f08fa0e7485583fd07fe17240c8843115b22a9c45e83a908322a2a23ec37b00a60f94151844f08b2114c5648bb51436297422c845311660a04228c5bb02fa0b9a227c45908aa27541ce815715322b0c1da83b914fe2044227846b031222c431684191589113e2dd845908aa060c2fa8ac50c4e22c20abc7490b82055a151c5bb08b2115c22582b3152e2a843ed8a4d1ed20ad42df8fc105450ad622b8a4d08b22a5c2dd8e9d054742941518fd2856716ec22c845508ae0eac55b8abb14b23da451d82b51d3a248c1598fd2856b115c22c8455156e3da451d85bb0b7e17cc7e08abf12460ad47e9444b88aa115c22986f3153e0d5c567437b807601bc1c1838118c10596029845908aa115c22983e51ed22ed45678ab7075e2a12067cbad08fa2e8a01dc053019e00ec19b8165071a310400c837b0ada15ac29784d300350dee01d8337019e01bc0b2838d1882006400a8053095a0f8422b808b0992083c0fc836d06d60dec44b83b313ae15f43b98ad7103224a4532817f15a90dee22b8aa3083222920b2c0cf00a60f9c037845508a605941bd8b6d189e2e8c1c2815321263f7a1bdc7f7169a11f45d6416580a60f9c6308b7b08fa314a067c03b00de033c61c805309520cdc229816509920de42b682b120521e2a0b2cbc70972309418f81650d450de602984a9066e13242b6856b09a61e3a0b2c64d089d055e2df8614819f30e45cb87f7185500ee01d816502ae033c19083a9089601bc1bc837b18663efc1ff8c39070a2372067c44b00de0de401d815706f62d9422c817d030616cc2298451102605dc15788b314ba415c34386250252033a228c06f06f200ec0ab837b08aa114c225845916aa2b02225c06f06f200ec0ab837b08b211541d783b5167a30e409f8ac315321384563437b96ca11641bd83af076a0eec228844b122d11460598459011a1faa1bdc45908a60dec225892486f7114c1d4837b123a112e0a98c3286f70ec422987ee82cb055c037845708a605941bd89270de60ea41d88a9f011a205a1bdc45908ae0ed41dd83af12462a5c046880e82cb055c01d837918660dec0bb845908ae0ed41d781b9152e05940b8415786f201bc22c845508ae114c0ab8a85150e29f41d583b314e6201c046890d027f04fc24a415786f200ec5b2806f02ae30cc0a9844b08a224220abc03b18660de4037845908aa055c0dc8171027e29fc1d58a7508a30e1461c415786f23efc029845908aa114c5458a810f46144409f84a909ea1d0a01dc37900a6116422a845708a612b40ab803b08a2169c32e8a8b15022a1c3d18511027e1d0c27b8171065222ba32ecfbf00a60d043db837b8de60ea41bd45a782ae3efc22c845508ae06e40b8813f0b4e0d041d78e9d1ee22ada2d3c05308aa115c54283e116de3a72228c1571f7e014c22a8457071a022c22881b902e23acc09f83af0f6e2a12228c08b02ae3efc22a845708a61144545875b150d1146045838d1f7e014c3db837b82ee0abc03785bb08ae114c54f86f3070a0ec4568881720b2298a01dc37902ae05340378b7500760dec2288c4f06fa3182228cb0b01160e84622437b86f60d1c4c3437b86e20e3462790810cba2ef20abc06f02ae0e3434f837a8897116422985a7076a0ea4492437b8d4a0e341b88b7516f62db484086ab0d821b3436e845100da014c256845508ae114c1f0844b16e2162c1bd83cb08362d5c28385651d911a96572838d0d3f0dc402983e10612169c0a98c59189e428483e415780de0d1c0ab463da10e310a0abc053095a115422b831307c2005c00c869f0d4a2b945ba8b7102ae01b41bd8b5704b2145431e82271ed22ed4542437b88b21154072871116c61afc5b486a901162db41bd90808d4b054c585908718b11a7e02984ad08b2115422b845312162444486890f13b60ca404587b48b4f1164229890b075624421bcc37900a601bc1f3845908a630cc61c8385131e26241d5898686f301bc1a2805306f2165e1f38c2488a3115422981570b2e11421bcc3790d221a8c32685a718711a4618f8bc68b4f0de4227cfdf172d0de61f3805280df014c0378b1b06f20f9c596437980de2c6c029845506f22cec22785a704b62c7c5928c191eed169e2d38b31089e0de459d82fd00de2c6c029845908aa115c58f8f770d1a3a0435d871107960f345928477001e30dc3a583511ed22ed459a839d156d169e2d386990d1a) (ReplayFast.packedGroup 6 0x894114811b04f202841638515059208a401282250236028c0b580cf0392150407940cf840207b2051c0a10b42167c29c80a3072612b43368608814702841638c370a2a0b2440f818b0452089408d8729167a09e42e885db07d502862a08f29014205dc3568c3702163b6477d88b70f810286051839101460824050809b1e5207241c780cf040203940b386ad0caa09da072c0a304120e3c0678515039203940f38499167a14542a18119078616ac19485c4823307243ca40e5a09a1ca41f540cf84121ce428a81c91db230dc0b984f91041028e794851501463b6472c8017008e30d48268279044d028e7948515186e30d40518e59002e09e411540a38e723ca428a87750f8502660fb81190c0d01ee376888b0816105c532400180023a1203bc001030901ce00086f480df16842cf85cc80a721a44c34043931e02cc2238994807712a42878498801f26543fa806110a1002e25c879b028d0006007800b008600ec19f845708a604a420e86cd0d260c1424f8001176500ee57580018002002c007805308ae114c253803b15ea04ac00e85651e261b4420f403b8016003c19f8129019d00060008b010002002c007833f0252033c5ce400f8016000401d8053001e309425687c5066e2c041f0863c801f003c57e800f001600ec029803509722e5c0398c05048e036438082b118722f7481f864300de3a041bc88e280e70074029406f801604a422b84530c961b3c20e400f807601bc029400b800200ec029800b001e2d945b4806f895a015e1a087c4801f002c01d808900a611540be800f00f601dc03c805701320c1c04d842f07ce14b46158bdd0d5e197c4cd88870fda26dc4da84850b59015e01d807900f6014c1f28bcd07ce08b412d825d185e30ac5ee8bed038a307a007c053001e0f9c02983e500ae30bc116825b17da3014072850d04aa1b14335821304d22f1a02bc03b008e014c1f28c650ff230bc5f682b502c9003e007803b02da023c32a400f8002165c029400b80a6002c1f2800f00ae2dec1d783b500162dd41bf84d080af003c5bd800116d2425400588fd00022da422b8453073a0ea41908b6d06ea2a7a007cae5067e015c22a845708a62a1c0078a8a80af2b9419f800116d2002c1e3845908ae01bc53e839d07562db402b8a7280df2b9419f800b08b211544ba8ae5067e00045b4800b078e11541ce83ab16da003c53a805786e60b6a007c3d30017003c5b8849d15ca0cfc005812f16b90076254801c801f00ec06c8053095201cc02b812f067e01bc000845708a63ddc34686931d021aec366841b0aca003c621801d89722ce2007c0010076116422a8457079a0f2c007847706a23024606801d1729015e0378183008a000401d8b01003a2e540bd401d803a015a039c2a3066e0cfc583803b01b2000401d80531602028c00e807b00f227945818aef176a01cc35686ab08622bc2051c00101462c020bdcb0302f62c42051c2b100a612a401d804700ae2e544f28aed0a6218b41d2827280af016402b80a2854701bc067c45708a61a3c7bb400b88ae114c005841c80df115c2298ba715d600e419f800b083a04bc5c7400b88aa115c36486cd0d761a4c1e5847106090006067806f00020594353869b0d21000601d806f071e0dc400083390d321a34005869d0d52116422a908f08de0d32005cb0d18a5000601d806f071e0dc422c845508ae0cec19c8319062e002c000846d06061a34740834f1605060e06c803a80df060c588818300de0c1c1d08b7a80df060c0378c5c8307033c0378053030630bc57e83e507422d920c1c2a300de127c159837f03060bfc346869910fe247a159c2a300de0acc24e83050d1a1a6419d8b0a85b72dd4159c05307ca31620c1c03b011216ec22c817d030616cc2298a7714e20ecc53c873d10090a8e0678339067a2bf20b2c03b06e20e3c61c90851855033e029806f07ce0f845b883a1160d01be03780cf0d7a1a6c18f8bc7009200ea067c06f20fa09540678165067a014c1f38afc82cb059401d40cf8076033c0b2c04916c9033e02983e717da1ab40b28c3680df116422a84570672033c1e683cb000a01ba067c45908ae1af4360869b0d260c5c18c846d1d5d01be00684711f4e0c6201dc2a300760cb4037833f15c901be067806f00760a8c1968b7507020ddc159845908aa29d41d58a7e819f0a8c196803b00de2dec176868d0d32033c1ab8b68819f014c151832d095201bc01d8b7507020ddc067839d203e051c25c844b05b624ba196c2b3065a055c15182b3065a04fc1bd83ab00de16ec22c8457124629642288aba865b0acc1bd83ab06ee0cb4067806f0b76116422a876314b62b0c228803b00de0bb434986dd07061154229844d0f1a2f821bdc06f00760ddc19683830566112c1d9837a88970a8c01d82fd09a20faa1bdc06f00760ddc19683830566033c1df839d06f601bc01d8377065a0e0c15987d70546115c3ed8aa1027e11f448c437b8fae11540c185b31e96055c53a88a7142a202c167c281059d0dde06782b308b2115c1d783b506f613442278a96865b033c01d845508a60dec630844b089a1b6436e86bb0d2641f43458c5d06720cb4624435786762b92067c06f06ee0d5c8408e810d1a0a8c01d8783019e2d321abc377054600ec037845508a6313c5b68153089a1b7434987831745))) (q (ReplayFast.packedGroup 6 0x17cc0c283f2802f00c403185f5068e12ac1898019097e1e3c2478017068e12ac18980190156301a00bc3470062018c2fa84bf017a300401880630bea0d1c25583131cea00ac00c878f091e005c7b183ed030e1d0c1ef40bd868e00c425f80630bea124c81482891801025668f885714522302031c347078a081c1a3840700620d1c1e284ab1cea01241a98063078a025409e8176812b0b4c33480b300a63f6c13780bd0ea9018e1a384ab06a612fc0558e75009214fc131873518a20abc031851f07a6025404590631e963efc0f480b300a602f470e8cbd067a411205ecbd50bfe347c3978984812b12ac29f87351cea04640f784dc80c714fc0fd4031868e12ac18980150992083c7dd84b7097200c405e836d1eb2225a018c13f068e12ac26484b9096e0bcc1078313002a004c73a80490542032406d80d507660dac15182630e6a00c41e3827100c608345a18b5513cd018e116840313b6049c7df80b30bf61b5402a80950f321e440a984a5030604a4031403185420ecc1a384ab0992035406d8207027e12e425b82f30092078c18982a30e6a0abc73a8263045a00c4009820d04f2085c0c8849513ce162c2ae80b311b604dc02a80950f4e1c643cc41378166217c7eb82ab026e26fc20c884c826f28a409b42ab9fde250209bc983081a04da151c3e107fa2aca150c34709560c4c00a813f099212e41078e75077e0a841048b890b56300c1b683e10b090a861a383bf05132e0410442778bd2178c56f413f84ee0d1c25584c909723eec1078313002a39d402482890f6204fa148c5f3157104fe1a384ab009209dc09f8e75040e035461d8e750ca2091433489350c2e254c4a48eff01650a261e280bd06da2d5414482d3048a0932144c49b05963da41e9889684ef0d1c25584c9097212dc1798313002a0f842a283fd112e09c610784c9147a15f478783bf06da062c139413f841212ac02483471cea0c4c00a83c5077e04fc26484b9096e3eec1078b890b560db474d8fe51ed217cc1f082d3048a185c46c826d861e1eb4489413f8992121c09f849506da064c139425384a6040404a426788ea3f7a042c0850b0a277a118c249046109661f089d484ab062c072411984c60a8408c83ec848f3af42ca8778845720043e98417100508460c9873083c710041fe812115d906fe433887d0a9e22ea077c4a10e1d025666083471c5e0154077822d01290036472864b001a1d1204ac1290092345404a8e270116388419e884081df01547178129068e01242558d1502a60fb441c80b304763efc3d5817880ab356412a8ce300aa354c1c0824680ab09546718d351ab2356c32b8d57071a356c69a825519c6356407786571aae022c6aa82ef1fbe190c3278699094206fc6208d3f002e321c59384b300aa078c082831a83c7099c37d84cf03c6190414882110a0e08ac6a540ef81de0d1c6a942559ab201246a98d5b06fe091e3028d3481df0cdc6ad8d3501de40d2114c56b09a600ea01fc03f007201146384103891e06440cc8531020607ac155421f93522114146897a842706c40d5883e840309ec41d417595f605d20e2c5f11dca15ba0bac73b15c102760db8f2f011e02740ba8176834b267422389a2830b0c2c3dd418399b6337c28e8c7c82fb0e341d340ab81560ee41d9817c815706940be818501b212d42e8820709fa175c05589dd080e3d9c7958177086a060a0d2c185011e12d42e184f308ba24520c1c8750305061606c80d5096a1744103818513ba07141d680ab0a7e06920e4c97f145224fa0e2c1850986277406c84b50ba20ef4279839f0746298402981c51882006429e41c59cba09b45e74185840e036410785d7205a410c1cf83ad030906967b38f2b0ba61ee20c2d02f115a09b41418e5c82fb081c0be418389ce17441dc8183130221344dc87151a3e0a1c2ff8973170e254a0c1c0b30bb21b2c4bf884b1fa639341738281050e29ec4b08f8712a105f62eb80db1ec60ef20bdc3e90a2e03b20b5c94b058221020b3cc6d13790596416851a81af035c19f833d1ad9046626e851e808300dc0204101848e171a077c37f1ab1035e6458339191902ee1ae87b480ff330c6698155191501be29c82590b4201fc3a58db7053602ec077806f0ac2035a077c0bb0392046206bc5d1041208140c5846b1fb102ee03f82590e9636dc10f82c70a7215040b285151fc616840e48fdb01de17f428283e5020210cc138836501ae013405d8b91005d040612c807f1b6e16840b285410a720b1c3a5821f0a2a3f6c0778505040e072403784d309ee412a077d0291e7204045e683b718aa0ec41b4407f87c203bc5da807f0a7231ba077c51504b203bc03f41658b3e287430e411b97020692077c22701b6035407741198c760822079ce2b1c3e32fc3b38d5a814720cc4148289104501fe12c807f01420b2a03fc07f053612b405181c9002e03cc11f838d0cda42e444d8769034903ce00b861880ff12b428a81c90eca145412c8227053612b47f185a10b3e072403782df07c203cc2fe838d00fe03962a382088147028c28a825901423af4113829b041216842cf855f03922f1431d886109b9028e28a825901423af411440a18a2a028416482c70452028c072838f1821039605082c7014634a428a82c90452009461b8c29103e062c39389468147145405082c9058e) (q (ReplayFast.packedGroup 6 0x9ba01dc02b0ada00ec15884bf08ba063c263820901ca2e040c586308077063c08984c7097e00ec19d82070ad615b429f8259011e11742698229015619a404f83e700ba0c9c4f684cb0ba9096615782d31d9e24fc469897e822717ac089818f897e15b40e384d908b9044e29f84630676044c16684bf098e15b40c7802108b9063e2c38258822714fc26384bf00760cec2b5856d0952023c22e84d3045202ac33480b3013e03e41f383e500ba11843da8113064e266a055c08f0a7e02ac15b89d91ea102ae0ae83e70baa044c3d984ca813f023c263815d015613344ec85ce807715ac01d818f040e00ac04f8f67135a20fc4e28836813f00ec0c782070056027c41f42598156173a04fc53910a2015e0da80570d9613bc41b4057836a06dc2218843075a027c02b8255855e351c41e418f8076131c23183c3041212fc2b5856d170213ec12c403b8076212c76787b880af178c17486850e0628a473c84ed10a500ee425805709b200ec06482551ec5015e04784bf0a7900ee02b808f097e131c2b5856d095214fc17d8a61007602ac0c742fb8a7e015c263856d045240a40c7422989b212a43d5829303223c843df4057909a131c42084c706060cfc19e808f097e15ac2b684a90a4620fc1a785cf0b6208a42b889d910a220f47068e071c06363c70282fb00ae195c683434f89ce0b9c0d880ab0f990d362798ba88697148c1818a0f00aa04a44218c63110a0bec450434385120c0a19dc56b1ecd0ce606c8e5c865b105447c40c7818e2ea2180c0371d220c02101c2b104120b2c10181e700750cae2a5831e8653096c79143278a7a134c7954325804e082218fc5690cca18fa0a1c14307b62faa18ec7d509ae2d7c5bf83af11450c6e81f864b0c2207f47ce8dce86332ddc435431789da414a189c0b5061f13b47568ef6861b3bbc5e983d88617150c3c243078f1a32a2181c30b060e0e3465e830319750c2e1858017192a181465b430b997e0dc400b8cb706fe32f2183ccb706e2181464a4303809231cc65f865719290bfe65f87231b9504fe253813e85e71784221831c85df16bc2db8502852f221414b8880859312ac1a18f928087010c8224171892205c2150c05519061f7c698426f9086212c5ad883684770cf41aa8792801b1284094800d207d08961378f1a83471544290415d8fba1f620abca2d044900ae01589af109a055c20889be82af213401589af098e103c4c8413b805626bc426813b081626e209dc13b076a264209dc84d0056103c4d7413188921d42015c84d005626e460d802b1372131c20a8990805700ac4c081ad1d9e26fc146863f0d0e19f435b81a3167a27040ab89b50ae63a742e083af07760ed44d387f1133e0d2c05a843d084a0e5c1e38130805702cc01589c1130230c409d896305020be44dc823b0e121a0437c86870cfa18e422083dd0852057429183c70ef504ee01589c10166260438486870cfa048c15089bf07ee04ea150c02b138202cc4c08417051a26e40ab8bb50f8e26d211dc157136904ee5da857f136900ae09d823b12a614ec2f8802a847726fc60d89b90032068e20c8990827704ec4dc80b313020a1c38a843b136a0a8460d413b8166068c51e801913021fc44c882870aea0b8c0308687027618947a2423385922532033c23b00ce092411942ed8a522682172cabd14890b7e5f78c7d177e337a16dc39d07250b66247856309a508d630e819681df0df4077413982422e62067c191027101e60c48234802b005403c407d80fa033a0b7c06f143101060228040810302040b7424b84621df209dc2870c6504e609d8138846b066435a4233846a092c699406780ce0194119823a80671d7c118803319f50b2604687e28583167482042b5840607cc2bd85cc8567110c73642a38bc227aa150c5550dc50a6627781ad05cd0a26094805484ef1d9c6854079804a01e43bc42719baa392c66a8b270c1601a2137c4ef0c6d00fe1748ef104ed00f64198287120900ce11a8cea80170a1c4c2400790a2265420c89c2800b0d0c00540039cb600cc1f38e5b072a00cc00b8183000e0dc41f18005007a329464e8ca10006327a002cc8118f231f463d80038a120014001842307a239ec1a74033807e07d464c803319e105f615883c302fa0f1212cc4930add08362ab867a83f7081c49c41ef8bd217944c041e38bc61cb42cd402d8a6200bc060832b005a0e9a0cbc2f31ddd061e4f9855a830b0f0c1e2835b074d05f6060817c825704ac3e8408d811a02ca0c1c38d002d04fe2508e16827b015435c812917c632da09bc8c9192904660b18169033d008e0118327075e2bb205fc045120d008e4ea900100323d8c7778f6307c20f1c7a583b50032055c1d780bf0bee1b547a583b51ec60ebc0ab83bb07c202fc1f28022817f17ec08c40bd83ce0822031c5370f29008e29f853700460ebc1da81570ce611ac2e185bf0b8217741588019003a1e547a5840309ba17dc61a81dd055e25e4172867f0cee018c14c899a80c70b644fe4019967a0ed41dd80a91e1e06241928063003202f41dd83eb07ae0ac45e2818b061a2e4401780bf041104665d78eb5162d02f67878189064a018c00c834104b1018e0318f0f0312150c7728c1680c72cf41d7819700c60f9457689d480c73c3c0c483af1dca2bb4201403190d6015200cc3bb0562) (ReplayFast.packedGroup 6 0xff47ec4091806a00ec0068347003a0242056c035001a0d1c00a808f0076007425480ac81230f9404840ad87ca0544048c3031b2235ec6c98d95007208ea01ac0910606015401a8129001a0d1c19b803b003a36446cc8d7f093e188c1824091801a0d1c19b80150076007404080ad193234e46bf8243012205546d740ad8d7202b46418ca30486127c2408155194102b605f86b9015a1a5c182849f00d234ec30782430c56037c6dd40ad817e1ae4317861308420a841218b5901fd02066ce8d9f1b4e325c01c849f03a60c1203bc4ef0c0500be2c38b511ea2036405e400d8076005400e802f0102003403b828310d6150c05683e705ca08da056c00d007601dc4b2803b001a01dc4358543005e02044d6802f0102003401d8077050a0a0c00a801d015a01b203bc00d005e020401d84a9099212dc00a801d1fb609d43d5826d041606247878197065225a415c806d02ba01dc056c23700920f8446c8c8f17e20cf425087d101c638f203bc297114100360178081007612a426484b7002a0074181807704ea1eac0c48f0f032e0ca41168969068601543b880351c0a38346c7833d0019020600a803b003a2cf40dc8197021a2d4461a90ad00923cbc7b98f3880ef0204181802f0076005400e85230d5a0f9c5078077025a02b45498a4705ce13b42778a8313960eac2d588cf170102b6181812d007600741f38a0f041e005404784a90a4610440568a4307ca07e2056c31f065616e41738a1081030c0c01d8015003a148c1a18077141e0cf402481831c3e364c6858e1b0eaa03ba03bc885113e21cc3d0832a805f00ec25484c9096e083c00a808f003a148c503902f112e28ac0fc83e507c230d42ec802f0686283c08c889e805f40bc141885b10d608dc20a84130a860a9a00ac03b005e245401d80811fb617ec03b801507620edc017803b015a210c5e5896d082e2662056c01501b20d1c5d74077802a0edc06c803b01023f6c1a3802f0a46216c5d7885b1152035a00ac03b01023f6c1a3802f0a46070c05680d1002a035c1d4807714ce287c1958adc80ef070c03b80cf10aa0b9a06bcbcb155e0cac50b40cf80ee0b9c5bf85b9063e2b2a03bca5d111a29a450285e7062e1c1c5694015807600bc05682af002a347c5e5822b019e0ea45b980d6802b00ec017834701023f6c05680d103860ac4291801512da033c16a8e9f0d0e10ac03b8417065621ea03bc6250076007480083a906063f6c1a38acd1446231c05a8f37022a04a403b808900aa053c1c983e50f2a24c41ff835f0ead005601d802f068e02047ed80ad01a2070c29180150456122c17385b9063e20341d48814802b00ec017834701023f6c05680d10606070c29180e50752038404486790412035c17385b909ce0c7c00a88b51d1a0a22072c03b005e020405682b1055e00744218bcb0782105c4e29001139e1e542d584db17010386232803b005e0d1c0408fdb015a03440e1852307520e4c1a4831301ae0b9c2dc831f007626a206bc889082e297a068c85b01a21fec2fb85eb07520b7405a86791d720c3a067c88f14da105c53340ad805e0dc41e084a90076020400e9001041216ac5c084c11dbd020604f802f807612a40b7801d005e09741f286d7156227544358081068e02ae5d7803e810300ec11a403f87760ed418e402f807600bc7ed808101560d1c1dd83b5015200fc42185fb175d02ae04084a9007600bc7ed801d0a464144107861d03f21cdc1f085fb0686283c0554081895200ec017801d167a06e40319051041e13247dd819703f224b416183e103320204067894680c706e4011403f807616040c38342805f00ec254802f068e187400b831102de2ac41dc905100920abc00e852301ca1254031883f037e213c0ca803f0d061c742fd856880c700ec2fd8342805f00ec254802f204a00ec254816f0c3a168459e83bb098211ac16582030562280a017c03b095205bc157801d015a0b0c162806320a2083c5bb80d7040e036c06c83b901aa0134072819f10ca07c41568571005e0d2a06bc03b095241440b7820f16ee00740ca81411936336450780d702ca1284070812a828300ec29182830686063a031c2c5058600ec00e83bb076a0ac410480a9009a03940e381e700c503960c88193028102b601d84a902de033c1588209015a18742d0859f0a6a1e54558862905b2026426e40ad85a206e4254803b003a033c1048b89056205bc29b8e9d15620fac2ee85bf03c60cdc26083b50f2a1d341ef8ef906923b7c07280ad0bf600ac09e830f1089078e01d8ab2819f00ec25480d907760134264861d05a2033c24a41258a260f945dd825f1ddd01d6608877f024a01d20e9cebb08f1071e25484c105c1069e6e48e2d03fa365a0c7c83f109e211c2a4831e82330cac439410782320164083415389c2110c35941519e462f4c18c411382ee210c46a80b3025e1d52055c82b113a226444288a1034e02ac3d28c4703fd02ae4ac8899110a22840a8815303c500be01d8fd900762b8401d84a90bf62ac40b7825b007617ec4b481d3015612a4595802f156613041dd8324805f01f40e3803b03da07cc103820f007600741da83470ce200bc02680a9215a3ce2055c03b0952027c055820715c217ec8058099040a1dd40c587868157082401d8c6e813f00ec7ec405d855613bc4dd8b3317ca)))) (q (q (ReplayFast.packedGroup 6 0x25602683b7075a0cbc377409381b2020c0268bd500ae04bc20a82df12be0edc5e74091809a00ac61e893e810f020c043810d10ed021e06c808302ea06dc026802b107e212c10381b5106e095461e4083836e015c02680d90106101c4558915021a14fc7aa83d51fb62d041314083810e036402b83b701062ebc4214083829a020c094810d00a9021e10380d900ae0f3c1c9805700820f3c19c80d9029a0324421810d0b02024c35c4083997e32dc1838c7280ff013448a4057802e0edc1b8804d168e245402b801707220e341d683b7009a0c440ea8021010e18b41f08c5113ba137400d4057802e0edc03f8057107e020620a897680af01fc0ee8057002e06d42f78081040e0eb4175867f0cc221145c988368103081c02b807f082a17bc0da81dd002e0eb41db82eb0cfe1a143308703010227244e3850281030eb41db8b93131101fe026801700ae01fc103808102760a6449f4081809a25fa03fc1dd002e0eb402688b3040e0134460888d10ae2e4c33087050645015e006801700fe081c2fd8c5120ce0edc1b8804d168e2f3c09d8bd502ce22ac30a84150102015c41f4081809a17644d6882f012a20fa03fc017076e0eb4093801706e201345a3407b80622a3c17640778a12149a031c84301f602ca026c04d0772032c031884300e310644d040638776032c10783b9076606ec03180dd0106005c3b5406381960ee400b820701b20ecc03880630e160d2401582ab043e02dc03ac5ed03de260a038c3b9002e0104026820701b20ecc06480751faa209c48d82670cb224ec4cb8071020901d61dd80cb077217dc7ed88da80c7005c5d7404d87720eec026898680bf03645d7404d809a036406583bb1fae2eba026c3b9002d010600989ee807f155c0068f64807b12ac264403b83d20c2420240018b1e163400040358ace04bc14740319eb6210a017ccfd1b960e0c6e3402389b6151a00ec01d11d6208c14088e8803b0074414827b10490076143827d11e1005633380a3051600f2006c031045a00ec01f8fdb002600d40068347066e005400e900100460f9412f8bbb005e0c0c09f80550252069c22f8dc71b8a0554465402f868e01041168337011e1e54579802f050a01fc097805f0099008e018822d095200ec01f8fdb002600d40068347066e0054047801d03f20ff41ff85c10b9217440c88189033204840118af300c603441b883c103820d341b189df01a6146412f4063806208b401f83f5006a00341a3833700760074181813f1b8e384401b8b4b03a100c601d803f002a00748008eef00623ca41fe4031801a00fc01d801d068e00d47ed886b027e0c0c2ac833707ca00c40948be300c6123452b405f806e07f422f84a7041207dc138404d8636375201fc03b1fb200341da803f002600d41a38015095200ec0268075156201dc03d854301520ebc1da805f0136210a02fc70b175e0b7c02f828513e6039c15283f11a2d01ee5e483ef10d62eba03bc3b5045a2f2413f80aa80eb0ca478f8c36809b013403b8469001a0d1c1f58513075e0ed401f8013002a00ec2b180751e720d9c052870b022501d601d85130ac600341d7801508ce049454484d51d35013601d801d00ee062c254818900b600341a383eb007e005404784bd1562121c5a18075009a050a03bc00d068e0fac1d783b5007e004c00a84a900763c3c23590250b82170c12f80f7168602a412f81130e16017c3ba876080eb00341da80130151018e0068337006a2bcc1a383031b8e04f4180403f801a0d1c00a809f037200fc0b990ad01e100fe254803b003a005404f81b910b200341da8b3d068e023c0868161061a054458b803e802700d400680150076007410380db01b20eec03188b900ea0274009875c80eb1024277807b0bb228a417382410bf6125c4b485431105018e00683b70776035406c80c9006a0d1c19b8015007600747ed813900c617ec1818055027e04a417f87231086371c1c18cfc80c73f6c35683e5013a0ff41ff85fb0b923ca40c881cf0552220a01ac03b006a0fd47ed85fb00ed00d60318091006a00341a38337002a00ec00e807501b2120c04b80ad076a00fc5af830b01020a3440440ad8076003401a8063068e024403a80d9011212a403d88b9033a13040568409112a3d0c29b8026815b17b411240a78b5233b203ac0750137026c01f83bb076a0ebc09788a316be1f5483584d6813701ec45c85ed01ea0edc1d48393033a0d24189876d11ed01d63e4812f175d018e0488035001a0cdc00a803b003a12a403180a7013601d408580db0eb9026e0538035001a0d1c19b803b003a0fd404d8d911af636646c9852b19d9026e01d8fdb0135029e254803b003a005400680350122018c19b80d900ea0fd47ed8077013704344354077801a0d1c19b803b003a0c0c6c88d7b1b32364c6cb80391d2e39fc11740758386067403d88b9021a2d3c6bd8d9305ce2dfc03b4063967a0eec1da80630652026c5588074813706e4085875c812300d4048809b167a0434056409b807600540068347006a024405e808f003a02fc02380a7012e210c1f2809b0f3e3f6205fc015007600747ec83e51cc60ffa05ec0db01b20edc1d8884312422fe2048c015011e12a400684c1012216243a080bc812300341a38337002a00ec00e89ad0102024205ec035002a00ec00e83e51e52) (q (ReplayFast.packedGroup 6 0x9402f84630606018c1f3834107c201540798071002209dc687407180be0ed459e887080c7017c1da8b3d10e22eba02fc05f004a01fc051823f0be62cf4787818b040a018c3a08f1f0af6160a031c5410a72150c2cf82cb03ce02ac559405f80fe00942998541010e02942a185f308d6062c1028189167a21c429c80631e523c7c13c805f10d62f343e540638be611ac0c580250a6615040528b3d10e214e42a1859f00de0b2c55881e710d602fc05584bb074e02141f283e100aa2ebc03183ee804b17cc2d18579053a00940388019002e03b2038c0250be62cf423581891f1a3b9414e8f6700e101e63d783ec80e3021c438801702f6100c1ce870b108601c44c340258be62cf411f83ab00f20094065836e80f308fc1f98b3d076a08fc2f980e5041e3e341488079021e160c3bc807e81cb1ddc7b2400b80162cf4072838f0246020a072c07f014601fc00580e50409002e0058d28824b2cf42638fd882472e0403f412183ee01fa08ec2db00b90466231805c822b001416441138b221c6c23b88fa820f00ac230890309de24f2045c29f033d01e678f82c5157100461c2807907ce022c1f0805500223872082c4f309b90346048822101a1040e04f805d071a16aa070c12301c103fe40e89e080db06c403640c789f6031a05dc47f017503860c480e081f708b460940f1a16a22fa05dc487017502e605c80f0802708c4009409d813a052c0cf405780ae367202fc2b503d9002e005805e81030204083402d810200b207bc00b166d03d6005817c81e3002c0c240ef8102154a073c00b04650396040821081c7002c12340e18102040a05dc0810175003e005800e81bf020439b40dd81021e5206dc08111c10366005839881af020455a40d581021ef2069c0810aed03460408b768183020406040cf8102034a065c00b1d79032600587f2817f02045e240bd80161f9205bc00b118902b600587d48157020430f40a981021ed200dc0810035029e0408662814b020427b40a38102196a050c00b1b55027e00583c2813b002c0de409b80161fd204bc00b0fc5025600587cc8127002c3f3409181021262047c00b0fd1021e00583be8107002c1e0408180160ac203dc00d119901e63c8838515fd014e0298347068a325c65a807b00f1014e64b808100a6330a040c00d199a325c6658cb505fa002c124807b1f920dc41ba83bf073a331a03fc00b041101ee661823718b5014e024818318ea332c0298cc880f3003466640779c6208f46f3406d8356221202fcedd058e028424d405d80160f1202bcda7192e01746d18057067a01246cf8cef0592022c2b280051b4236941ca87130d56003437b80771b51015e1a3805f07ce12b43e2805680bf01746d18347011e36a46d2849b0b221ea425581831b420bc421184af0f6a2a3202ec05d07c601b202ecc9701f204a41f08da91b4a126c2c8804902ee2fc441a405782ee2fc405940538cae331a026c6f70b79010e4ea8ab280831124696401f803e0474199402f844e28243e7402184a6015200aca250b31004e537833f026d002e00a804d008601045ed8013038a002a00ac013001600bc0ba80150be22ae200ac0430042002c017804d02ea230c49b801505ea15d41264043876e002c026840706a62452010c04d12fe20fc20b89830016102c1a9897c80170084005802f0086014c421883904f6025441d4053805e0084021800b1fe20a1c04a894c8087002c017804d12f225fc41f83b7082a05aa010c053076e00bc0108669009a015c059804312fe2614223805c80af015c02980d907260d2402680210bb200bc33482e30d0e1adc02983ad076e02cc021805f134a13c4103893e80bf0be40b34053805e0084334804d001602cc0d28c208043008402f800b009a2f6c4d1899d18421e5c21c80531335008606d80d9005e05c406c805707260edc0268021080e2634029891480430edc0268021075a017c06a802f00ae101c5078915012a206c10381d5020e0b341e789d90289017e06d80d9005e0abc6a382b6801700bc026800b035e00ac4a889570e8e13bc10389348017010402f802b1eb61384005405f805e0104570837100ae013426383bd02d633641ce807a80bb10544184053805e15547a783d300f23da4166404180ae017a018ce4f09fd00be029802f0a763b943b7402f80fe00c41168057066e0edc26380d9040e010402e8057009a03245ed88f3005e3a4c053405d809a00ac02e80b280f7015c3b54053809a00c403d8a7b00a617644bf8207012101ee0298031009a1764015807b01060edc0408851082a2652041c03100a600ac03d804d0bb2020404189a3088a140427782071285020e018804d0bb2014c015807b010220d420b8933040e239c61e8415098e2912040c0b3088e0afc160407b809a176403d88ff0a0213bc0fd407b907e0edc0404053805601ec0268167006202cc03d80531e9a1bc43448709082a20fa03dc053006202cc0418a4500f63c144bb4083806202cc02983b7010613842238db112f1020e1db80310166014c4c289a3088a0bd438a82af099a25a44b3407b80a6081c0188a45139a271452440538056013401882070bb229ec0e44031810605d402b804d010e014c01883b700f62452029c08701b2020c0ba8057012604bc16f805280f704345974053809a025403d84c700a5) (ReplayFast.packedGroup 6 0x3c05e8bd5195e054c8578e3a804f3f6c10b821b00fe00640068265006226c44c584c1098a27bc013803b021a043c26685a5014d00ee1328053019e2d9c02788de8063085c05584c7007e2e2404f402f805601d4047895d12ee264c42082130cde3fda012ce170e3e3862010c6950c22014c7be833f1b9a1084707401f887e307471d4019801a006412b8b0500320034012801f004201fa012c2570f120fa2010c4c509823f6c00c80eb170200840b1816d02d20494085861b01860342010c25705960b4c1108011004e02648598bd10b82020a00fcfdb1566006412b80ad02f200341f44019801a0fca00bc2df1f910056271839b0e25002e01580b30192006404d83f1001500160f389d080070d1c00f8915000a007c00680030d72008400e809f005200544ee8123053601f401780ab00f1000e00b8049003e00140068029002a12ac42080030912213c25f80890f120c44012401f802200140068029002a012400b83ab00fe07dc00f884112ee1ae42c080210061007e0158015055e00a400f86b90b0200840188093130a25ec0d580610bbe02d474a40318056082c15785ed035a3bc4018867f0d0a3b1c33b870301fe140c177829b09da08544b7401f805620fc00f8094805f060c1d3809e804b05e428f80d306be083200fd0551089001600f800507c601fc081803d0085007e00e800507c6012c1f3807f020600444ea8ab31d9e0b4c07d400587ce12ac1f182c9000a00bc06b84b9003e012c06080fd01f203540428c51055e068c00d80bb06b2137402483ab005600ec0868003004a02cc43a898f004e17ac083403b803e044407481690102079403f402f859212ac1f384b901aa02ac1f1802f021a00f40c1800301522f3c01d9044805f0b241f389dd095602ac1f1804b057600bc1118ecf00fe123c09980db080d00f61f180fd075604547b18189031600f402d80ce807b12ac25f8149005b009c03f4003830612ac19b800d013e000c014808500960f8c084810d01ae03d406084b90592035462881a30036137401281eb05a1009608680cf05a2016407b808a80070cdc04f822d030612ac0068003059200f41398fbb017212dc0cc80c504f2100c23d80cf07d9000e19b809f003a060c255800d097e31444ee800301720e9c0cc80c50f5602bc06780888007012419b809f00062bec0068c51097e00740c180a3002e12ac17e80ab074a02bc2168089009603ac12b810d004a217404e811a804b15946288395003a18b401680e100d60244283821d014a015c0e58caf0c86391c0128e42815f0f8c32281050a3d02b6263803f0dde02ae2638fdb03be01644f240a5865a1dc2003c593000d00860808020813700ac04d8985138603344d5400b8bbe1384224800a81470dc400b870a812f408441f408386de020a039c58d00e50236537824b1651022600683ec810b098411c801c80ef043400e4071823a027a037c011013d018e11880768083033c00e402984c6019c00e40098012210a012ce8105290056122826500390026004802a801704c4386872b1db50026004800b0022212a005c025002a002c04a80b302fe2142012c00909c2212c0088850802b0dc40058871012a02340048829111a0044020889280170024425800b1d9e213a005c0091096004442884e1002a00740088851107e0af40054015802a1594004884b002221442708095107e084c005883d17e600664b485fa8017002c04a40158012212c008885109c20254157800b907e084c0184009812a002404480250366002c42887470b6e0acc1578851107e0af45a8801c801302540d983710e7e002c4288a9109c20a8c24286e90dce20dc36386b107160e241a48029066e018c1ca85ab062a0c8442382f3002a1d1c0c080af0162128c2dc84eb09d20fe439980090031018e04a81b30016214415186eb0e0613842f58d23108900a61b88118801700940ba800b109210dc38a883e804b118c04a83710106009401484e110a202cc4248759106e1d3c427806306c20e747ec8f5901be1504772402986e2118c04a808d00ba020c08b80b3106e11143a986e70d620e241a480c6804b02cc04a8f6d0dce1ac431a808d086e3ecc1b8846300ba0cdc2f5813502b6057c157802509c2214441b904f109e018c1a48029070d018e1b8846300ba020c2d583211fb900a626f81351eda1b9436986e90e3a10dc2f583750352109c771802904a216d2012c095011a10dc1b8802480ab05b4130401d9292007402a83af129e007404b80630056253441c80cd098e2552031c01d076a015200ec07112aa0154767802b012e01bc00e9055129d0076051806f00c6252c04b802b057e23b45bf840f003a049c04240a380de00ac04b80550022218c0cd905480df01bc0514063814601540088063075627da031c097005601c44aa894b00aa0044436806300c217b40d880b520aa103c31082cf13f60c547a5818c8147028c02a80110cd20b4c30b80e710e2346a051c07100c62552042c9f5034223ba038c94b083220e2037c3ab00a9018e767805480bf00346284055849a20e44a88415098e252a012c8711a59002e0058f1080330f247968350802300942a18539002221ac00c806f1561006601285430a7200444358f0f03123ca413c401180be00641d783b5004a14e40088979114602b45bf84d68023))) (q (ReplayFast.packedGroup 5 0x40028cad001a004c66b8cd3009a194a00cc015000e001400680850052015402390b5014201fc09180e30b9601bc07840178722005600181f500020c0c002800d002a32b466b85670a15005600a833717c50056002800300020c0c00a83fb002e021c1ce892b17b1005e002801507f6000418180170756051c03d85fa802f00540018070802b003400181f5000e08b44f781d10c86193c0098001002d004e0008303000a329c65682d7199d0006006801506e200640038005000201544384001806e001c116800313de07443258695003600541b88001068a021c1ce8f7d03b500060018001006e001c11689ef03a2192433a80050025006e00680010006336401b8007045a27bc0e8864b0c221a5400d812f00d1006e70b8f7d1c610056001800d00020014003822d006e27bc0e886490cea3f24009ce171be2375472a82690069000600a8007045a2bcc03f800106e200ac2708013000a000c01b8007045a40fc32586110c86193c0fb8021068a009200ac33700020dc401584e10025000600080030032003403f81f7000a00dc003822d207e190c3278f0b0c9618440108025010a0abc32486750df6005400f90b52166078400d40158056001c1168f0b006e40fc32586110c863a041a2808f12ee01b477886870d6e0e6c00a8989073a37442108e1280432c9c23c8dc68003000c00c802709720cdc0038005001a021403f800100aa02dc85a8b8106610006002833707f601fc3ce81f7000e08b47e4802b006e001c116903f0c9219d437b86430c9e007c000802f0042375c2de8dd2805f001401b8007045a40fc32386fd00ca159c0898dee800300dc003822d207e190c32784a1000a37945f38dc700a2075c589826b08e612c400084e4804f000c01b8007045a40fc321864f000a01fc0fb833f067a00966e78e111bda0086028826903ad006e0028de11b7e376c00d8dde803f00146928cff1a12340c00dc567025e1b0a00cc005001a00a2009c05d0022003a003c01d000a001c0068238800f007400980030dae00340034013800a00340334007800a00cc031801308b60232002c003000e001400e800d0032007c57083350605001e0028019209e007400684c7003e0114390864b004209041278be70f010016013807f045a003400c820b003617ec48081cd0c921bdc003802f098a009410e80dd01320012012c01902ae141c2ea8be30049001e2fd8303066e206c5f3833f122a385c00880068037009c03f800d0032413c4ee84c7003600c45e7896b0ba9006e10e8005003500c6263800d0032413c2b28027045a055c2838149006220f420a8970806300ac029881b006e) (q (ReplayFast.packedGroup 4 0x540288f7d007225dc047806d0d1a40e42f6864f0cfe00040ec81d7006e12c42a6807280130014056809700520802002c0050242000c006800900170c0c00d800700263df4346864f164e007a004c0050982003426280030032004400785fb005e00b41da83f300820084004821900ee0564005402187e60104010811e803300640078005066e04840098fd907ea1a8400fc345003d006600785fb1fb63f62007c4c7000b0064008800f000a00ea00cc915000b00140088023001f0c0c007800d0031008e002807b0bea000c00684c300be00fc0778bcf004e00c42fc89e500460eac306870b17b100160128303002a000c006801b000e00740029044804b000c0068025179e2f5457d8967082a20fc78a8035016500960558293004a036404f403b8bf63f6c55940378e4a11dc448401d86060cfc00d4019802a001c2c880188017002c00e400180022f0a011c02300fd00d65bc801c806708b4570403190f201fa017d00b003900a61168ff0804f000464d4025842e0072010c2570039007e0008d92803700046c840198002365a00bc001171500560008d98802700046bd40078002366a002c03906fe18042c8847705ed0006000800d002a00140428b6b005100060008007045a0dc400b8019066e3c2c66a8345000e08b41b883371e16) (ReplayFast.packedGroup 1 0x1400084c7001a000c0908033001500060068003000a00040198915003a001c0088524800300ac006800302421594004801700260c0c00d801d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22020 : (runProg 6 (evenMask 217) (s22020,get4 s22020 0) p22020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h76 h82 h84 h86 h88 h96 h104 h106 h110 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4855 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1158 88),(R Z5599 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2238 u108 108),Z6446,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3324,(R Z7632 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z237 65),(R Z4992 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1400,Z5764,Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R Z6730 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨(R Z483 u42 42),(R Z5142 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1734 u42 42),(R Z5995 u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6959 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3817⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5370 u22 22) u86 86) u96 96) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,(R (R Z6172 u82 82) u83 83),Z1942,Z1942⟩,⟨(R u127 Z3162 127),(R (R (R Z7184 u82 82) u83 83) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4276 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1274,Z5648,Z1274,Z1274⟩,⟨Z2295,Z6500,Z2295,Z2295⟩,⟨Z3392,(R Z7659 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z291,(R Z5020 u76 76),Z291,Z291⟩,⟨Z1482,(R Z5804 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2548 49),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3649⟩,⟨⟨(R u79 Z556 79),Z5164,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1796,(R Z6038 u83 83),Z1796,Z1796⟩,⟨Z2961,(R Z6997 u110 110),Z2961,Z2961⟩,Z3864⟩,⟨⟨Z758,(R (R Z5388 u22 22) u86 86),Z758,Z758⟩,⟨(R u104 Z2007 104),(R Z6202 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3216,(R Z7240 u82 82),Z3216,Z3216⟩,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1299,(R Z5708 u96 96),Z1299,Z1299⟩,⟨Z2358,Z6568,Z2358,Z2358⟩,⟨Z3467,(R Z7710 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5051 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1519,Z5828,Z1519,Z1519⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6828 u68 68) u92 92),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,Z3703⟩,⟨⟨(R u79 Z656 79),(R (R Z5325 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1845 104),(R Z6088 u110 110),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u106 Z3008 106),(R Z7057 u83 83),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z6246 u83 83) u92 92),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u127 Z3249 127),(R Z7322 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4712 u120 120)⟩⟩,⟨⟨⟨Z159,(R Z4970 u76 76),Z159,Z159⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5738 u96 96),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6695 u110 110) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3536⟩,⟨⟨(R u1 Z414 1),(R (R Z5086 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2767,(R Z6884 u82 82),Z2767,Z2767⟩,Z3749⟩,⟨⟨Z702,(R (R Z5348 u22 22) u86 86),Z702,Z702⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u127 Z3063 127),Z7119,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z5519,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2170 106),(R Z6335 u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3267 63),Z7452,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4757 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4870,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z5606 u96 96),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R u44 Z2248 44),(R Z6459 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3328,(R Z7637 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z247,(R (R Z5004 u76 76) u96 96),Z247,Z247⟩,⟨Z1407,Z5777,Z1407,Z1407⟩,⟨(R u113 Z2531 113),(R Z6737 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3619⟩,⟨⟨(R u106 Z495 106),Z5148,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u106 Z1749 106),(R (R Z6014 u68 68) u110 110),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2920 49),(R Z6972 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩,⟨⟨(R u79 Z743 79),(R (R Z5374 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1948 u40 40),(R Z6184 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3166 127),(R Z7217 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4910 u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1286,(R Z5657 u96 96),Z1286,Z1286⟩,⟨Z2318,Z6538,Z2318,Z2318⟩,⟨Z3413,(R (R Z7674 u92 92) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R Z297 u86 86),(R Z5025 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1496,(R Z5808 u120 120),Z1496,Z1496⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6781 u68 68) u92 92),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3665⟩,⟨⟨(R u44 Z580 44),Z5181,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1808,(R Z6056 u92 92),Z1808,Z1808⟩,⟨Z2987,(R Z7014 u118 118),Z2987,Z2987⟩,Z3875⟩,⟨⟨(R u15 Z762 15),(R (R Z5395 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2057 104),(R Z6212 u82 82),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7247 u82 82),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,Z4585⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1303,(R Z5716 u96 96),Z1303,Z1303⟩,⟨Z2368,(R Z6595 u118 118),Z2368,Z2368⟩,⟨Z3493,Z7733,Z3493,Z3493⟩⟩,⟨⟨Z353,(R Z5056 u76 76),Z353,Z353⟩,⟨Z1545,(R Z5832 u120 120),Z1545,Z1545⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z6835 u68 68) u110 110),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3725⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6099,Z1871,Z1871⟩,⟨(R u63 Z3024 63),Z7071,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5470 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2102,(R Z6256 u83 83),Z2102,Z2102⟩,⟨(R u127 Z3253 127),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4732⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4975 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1343,(R Z5748 u96 96),Z1343,Z1343⟩,⟨(R u104 Z2500 104),(R Z6710 u118 118),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3560⟩,⟨⟨(R u65 Z437 65),Z5102,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1630 u24 24),(R (R Z5962 u68 68) u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2808 63),Z6900,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3760⟩,⟨⟨Z709,(R (R (R Z5352 u22 22) u86 86) u96 96),Z709,Z709⟩,⟨Z1919,Z6135,Z1919,Z1919⟩,⟨(R Z3093 u52 52),(R Z7126 u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4172⟩,⟨⟨Z1065,(R Z5538 u96 96),Z1065,Z1065⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6406,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3271 63),(R Z7577 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4789 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1248,(R Z5614 u120 120),Z1248,Z1248⟩,⟨(R u44 Z2252 44),(R Z6470 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3357,(R Z7643 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z5010 u76 76) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1447,Z5785,Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R (R Z6746 u68 68) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3635⟩,⟨⟨(R Z506 u76 76),Z5153,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u106 Z1756 106),(R (R Z6023 u68 68) u118 118),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2943 113),(R (R Z6978 u92 92) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5379 u22 22) u86 86) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1963 104),(R (R Z6188 u82 82) u92 92),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3194,(R (R Z7228 u82 82) u92 92),Z3194,Z3194⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4917 u76 76),Z35,Z35⟩,⟨Z1290,Z5672,Z1290,Z1290⟩,⟨(R Z2344 u110 110),Z6548,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3434,(R (R Z7687 u92 92) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z305 15),(R Z5031 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1501,Z5813,Z1501,Z1501⟩,⟨(R u49 Z2607 49),(R (R Z6814 u68 68) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3672⟩,⟨⟨Z586,(R Z5190 u120 120),Z586,Z586⟩,⟨Z1814,Z6067,Z1814,Z1814⟩,⟨Z2995,(R (R Z7037 u82 82) u83 83),Z2995,Z2995⟩,Z3881⟩,⟨⟨(R u15 Z766 15),(R (R Z5406 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2063 104),(R (R Z6226 u82 82) u118 118),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3234 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5721 u96 96),Z1307,Z1307⟩,⟨Z2372,(R Z6616 u110 110),Z2372,Z2372⟩,⟨Z3500,Z7747,Z3500,Z3500⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5077 u22 22) u86 86) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5857 u120 120),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),(R Z6840 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3732⟩,⟨⟨Z688,(R (R Z5336 u22 22) u86 86),Z688,Z688⟩,⟨Z1894,(R Z6106 u83 83),Z1894,Z1894⟩,⟨(R u127 Z3045 127),(R Z7107 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4088 u76 76)⟩,⟨⟨(R Z889 u22 22),Z5495,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2108 u42 42),(R (R Z6278 u83 83) u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3257 127),(R Z7354 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4980 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1383,Z5753,Z1383,Z1383⟩,⟨(R u49 Z2511 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3574⟩,⟨⟨(R u65 Z447 65),(R Z5116 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5979 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6907 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩,⟨⟨(R Z719 u110 110),(R (R Z5359 u22 22) u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1924,Z6147,Z1924,Z1924⟩,⟨Z3124,Z7144,Z3124,Z3124⟩,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R Z1072 u86 86),Z5550,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6416,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3291 127),(R Z7595 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R (R Z4796 u22 22) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4892,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1264,Z5623,Z1264,Z1264⟩,⟨(R u44 Z2262 44),(R Z6490 u92 92),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3375,(R Z7651 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z275,(R Z5016 u76 76),Z275,Z275⟩,⟨Z1471,Z5791,Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3642⟩,⟨⟨(R u15 Z531 15),Z5159,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨(R u113 Z2953 113),Z6984,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩,⟨⟨(R u79 Z751 79),(R (R Z5384 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2001 u40 40),(R Z6196 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3198,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3198,Z3198⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1295,Z5679,Z1295,Z1295⟩,⟨Z2351,(R Z6563 u118 118),Z2351,Z2351⟩,⟨Z3456,(R Z7695 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5044 u76 76) u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6820 u68 68) u92 92),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3688⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u44 Z1820 44),Z6078,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u106 Z3003 106),(R Z7043 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4036⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2071 104),(R Z6231 u82 82),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u63 Z3241 63),(R (R Z7281 u82 82) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4964 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,(R Z5726 u96 96),Z1321,Z1321⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6659 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,(R Z7817 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5082 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5864,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z6854 u68 68) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3742⟩,⟨⟨Z692,(R (R Z5340 u22 22) u86 86),Z692,Z692⟩,⟨Z1900,Z6120,Z1900,Z1900⟩,⟨(R u127 Z3056 127),(R (R Z7114 u92 92) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5511,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2115 106),(R Z6304 u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3261 127),(R (R Z7368 u83 83) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4987 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5758 u120 120),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2522 49),(R Z6723 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3591⟩,⟨⟨Z459,Z5134,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5986 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R (R Z6915 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩,⟨⟨(R Z723 u110 110),(R (R (R Z5364 u22 22) u86 86) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1932,(R Z6162 u118 118),Z1932,Z1932⟩,⟨(R u127 Z3151 127),(R Z7172 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4266 u22 22) u86 86)⟩,⟨⟨Z1141,Z5573,Z1141,Z1141⟩,⟨Z2215,(R Z6436 u110 110),Z2215,Z2215⟩,⟨Z3318,(R Z7608 u110 110),Z3318,Z3318⟩,(R Z4815 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4857 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1159 88),(R Z5600 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2240 u108 108),(R Z6454 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,(R Z7633 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z238 65),(R Z5001 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,Z5766,Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3616⟩,⟨⟨(R Z484 u42 42),(R Z5144 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1735,(R Z5999 u68 68),Z1735,Z1735⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6961,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,Z3823⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1943,(R Z6174 u82 82),Z1943,Z1943⟩,⟨(R u127 Z3163 127),(R Z7192 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4278 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4907 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1282,(R Z5650 u120 120),Z1282,Z1282⟩,⟨Z2300,(R Z6519 u110 110),Z2300,Z2300⟩,⟨Z3395,(R (R Z7663 u92 92) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R Z294 u86 86),(R Z5021 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1490,Z5805,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3651⟩,⟨⟨(R u79 Z557 79),Z5166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1798,(R Z6039 u83 83),Z1798,Z1798⟩,⟨Z2965,(R Z6999 u118 118),Z2965,Z2965⟩,Z3866⟩,⟨⟨(R u15 Z759 15),(R (R Z5389 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2009 104),(R Z6203 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7242 u82 82),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4574⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1300,(R Z5711 u96 96),Z1300,Z1300⟩,⟨Z2362,Z6579,Z2362,Z2362⟩,⟨Z3488,Z7711,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z343 79),(R Z5052 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1532,(R Z5829 u120 120),Z1532,Z1532⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6829 u68 68),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3704⟩,⟨⟨(R u79 Z657 79),(R (R Z5326 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u116 Z1847 116),(R Z6094 u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u106 Z3010 106),(R Z7058 u83 83),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5417 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z6248 u83 83) u92 92),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u127 Z3250 127),(R Z7331 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4716⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4971 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5739 u96 96),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2454,(R (R Z6696 u110 110) u118 118),Z2454,Z2454⟩,Z3542⟩,⟨⟨(R u1 Z415 1),(R (R Z5087 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1627 u24 24),(R Z5955 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2776 u22 22),(R Z6889 u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3756⟩,⟨⟨Z703,(R (R (R Z5349 u22 22) u86 86) u120 120),Z703,Z703⟩,⟨Z1913,Z6130,Z1913,Z1913⟩,⟨Z3068,Z7120,Z3068,Z3068⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R Z1048 u22 22),Z5520,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2171 106),(R Z6336 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3268 63),(R Z7567 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R Z4785 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4871,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1235,(R Z5607 u96 96),Z1235,Z1235⟩,⟨(R u44 Z2249 44),(R Z6460 u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3351,(R (R Z7639 u92 92) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z249,(R (R Z5006 u76 76) u96 96),Z249,Z249⟩,⟨Z1410,Z5779,Z1410,Z1410⟩,⟨(R u113 Z2532 113),(R Z6738 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3620⟩,⟨⟨(R u106 Z503 106),Z5149,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u106 Z1752 106),(R (R Z6015 u68 68) u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2921 49),(R Z6973 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩,⟨⟨(R u79 Z744 79),(R (R Z5376 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1950 u40 40),(R (R Z6185 u82 82) u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3177,(R (R Z7223 u82 82) u110 110),Z3177,Z3177⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4911 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1287,(R Z5659 u96 96),Z1287,Z1287⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨Z3417,(R (R Z7676 u92 92) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z5026 u76 76) u120 120),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1497,Z5810,Z1497,Z1497⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6806 u68 68) u92 92),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3666⟩,⟨⟨(R u44 Z581 44),Z5183,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1809,Z6062,Z1809,Z1809⟩,⟨(R Z2989 u42 42),Z7015,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3878⟩,⟨⟨(R u15 Z763 15),(R (R Z5396 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2058 104),(R (R Z6218 u82 82) u110 110),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7248 u82 82),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,Z4608⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,(R Z5717 u96 96),Z1304,Z1304⟩,⟨(R Z2369 u42 42),Z6599,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3495,(R Z7739 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5073 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5833,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2700,(R (R Z6837 u68 68) u118 118),Z2700,Z2700⟩,Z3726⟩,⟨⟨Z669,(R (R Z5330 u22 22) u86 86),Z669,Z669⟩,⟨Z1873,(R Z6102 u82 82),Z1873,Z1873⟩,⟨(R u63 Z3025 63),(R Z7095 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5471,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2104 u42 42),(R Z6262 u83 83),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3254 127),(R (R (R Z7341 u83 83) u92 92) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4977 u76 76),Z194,Z194⟩,⟨Z1356,(R Z5749 u96 96),Z1356,Z1356⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6711 u118 118),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3561⟩,⟨⟨(R u65 Z440 65),(R Z5104 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1631 u24 24),(R (R Z5963 u68 68) u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2811 63),(R Z6904 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩,⟨⟨Z711,(R (R Z5353 u22 22) u86 86),Z711,Z711⟩,⟨Z1920,Z6136,Z1920,Z1920⟩,⟨(R u116 Z3099 116),Z7127,(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z4176⟩,⟨⟨Z1069,(R Z5540 u96 96),Z1069,Z1069⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6410,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3272 63),Z7587,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4791 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1259,Z5615,Z1259,Z1259⟩,⟨(R u44 Z2259 44),(R Z6472 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3359,(R Z7644 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z5011 u76 76) u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1452,(R Z5786 u120 120),Z1452,Z1452⟩,⟨(R u113 Z2536 113),(R Z6747 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3637⟩,⟨⟨Z512,Z5155,Z512,Z512⟩,⟨Z1761,(R Z6026 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2946 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3845⟩,⟨⟨(R u79 Z748 79),(R (R Z5380 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6190 u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3195,(R (R Z7229 u82 82) u92 92),Z3195,Z3195⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4919 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1291,Z5675,Z1291,Z1291⟩,⟨(R Z2345 u110 110),(R Z6555 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3437,Z7688,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z308 15),(R Z5032 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1503,(R Z5814 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z6817 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),Z5192,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u106 Z2997 106),(R Z7040 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3886⟩,⟨⟨(R u15 Z767 15),(R (R Z5408 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2065 104),(R (R Z6227 u82 82) u118 118),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3235 63),(R Z7256 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4958 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1308,(R (R Z5722 u96 96) u120 120),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3503,(R (R Z7764 u110 110) u118 118),Z3503,Z3503⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5078 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5858,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2738 113),(R (R Z6844 u68 68) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩,⟨⟨Z689,(R (R (R Z5337 u22 22) u86 86) u120 120),Z689,Z689⟩,⟨Z1896,Z6111,Z1896,Z1896⟩,⟨(R u127 Z3049 127),(R Z7108 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4092 u76 76)⟩,⟨⟨Z934,Z5497,Z934,Z934⟩,⟨(R u106 Z2110 106),(R (R Z6280 u83 83) u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3258 127),(R (R Z7358 u83 83) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4981 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5755,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2514 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩,⟨⟨(R u65 Z449 65),Z5125,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5982 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),(R Z6909 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨(R Z720 u110 110),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1929,(R Z6154 u110 110),Z1929,Z1929⟩,⟨(R u63 Z3127 63),Z7151,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4258 u22 22) u86 86)⟩,⟨⟨(R Z1074 u86 86),Z5553,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6428,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3293 127),Z7596,(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R (R Z4797 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4898 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1265,Z5628,Z1265,Z1265⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z6492 u92 92),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3376,(R Z7652 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z282,(R Z5017 u76 76),Z282,Z282⟩,⟨Z1478,Z5794,Z1478,Z1478⟩,⟨Z2541,(R (R Z6755 u68 68) u82 82),Z2541,Z2541⟩,Z3644⟩,⟨⟨(R u79 Z550 79),Z5160,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1788,Z6031,Z1788,Z1788⟩,⟨(R u113 Z2955 113),(R Z6990 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩,⟨⟨(R u79 Z752 79),(R (R Z5385 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2002 u40 40),(R Z6198 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3200,(R (R Z7237 u82 82) u92 92),Z3200,Z3200⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1296,Z5681,Z1296,Z1296⟩,⟨Z2352,(R Z6564 u118 118),Z2352,Z2352⟩,⟨Z3458,Z7696,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z331 79),(R Z5045 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1512,(R Z5825 u120 120),Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3697⟩,⟨⟨(R u79 Z646 79),(R (R Z5318 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z6079,Z1822,Z1822⟩,⟨Z3004,(R (R Z7051 u82 82) u118 118),Z3004,Z3004⟩,Z4044⟩,⟨⟨(R u79 Z793 79),(R (R Z5413 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2074 104),(R Z6234 u83 83),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3244 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4692⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4966 u76 76),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1324,(R Z5727 u96 96),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6660 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3521⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5083 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5865,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z6859 u68 68) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩,⟨⟨Z693,(R (R (R Z5341 u22 22) u86 86) u96 96),Z693,Z693⟩,⟨Z1901,(R Z6122 u92 92),Z1901,Z1901⟩,⟨(R u127 Z3057 127),(R (R Z7116 u92 92) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4108 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5512,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2116 106),Z6310,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3263 127),Z7413,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4988 u76 76) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1395,Z5759,Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R Z6725 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩,⟨⟨Z471,Z5136,Z471,Z471⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5990 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6916 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,(R Z6163 u118 118),Z1933,Z1933⟩,⟨(R u127 Z3152 127),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩,⟨⟨Z1142,Z5576,Z1142,Z1142⟩,⟨Z2235,(R Z6442 u118 118),Z2235,Z2235⟩,⟨Z3319,Z7611,Z3319,Z3319⟩,(R Z4827 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1181 u83 83),(R Z5604 u96 96),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2241,(R Z6455 u92 92),Z2241,Z2241⟩,⟨Z3326,(R Z7634 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5002 u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1404,Z5774,Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R Z6733 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3617⟩,⟨⟨(R Z485 u42 42),(R Z5146 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1736 u42 42),(R Z6006 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6970,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,Z3826⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1944,(R Z6175 u82 82),Z1944,Z1944⟩,⟨(R u127 Z3164 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4908 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1283,(R Z5653 u96 96),Z1283,Z1283⟩,⟨Z2316,Z6535,Z2316,Z2316⟩,⟨Z3397,(R (R Z7665 u92 92) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z295,(R Z5023 u76 76),Z295,Z295⟩,⟨Z1494,Z5806,Z1494,Z1494⟩,⟨(R u49 Z2550 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3661⟩,⟨⟨(R Z562 u76 76),Z5168,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1799,Z6051,Z1799,Z1799⟩,⟨Z2978,Z7000,Z2978,Z2978⟩,Z3868⟩,⟨⟨(R u15 Z760 15),(R (R Z5393 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2010 104),(R Z6210 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3225 u118 118),(R (R Z7244 u82 82) u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4576⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1301,(R Z5713 u96 96),Z1301,Z1301⟩,⟨Z2363,(R Z6587 u110 110),Z2363,Z2363⟩,⟨Z3489,(R (R Z7728 u110 110) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z344 79),(R Z5053 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1533,Z5830,Z1533,Z1533⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6830 u68 68),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,Z3706⟩,⟨⟨(R u79 Z658 79),(R (R Z5327 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6095 u118 118),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3013,(R Z7067 u83 83),Z3013,Z3013⟩,(R Z4068 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5458 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z6254 u83 83),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u127 Z3251 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4720⟩⟩,⟨⟨⟨Z163,(R Z4973 u76 76),Z163,Z163⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5741 u96 96),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u44 Z2466 44),(R Z6698 u110 110),(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3553⟩,⟨⟨(R u1 Z426 1),Z5092,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1628 u24 24),(R Z5959 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2778 u22 22),Z6890,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3758⟩,⟨⟨Z705,(R (R Z5350 u22 22) u86 86),Z705,Z705⟩,⟨Z1917,Z6131,Z1917,Z1917⟩,⟨Z3071,Z7122,Z3071,Z3071⟩,(R (R Z4127 u22 22) u86 86)⟩,⟨⟨Z1063,(R Z5532 u96 96),Z1063,Z1063⟩,⟨(R u106 Z2172 106),(R Z6402 u92 92),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3269 63),(R Z7568 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4786 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,Z5611,Z1236,Z1236⟩,⟨(R u44 Z2250 44),(R Z6463 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3352,(R (R Z7641 u92 92) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z262,(R (R Z5008 u76 76) u96 96),Z262,Z262⟩,⟨Z1413,Z5782,Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z6739 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3632⟩,⟨⟨(R u106 Z504 106),Z5151,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u106 Z1753 106),(R (R Z6016 u68 68) u110 110),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2932 49),(R Z6974 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩,⟨⟨(R u79 Z745 79),(R (R Z5377 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1951 104),(R (R Z6186 u82 82) u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3182,(R Z7226 u82 82),Z3182,Z3182⟩,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4915 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,(R Z5661 u96 96),Z1288,Z1288⟩,⟨(R Z2342 u110 110),Z6546,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3418,(R (R (R Z7683 u92 92) u110 110) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z300,(R Z5027 u76 76),Z300,Z300⟩,⟨Z1499,(R Z5811 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R Z6808 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3668⟩,⟨⟨(R u44 Z583 44),Z5186,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1812,Z6063,Z1812,Z1812⟩,⟨(R Z2990 u42 42),(R (R Z7032 u110 110) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3879⟩,⟨⟨(R u15 Z764 15),(R (R Z5404 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2060 104),(R (R Z6219 u82 82) u110 110),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7249 u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,Z4616⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1305,(R Z5719 u96 96),Z1305,Z1305⟩,⟨(R Z2370 u42 42),Z6607,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3496,(R Z7744 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5074 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5835 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2706 49),(R Z6838 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3729⟩,⟨⟨Z671,(R (R Z5331 u22 22) u86 86),Z671,Z671⟩,⟨Z1892,(R Z6103 u82 82),Z1892,Z1892⟩,⟨(R u63 Z3036 63),(R Z7103 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4084 u76 76)⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5472,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2105 u42 42),(R Z6270 u83 83),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3255 127),(R Z7352 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4978 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1364,(R (R Z5750 u96 96) u120 120),Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R Z6712 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3564⟩,⟨⟨(R u65 Z441 65),Z5107,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5966 u68 68) u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z6905 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨Z714,(R (R Z5354 u22 22) u86 86),Z714,Z714⟩,⟨Z1922,Z6139,Z1922,Z1922⟩,⟨(R u116 Z3108 116),Z7128,(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4184⟩,⟨⟨(R Z1070 u86 86),Z5546,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6411,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3273 63),Z7588,(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4794 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1260,Z5620,Z1260,Z1260⟩,⟨(R u44 Z2260 44),(R (R Z6487 u92 92) u118 118),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3372,(R (R Z7648 u92 92) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z272 u22 22),(R Z5012 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1469,Z5788,Z1469,Z1469⟩,⟨(R u113 Z2537 113),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3639⟩,⟨⟨(R u15 Z518 15),Z5156,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R Z6027 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2947 113),(R Z6981 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩,⟨⟨(R u79 Z749 79),(R (R Z5381 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z6194 u82 82),Z1977,Z1977⟩,⟨Z3196,(R (R Z7232 u82 82) u92 92),Z3196,Z3196⟩,Z4400⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4920 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1292,(R Z5677 u120 120),Z1292,Z1292⟩,⟨Z2347,(R Z6556 u110 110),Z2347,Z2347⟩,⟨Z3452,Z7689,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z309 15),(R Z5034 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1504,Z5816,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6818 u68 68) u92 92),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3682⟩,⟨⟨(R u15 Z622 15),(R (R Z5313 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z6071,Z1817,Z1817⟩,⟨Z2998,(R (R Z7041 u82 82) u92 92),Z2998,Z2998⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2067 104),(R (R Z6228 u82 82) u118 118),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3237 63),(R (R Z7268 u82 82) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4960 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1311,(R Z5723 u96 96),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3505,(R Z7768 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5079 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6846 u68 68) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨Z690,(R (R Z5338 u22 22) u86 86),Z690,Z690⟩,⟨Z1897,Z6118,Z1897,Z1897⟩,⟨(R u127 Z3050 127),(R Z7109 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4098 u76 76)⟩,⟨⟨Z935,Z5504,Z935,Z935⟩,⟨(R u106 Z2112 106),(R (R Z6286 u83 83) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3259 127),(R (R Z7360 u83 83) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4983 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5756,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2515 49),(R Z6720 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3585⟩,⟨⟨(R u65 Z450 65),Z5126,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5983 u68 68) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2847 127),(R Z6911 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3769⟩,⟨⟨(R Z721 u110 110),(R (R Z5362 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1930,(R Z6155 u110 110),Z1930,Z1930⟩,⟨(R u63 Z3128 63),(R (R Z7168 u110 110) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4259 u22 22) u86 86)⟩,⟨⟨Z1075,Z5560,Z1075,Z1075⟩,⟨Z2189,(R Z6434 u110 110),Z2189,Z2189⟩,⟨(R u127 Z3296 127),(R Z7601 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R (R Z4798 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4899,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1268,Z5630,Z1268,Z1268⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6494,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3378,(R (R Z7656 u92 92) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z284,(R (R Z5018 u76 76) u120 120),Z284,Z284⟩,⟨Z1479,Z5802,Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R (R Z6756 u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3645⟩,⟨⟨(R u79 Z551 79),Z5161,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,(R Z6034 u82 82),Z1789,Z1789⟩,⟨(R u113 Z2956 113),Z6992,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩,⟨⟨(R u79 Z753 79),(R (R Z5386 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2004 104),(R Z6199 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3201,(R Z7238 u82 82),Z3201,Z3201⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1297,Z5704,Z1297,Z1297⟩,⟨Z2356,Z6566,Z2356,Z2356⟩,⟨Z3460,Z7699,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z335 79),(R Z5047 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1513,Z5826,Z1513,Z1513⟩,⟨(R u113 Z2634 113),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3699⟩,⟨⟨(R u79 Z647 79),(R (R Z5322 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u44 Z1827 44),(R Z6086 u110 110),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u106 Z3005 106),(R Z7052 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z4052 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5414 u22 22) u86 86),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z6242 u83 83),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u63 Z3247 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4696⟩⟩,⟨⟨⟨Z152,(R (R Z4968 u76 76) u96 96),Z152,Z152⟩,⟨Z1333,(R Z5728 u96 96),Z1333,Z1333⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6667 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3524⟩,⟨⟨Z406,(R (R Z5084 u22 22) u86 86),Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2750 u118 118),(R (R Z6861 u68 68) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3746⟩,⟨⟨Z694,(R (R Z5342 u22 22) u86 86),Z694,Z694⟩,⟨Z1905,(R Z6123 u92 92),Z1905,Z1905⟩,⟨(R u127 Z3061 127),(R Z7117 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z1023,Z5515,Z1023,Z1023⟩,⟨Z2121,Z6311,Z2121,Z2121⟩,⟨Z3264,Z7422,Z3264,Z3264⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4989 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,Z5762,Z1397,Z1397⟩,⟨(R u113 Z2525 113),(R (R Z6727 u68 68) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R Z481 u42 42),(R Z5138 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1712,(R Z5991 u68 68),Z1712,Z1712⟩,⟨(R Z2855 u120 120),(R (R Z6920 u83 83) u92 92),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3813⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z6166,Z1934,Z1934⟩,⟨(R u127 Z3153 127),(R (R Z7178 u82 82) u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4272 u22 22) u86 86) u96 96)⟩,⟨⟨(R Z1153 u24 24),Z5589,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2236 u108 108),(R Z6444 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3320,(R Z7619 u110 110),Z3320,Z3320⟩,Z4836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5605 u96 96) u120 120),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2247 44),(R Z6456 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3327,(R Z7635 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z244,(R (R Z5003 u76 76) u96 96),Z244,Z244⟩,⟨Z1406,Z5775,Z1406,Z1406⟩,⟨(R u113 Z2530 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3618⟩,⟨⟨(R u106 Z492 106),(R Z5147 u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1737 u42 42),(R Z6007 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2912,(R Z6971 u92 92),Z2912,Z2912⟩,Z3828⟩,⟨⟨(R u79 Z742 79),(R (R Z5373 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1946 u40 40),(R Z6182 u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3165 127),(R Z7216 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4909 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1285,(R Z5654 u96 96),Z1285,Z1285⟩,⟨Z2317,Z6536,Z2317,Z2317⟩,⟨Z3399,(R Z7666 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R Z296 u86 86),(R Z5024 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1495,Z5807,Z1495,Z1495⟩,⟨(R u49 Z2551 49),(R (R Z6769 u68 68) u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3663⟩,⟨⟨Z579,Z5179,Z579,Z579⟩,⟨Z1800,(R Z6054 u92 92),Z1800,Z1800⟩,⟨(R Z2986 u42 42),(R Z7012 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3874⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,(R Z6211 u82 82),Z2029,Z2029⟩,⟨(R Z3226 u110 110),(R (R Z7246 u82 82) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,(R Z5715 u96 96),Z1302,Z1302⟩,⟨Z2364,(R Z6588 u110 110),Z2364,Z2364⟩,⟨Z3491,(R Z7732 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5054 u76 76) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1536,Z5831,Z1536,Z1536⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6831 u68 68),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3719⟩,⟨⟨(R u79 Z659 79),(R (R Z5328 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6096 u118 118),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3018,(R Z7070 u92 92),Z3018,Z3018⟩,(R Z4072 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5465,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z6255 u83 83),Z2083,Z2083⟩,⟨(R u127 Z3252 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4974 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,(R (R Z5747 u96 96) u120 120),Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R Z6700 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3557⟩,⟨⟨(R u65 Z434 65),Z5101,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1629,(R Z5960 u68 68),Z1629,Z1629⟩,⟨Z2806,(R Z6899 u118 118),Z2806,Z2806⟩,Z3759⟩,⟨⟨Z708,(R (R Z5351 u22 22) u86 86),Z708,Z708⟩,⟨Z1918,Z6132,Z1918,Z1918⟩,⟨(R u44 Z3087 44),(R Z7124 u110 110),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4168⟩,⟨⟨Z1064,(R Z5533 u96 96),Z1064,Z1064⟩,⟨(R u106 Z2182 106),(R Z6404 u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3270 63),(R (R Z7576 u92 92) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R (R Z4788 u22 22) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1247,Z5613,Z1247,Z1247⟩,⟨(R u44 Z2251 44),(R Z6464 u92 92),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3355,(R Z7642 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z265,(R (R (R Z5009 u76 76) u96 96) u120 120),Z265,Z265⟩,⟨(R Z1418 u20 20),Z5784,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2534 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3633⟩,⟨⟨(R u106 Z505 106),Z5152,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1755 106),(R (R Z6022 u68 68) u118 118),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2940 113),(R Z6976 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩,⟨⟨(R u79 Z746 79),(R (R Z5378 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1954 104),(R (R Z6187 u82 82) u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3188,(R (R Z7227 u82 82) u92 92),Z3188,Z3188⟩,(R (R (R Z4302 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4916 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1289,Z5671,Z1289,Z1289⟩,⟨(R Z2343 u110 110),Z6547,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3420,(R (R Z7684 u92 92) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z302 15),(R Z5028 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1500,Z5812,Z1500,Z1500⟩,⟨Z2594,(R Z6809 u68 68),Z2594,Z2594⟩,Z3670⟩,⟨⟨(R u44 Z585 44),Z5189,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1813,Z6064,Z1813,Z1813⟩,⟨(R u106 Z2994 106),(R Z7036 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3880⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2061 104),(R (R Z6220 u82 82) u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3232 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4628⟩⟩,⟨⟨⟨Z88,(R (R (R Z4950 u22 22) u76 76) u86 86),Z88,Z88⟩,⟨Z1306,(R Z5720 u96 96),Z1306,Z1306⟩,⟨(R Z2371 u42 42),(R Z6615 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3498,(R Z7746 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5075 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1549 u96 96),Z5853,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2707 49),(R Z6839 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3730⟩,⟨⟨Z680,(R (R Z5332 u22 22) u86 86),Z680,Z680⟩,⟨Z1893,(R Z6104 u82 82),Z1893,Z1893⟩,⟨(R u63 Z3037 63),Z7106,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4086 u76 76)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5479,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2107 u42 42),(R Z6272 u83 83),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3256 127),(R Z7353 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4979 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,(R Z5752 u96 96),Z1366,Z1366⟩,⟨(R u49 Z2510 49),(R Z6713 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572⟩,⟨⟨(R u65 Z446 65),Z5109,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5971 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6906 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨Z718,(R (R Z5355 u22 22) u86 86),Z718,Z718⟩,⟨Z1923,Z6146,Z1923,Z1923⟩,⟨(R (R Z3120 u92 92) u108 108),Z7136,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4188⟩,⟨⟨(R Z1071 u86 86),Z5547,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6412,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3274 63),(R Z7593 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4795 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1262,Z5621,Z1262,Z1262⟩,⟨(R u44 Z2261 44),(R (R Z6488 u92 92) u118 118),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3373,(R (R Z7650 u92 92) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R Z273 u22 22),(R Z5015 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1470,Z5790,Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3641⟩,⟨⟨(R u15 Z519 15),Z5157,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1786,(R Z6028 u68 68),Z1786,Z1786⟩,⟨(R u113 Z2952 113),Z6982,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩,⟨⟨(R u79 Z750 79),(R (R Z5382 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1999 u40 40),(R Z6195 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3197,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3197,Z3197⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1293,Z5678,Z1293,Z1293⟩,⟨Z2350,(R Z6562 u118 118),Z2350,Z2350⟩,⟨Z3455,(R Z7693 u110 110),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z320 15),(R Z5043 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1507,Z5823,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6819 u68 68) u92 92),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3686⟩,⟨⟨(R u15 Z634 15),(R (R Z5314 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1818,Z6072,Z1818,Z1818⟩,⟨(R u106 Z3001 106),(R Z7042 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z5411 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2069 104),(R Z6230 u82 82),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u63 Z3238 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4962 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1320,(R Z5724 u96 96),Z1320,Z1320⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6627,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3506,(R (R Z7813 u110 110) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5080 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5862,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R Z6847 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨Z691,(R (R Z5339 u22 22) u86 86),Z691,Z691⟩,⟨Z1899,Z6119,Z1899,Z1899⟩,⟨(R u127 Z3051 127),(R Z7110 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5510 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z2113 106),(R Z6290 u83 83),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3260 127),(R Z7361 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4985 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1390 u92 92),Z5757,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2518 49),(R Z6721 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589⟩,⟨⟨(R u65 Z452 65),Z5128,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5984 u68 68) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z6913 u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3771⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5363 u22 22) u86 86) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1931,(R Z6156 u110 110),Z1931,Z1931⟩,⟨(R u63 Z3140 63),(R Z7169 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4262 u22 22) u86 86)⟩,⟨⟨Z1129,Z5565,Z1129,Z1129⟩,⟨(R u44 Z2191 44),(R Z6435 u110 110),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3317,Z7604,Z3317,Z3317⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4901 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1273,(R Z5647 u120 120),Z1273,Z1273⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6495,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3380,(R (R Z7658 u92 92) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z288,(R Z5019 u76 76),Z288,Z288⟩,⟨Z1481,Z5803,Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R (R Z6758 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3647⟩,⟨⟨(R u79 Z555 79),Z5163,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,(R Z6035 u82 82),Z1791,Z1791⟩,⟨(R u113 Z2958 113),Z6993,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5387 u22 22) u86 86) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2006 104),(R Z6200 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3210,(R Z7239 u82 82),Z3210,Z3210⟩,Z4508⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1298,Z5707,Z1298,Z1298⟩,⟨Z2357,Z6567,Z2357,Z2357⟩,⟨Z3465,(R Z7708 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z340 79),(R Z5050 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1516,Z5827,Z1516,Z1516⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3701⟩,⟨⟨(R u79 Z648 79),(R (R Z5323 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u44 Z1833 44),(R Z6087 u110 110),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u106 Z3007 106),(R (R Z7056 u83 83) u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R (R (R Z4057 u22 22) u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z6244 u83 83),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u127 Z3248 127),(R Z7297 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4708⟩⟩,⟨⟨⟨Z154,(R Z4969 u76 76),Z154,Z154⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5730 u96 96),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3525⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2765,(R (R (R Z6879 u68 68) u110 110) u118 118),Z2765,Z2765⟩,Z3747⟩,⟨⟨Z695,(R (R Z5343 u22 22) u86 86),Z695,Z695⟩,⟨Z1907,(R Z6124 u92 92),Z1907,Z1907⟩,⟨(R u127 Z3062 127),Z7118,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4116 u76 76)⟩,⟨⟨Z1038,Z5517,Z1038,Z1038⟩,⟨Z2135,Z6316,Z2135,Z2135⟩,⟨(R u63 Z3266 63),(R Z7424 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4991 u76 76) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1398,Z5763,Z1398,Z1398⟩,⟨(R u113 Z2526 113),(R (R Z6729 u68 68) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R Z482 u42 42),(R Z5139 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1733 u42 42),(R Z5992 u68 68),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6922 u83 83),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,Z3814⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R (R Z6170 u82 82) u83 83),Z1941,Z1941⟩,⟨(R u127 Z3154 127),(R (R Z7179 u82 82) u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4274 u22 22) u86 86)⟩,⟨⟨(R Z1154 u24 24),(R Z5598 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2237 u108 108),Z6445,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3321,(R Z7629 u110 110),Z3321,Z3321⟩,(R Z4850 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22020 ok22020)
