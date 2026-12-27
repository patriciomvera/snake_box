import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162451) (lf 9002947967751213940810) (lf 90117)) (node (lf 30239724216359) (lf 11543511064) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 12483035194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663525072) (lf 990873288056143884) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 2885804043) (lf 107213927612432) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 10469359644) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307415701) (lf 954876377143345230) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554777) (lf 7674674278363839266836) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46731190542357) (lf 138551552737404) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 119858042454056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 111057050353700) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056879) (lf 13959299108) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 9297915697060171284496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6912860231) (lf 927843789363068986) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720617126) (lf 15838576735) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522841) (lf 8707800052675719594040) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3342685) (lf 8707854109065387671632) (lf 1335443)) (node (lf 31338833174537) (lf 14227767320) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955422773392) (lf 138552290541646) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 846777889042399244) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 107214597963800) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 8043645193033766928412) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 1135024762163822678) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 13826023502) (lf 1677910035) (lf 1677910035)) (node (lf 139100906021037) (lf 7822284270745919422504) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 909828286174543928) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 103365233573926) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 117657408552976) (lf 221207) (lf 221207)) (node (lf 5436383241) (lf 116559776055380) (lf 5436383241) (lf 5436383241)) (node (lf 68727060930661) (lf 81372987424776) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 108864268189756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 107762072748165) (lf 3342701) (lf 1099008065946943596) (lf 107762072748165)) (node (lf 102815948431499) (lf 105559559241752) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 136355548954736) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 1098986069003108364) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361882121) (lf 92369915854888) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136297) (lf 1116978477548699676) (lf 66524279136297) (lf 66524279136297)) (node (lf 16644776148) (lf 990866691188293640) (lf 16644776148) (lf 16644776148)) (node (lf 70926889558109) (lf 9003001981259928535060) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330428900450345598984) (lf 1080969474624847936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581247) (lf 1116985074618466344) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 14966882372) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 108863060230186) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 963849491537641488) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 14227767342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 7305739390291907379208) (lf 16980517101) (lf 16980517101)) (node (lf 3277113) (lf 134153036005436) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1677795335) (lf 3219847) (lf 1677795335) (lf 1677795335)) (node (lf 4362461225) (lf 6715371533333206204444) (lf 4362461225) (lf 4362461225)) (node (lf 12544200348022960848916) (lf 981886979791339578) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130803) (lf 16375513100) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 11544059950) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 11274666024) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 778252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 936852081955274788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 9663873040) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 12886310976) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 13960208464) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7748515317645549535288) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 11274616856) (lf 10805813393) (lf 10805813393)) (node (lf 129757137731780) (lf 1135039055815114798) (lf 129757137731780) (lf 129757137731780)) (node (lf 16040943823) (lf 114358336749576) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 14497120324) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 120959835799626) (lf 1106053)) (node (lf 127005875314855) (lf 376856) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965263) (lf 113262583201856) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 101158828146700) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 9664225296) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322978) (lf 102265050841116) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 9298140911126400680014) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283577) (lf 101165002326036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981044251920580612) (lf 1597486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222026781) (lf 138549740404776) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 1564708) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 990907372917112868) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 864785696119324688) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 927847087897952320) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 16376389748) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 990910677626093624) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3440993) (lf 9003074071839315427408) (lf 872488965)) (node (lf 3825541129) (lf 16107044888) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222141603906) (lf 136353669906516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 118759604289548) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 117660831105048) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 8043708243428550230044) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 9298239996915272777818) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 8117504222524730900500) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1597536) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472861) (lf 9150449844055423057960) (lf 139101174472861) (lf 139101174472861)) (node (lf 12986944728738600452128) (lf 909830485197799484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958111) (lf 108862791794726) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 136349106503696) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1080981569856733270) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 945830694041714696) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162411) (lf 7748569363040101335100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 1053936882281627786) (lf 113256140750872) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8929206034056095482002) (lf 864791190456238134) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 945870276460675084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82209907356971112272592904) (lf 13087604776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023577) (lf 94569274654760) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961290) (lf 81370235961356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 909820588183601188) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378251) (lf 116559172075604) (lf 1946378251) (lf 1946378251)) (node (lf 4362575929) (lf 1409070) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 13288333382) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 8707800044979138199594) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 9298275985030361579536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722117) (lf 16643981358) (lf 14832722117) (lf 14832722117)) (node (lf 139104127590573) (lf 8707691939896383438856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2751668233) (lf 3441021) (lf 2751668233) (lf 2751668233)) (node (lf 7583834159) (lf 756690505747988508) (lf 7583834159) (lf 7583834159)) (node (lf 134704738771155) (lf 8855365002464456196160) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880279) (lf 936830091722522644) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 105564660326464) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 954855485616799784) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 846758100181942292) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 118760409694244) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537051025429) (lf 7084252365015470014480) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 14631141466) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 990907373118521426) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 8707746009480191049784) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 92365419511832) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 116560447045686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211053) (lf 1062968268442927112) (lf 7584211053) (lf 7584211053)) (node (lf 3424585) (lf 9003002007648207601732) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 8117513262709334491216) (lf 1597573)) (node (lf 8486322021408760414342) (lf 6442827800) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7584096337) (lf 12885688384) (lf 7584096337) (lf 7584096337)) (node (lf 16577896691) (lf 14495809548) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 89619862126608) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 963886874932985940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284664) (lf 103364025614356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670533) (lf 13087719478) (lf 117108525670533) (lf 117108525670533)) (node (lf 1423172670715281436) (lf 819747497601056808) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 139103053717661) (lf 990885382885965866) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 1769508) (lf 2105595) (lf 2105595))) (node (node (lf 846764701413228692) (lf 1116987275252531216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035945575865442498) (lf 1080969475228827712) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 882780298318807048) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 120958627840056) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 120960372670546) (lf 2483134469)) (node (lf 11342758024) (lf 954863182198259736) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 136353804124246) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681428) (lf 936852081955274764) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 136352529055768) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 8855392004271011168284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1135043453861691488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 8117513229723985657876) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 8043735271623384268840) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876645) (lf 891820484734795844) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 14496874534) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 7822347307946563190800) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 136350985551968) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 1098953083654012936) (lf 16175177963) (lf 16175177963)) (node (lf 3162419) (lf 8707800054874742849596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 12617883818) (lf 1135026961187029016) (lf 12617883818) (lf 12617883818)) (node (lf 51132995624981) (lf 8855401025763917086774) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 1098992666072973324) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 936836693155233928) (lf 954870334661230632) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136902151184567) (lf 927836092513239080) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139091) (lf 108858027065356) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 891813885987192868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 119857706958938) (lf 10537361555) (lf 10537361555)) (node (lf 141300197728417) (lf 113261241024558) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925315) (lf 118760812568650) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281792) (lf 129753781469226) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346525) (lf 10469212184) (lf 4362346525) (lf 4362346525)) (node (lf 15906513093) (lf 105559559241774) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 972891881875308612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583637521) (lf 94568469348380) (lf 7583637521) (lf 7583637521)) (node (lf 121510330785941) (lf 9298140903429819285568) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 9932406804) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 116561320181844) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1116985074618056744) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 945837291984273428) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 1098986069003108388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 9150287701274697891856) (lf 33537050976269) (lf 33537050976269)) (node (lf 5704818693) (lf 16912842876) (lf 5704818693) (lf 5704818693)) (node (lf 134156258156740) (lf 120960775348316) (lf 134156258156740) (lf 134156258156740)) (node (lf 3277077) (lf 7674755362948341383224) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 11543101464) (lf 1368227) (lf 1368227)) (node (lf 131405666967751) (lf 131953610063926) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242064) (lf 134149546344456) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244363) (lf 111063962566726) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 14497218640) (lf 1597575)) (node (lf 31338833174565) (lf 12214255640) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174948559) (lf 116562057658446) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 134148203511820) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094170578948) (lf 13087637528) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 136349911810076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1135023662652194900) (lf 1761367) (lf 1761367)) (node (lf 1153058410180837560) (lf 972885281584218132) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 116558232961156) (lf 12885450816) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557187757) (lf 7084387486198430908456) (lf 106115557187757) (lf 106115557187757)) (node (lf 794719) (lf 12819251250) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 1098999263142838308) (lf 2105535) (lf 2105535))) (node (node (lf 990895282853224596) (lf 102264245534736) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8486466157489704943750) (lf 113261241172046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 9126903816) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 134152767569976) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 1062970472834891868) (lf 4630814725)) (node (lf 1400875) (lf 1135007169977434136) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 136354072559706) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 936856480001851404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973581) (lf 981891931620196380) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558569) (lf 8855419025868775440412) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564376788) (lf 882780300131205128) (lf 14564376788) (lf 14564376788)) (node (lf 2072701) (lf 14496727060) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 878307492667850806) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 963862685677174824) (lf 532543) (lf 532543)) (node (lf 942187) (lf 118760409915460) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 101166478721066) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 9150512881256066826256) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 12214255662) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 6567806576947399835656) (lf 15906726061) (lf 15906726061)) (node (lf 3359031) (lf 990910677894529084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 15839232173) (lf 1135039055815114776) (lf 15839232173) (lf 15839232173)) (node (lf 64327672045637) (lf 1135007169977778230) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 120960775323660) (lf 8121147479) (lf 8121147479))) (node (node (lf 114359947894920) (lf 1080956280485314600) (lf 114359947894920) (lf 114359947894920)) (node (lf 136352328261814) (lf 94569275064360) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 115455096930316) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 118759604289572) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 1117024659922944112) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 136350985551918) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1597603) (lf 14966931530) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 8117414170323392626744) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 1080949679992307736) (lf 6509830169) (lf 6509830169)) (node (lf 120960239354052) (lf 1080980466318344238) (lf 120960239354052) (lf 120960239354052)) (node (lf 7449731119) (lf 9002920909869565952008) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 8117513256112264724548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368641532036) (lf 3506559) (lf 92368641532036) (lf 92368641532036)) (node (lf 1466419) (lf 981879287236476956) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 9150666030031676768320) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872528070710259515448) (lf 6789167512429386874900) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 11544060000) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 105564391079976) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 14966489108) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513899808129212) (lf 13556596772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127537679366701088780) (lf 7084306408210998558736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369543813) (lf 963870387358842934) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 14765514844) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 7748569360841078079544) (lf 3408153) (lf 3408153))) (node (node (lf 1315106069458231330) (lf 105564659515416) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405532684431) (lf 113262180548666) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 882786895388639244) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359055) (lf 120959567364166) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 972892981789605962) (lf 90119)) (node (lf 88859811084653856798556166) (lf 131952938975256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 131953878499386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9932275724) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 107212047761424) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 864776894657445916) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771093) (lf 963883576398102606) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775554745) (lf 7748461254658811691028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190509573) (lf 376867) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150619963546) (lf 11275075624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 114355585286180) (lf 14832853205) (lf 14832853205)) (node (lf 1056863) (lf 1062963868517138468) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 94567664042000) (lf 103914386186389) (lf 103914386186389)) (node (lf 5302181895) (lf 963872586382098490) (lf 5302181895) (lf 5302181895)) (node (lf 1925227) (lf 15839518828) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 972892980581646392) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3318163) (lf 9003002014245277368400) (lf 1597587)) (node (lf 3825541157) (lf 14362001432) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 882806686598234124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 107215269134360) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 864776896805077020) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1080983764853325914) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 111060607123476) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 14362894422) (lf 1677910023) (lf 1677910023)) (node (lf 139100906021021) (lf 7896071247040891846696) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 12819300408) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 7674728331454972461094) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 119856431841296) (lf 221199) (lf 221199)) (node (lf 1477224662940811272) (lf 1080980470345105492) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 13429788193594314408036) (lf 828737101985251336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 7674755365147364638780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3285391) (lf 129757136912476) (lf 1105927)) (node (lf 129205167038635) (lf 1080969471201902616) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 138554572243056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 118760543928332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2214731789) (lf 107213658374184) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136281) (lf 1134992876326617116) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 12818907144) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 129752305074196) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428900450345582600) (lf 1116999922857476160) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564859) (lf 1134999473396383784) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 909835982755938374) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 111062083518506) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 981863890047156240) (lf 1564823) (lf 1564823)) (node (lf 14027415749) (lf 14630469678) (lf 14027415749) (lf 14027415749)) (node (lf 139104396091565) (lf 7453313342881852227592) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309881) (lf 7453376426261984362564) (lf 3309881) (lf 3309881)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154452497) (lf 7084306414808068325404) (lf 3154452497) (lf 3154452497)) (node (lf 12544308438262509879316) (lf 1080966172667281466) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130791) (lf 801722100888141844) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 13087637550) (lf 5570453523) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 819747494782418984) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675162) (lf 1826828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 118759872757796) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 79171279847440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 13825835086) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 13959422032) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 972885284000137272) (lf 3178765) (lf 3178765))) (node (node (lf 12953329821) (lf 819747494782369816) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 102266795671606) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 9002947931467330224136) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 1062968272469459012) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 129755928952906) (lf 1138821)) (node (lf 819747502366670982) (lf 100059182383128) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436465169) (lf 116561118134336) (lf 5436465169) (lf 5436465169)) (node (lf 7986896947) (lf 107756703219724) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 13087408144) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 105563585773596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 1080977167783559246) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641107641) (lf 9002839851673342902292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981046450943836164) (lf 12214255651) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 7084369471799921393704) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853149) (lf 778276) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 14093533220) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 927836090902626320) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 954868685662224448) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 666607512983797768) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 14497022008) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 990910679370924114) (lf 1409359877)) (node (lf 101716168335497) (lf 16643981336) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 138552693194836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 990893079265738764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 119859854393368) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 927827291588378652) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9298276025712291807322) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 139100905906333) (lf 9298023796645367906344) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695200) (lf 990895278490615868) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 111061815083046) (lf 1958079) (lf 1958079))) (node (node (lf 516111) (lf 138548129792016) (lf 516111) (lf 516111)) (node (lf 12175328519692063694914) (lf 119858310938714) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 118756382900232) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 972891881338437692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 1080977167783411736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 8855301946572114755638) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 118761215098892) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697059465) (lf 878301994170105896) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 11544100904) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357961242) (lf 12818087948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 11408850980) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 116561319559252) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 100067101294638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 14966898758) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 14496907306) (lf 17249018097) (lf 17249018097))) (node (node (lf 1318945) (lf 756690501989793816) (lf 1318945) (lf 1318945)) (node (lf 15906463941) (lf 16912449582) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 103363220307976) (lf 15906676909) (lf 15906676909)) (node (lf 3277117) (lf 7674755369545411149892) (lf 3277117) (lf 3277117)))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583686673) (lf 8855193845887406506012) (lf 7583686673) (lf 7583686673)) (node (lf 119311307530389) (lf 8855392024062220468288) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880247) (lf 945837291111481364) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 113261241720910) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 963862685005758504) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 882786897200971796) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 990899676335603748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237069845) (lf 7600761199080276983824) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 1409120) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 14094426194) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 9002893914660080746552) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 1080956277062172696) (lf 319523) (lf 319523)) (node (lf 114912858300615) (lf 117659958689846) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211025) (lf 120955406614536) (lf 7584211025) (lf 7584211025)) (node (lf 3457353) (lf 129755526299716) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 115462680232016) (lf 1138823)) (node (lf 1035927981061849222) (lf 131948911902744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223377) (lf 131954281152576) (lf 6510223377) (lf 6510223377)) (node (lf 16846332147) (lf 120952453365772) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 107212852920344) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 981901273442500692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 7453367392674450538516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85771907383428) (lf 13087752250) (lf 85771907383428) (lf 85771907383428)) (node (lf 11658900736126696767516) (lf 8855256902879259574312) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16980353181) (lf 12819185706) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 129756868476964) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 9664053264) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 1116998272247857216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 936823494652559368) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 8707854095871248138296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 9003002015344788996178) (lf 4630618117)) (node (lf 101166412513416) (lf 100062001020952) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 138552827412566) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087124272316500) (lf 118759872757772) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706439) (lf 878294296783290396) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9298276037806919712880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 115458653700116) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 16643981347) (lf 14429905047) (lf 14429905047)) (node (lf 9298023808194401632412) (lf 954855486422417448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942181) (lf 909834883244310596) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 1098997067475222566) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 8043708236831480463376) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 138550008840288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057873069) (lf 6272640657369000624136) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277107) (lf 9002947960054632546364) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961386) (lf 131948912312344) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135158341) (lf 981884780768084022) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 118761349333004) (lf 2023543) (lf 2023543))) (node (node (lf 114358941237384) (lf 963877533915988008) (lf 114358941237384) (lf 114358941237384)) (node (lf 136901614297257) (lf 954857690277511208) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 111057050353676) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 909828284765110308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 119859854442586) (lf 10537361547) (lf 10537361547)) (node (lf 869299194305118368) (lf 116559775957038) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925283) (lf 990902975072010314) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 107764085456946) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 864776894657298456) (lf 6509830173) (lf 6509830173)) (node (lf 15906611409) (lf 113256140750894) (lf 15906611409) (lf 15906611409)) (node (lf 7584211023) (lf 7674755336560062316552) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 114362363281476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834129) (lf 11544002588) (lf 7583834129) (lf 7583834129)) (node (lf 134704470319301) (lf 1080969471202164800) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 1062930883167944724) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 117659288232022) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 1134999473395974184) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 990873288258060308) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 118760543928356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 774711504548462608) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 837769597792239670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1769663) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 972888582535069752) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 1409048) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 136351656640566) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 81366276538380) (lf 132507192107217) (lf 132507192107217)) (node (lf 3260747) (lf 114362497499206) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 1062968273274765392) (lf 1204363)) (node (lf 22542605918217) (lf 12482723864) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448465) (lf 13825212494) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 990883183660941324) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930116) (lf 286744) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 9298239993616737894484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 8117450179329202356244) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 13087801408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557187741) (lf 837761896110571560) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 11946156082) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 15838576676) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 105562780467216) (lf 270363) (lf 270363)) (node (lf 5436399685) (lf 1080977171810222158) (lf 5436399685) (lf 5436399685)) (node (lf 15772246187) (lf 666607514057605128) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 7674728343549600366652) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 1098999269853921372) (lf 10000343173)) (node (lf 58827831894059) (lf 927847081589604376) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 16107044960) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 945863679390810124) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973577) (lf 89620667432988) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558553) (lf 9150566931048665137180) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354006221012) (lf 909801897895477256) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084845) (lf 1062968269248233492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330320810210796666888) (lf 981891933365026870) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 8855401018067335692328) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 990899676537126980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 7674728333653995716650) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 9298086833846011674640) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 12482723886) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 93467615510536) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 14497054780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 3154468903) (lf 774711505353768988) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 9298239977124063477814) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 1769484) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1080971124227833896) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 1080958479844114472) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003407855771) (lf 14496292876) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 990893079265738788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 138550008840238) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8929278100447367282850) (lf 945870277333106768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 103366441533496) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 1134992876326060056) (lf 4362346513) (lf 4362346513)) (node (lf 129756332376260) (lf 131948912312366) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175194347) (lf 7748569334452799012872) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 115461874925636) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 107212047581200) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 94568469757980) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007239381) (lf 9298239982621621616704) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693419988264583224) (lf 6936804515414115024916) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15944596496403) (lf 13087637600) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260044443) (lf 113260972589096) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 1062930883168428052) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 945870276460675108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 7600815242275805528080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276495052932) (lf 100067101638710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 14764728412) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 972891881070002232) (lf 3424537) (lf 3424537))) (node (node (lf 10773348921001831055364) (lf 113261241024536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 116560715481146) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124990160) (lf 936830091722391564) (lf 132507124990160) (lf 132507124990160)) (node (lf 3440975) (lf 129755660517446) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155659) (lf 3277139) (lf 115462277578826) (lf 155659)) (node (lf 88859811120682653817520134) (lf 136350985551896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 136351925076026) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1062930883167813644) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 9663963152) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 1080949679992455196) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 9298122896727891165262) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775325369) (lf 972878684514353172) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182728842672787832836) (lf 1335342) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 131952670539816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 14496292900) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 1098992666072973348) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 11543904272) (lf 121506572230805) (lf 121506572230805)) (node (lf 6912925767) (lf 102266124894266) (lf 6912925767) (lf 6912925767)) (node (lf 7315742795) (lf 16376127604) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8707809059874974351416) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 129756331606096) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 14630469656) (lf 2751766537) (lf 2751766537)) (node (lf 50033618231379) (lf 14227865684) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 909828284765110284) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 113262784528408) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669479) (lf 8855301932278463594524) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1117012562409160794) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 7748569341049868779540) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 14631329882) (lf 3691192343) (lf 3691192343)) (node (lf 106115557073053) (lf 864783493874843688) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827023) (lf 14966784056) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 972885282792177702) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 9664462864) (lf 778267) (lf 778267)) (node (lf 180325276237832) (lf 1135023665873649748) (lf 180325276237832) (lf 180325276237832)) (node (lf 13429788193594314408036) (lf 909801896485879816) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211559) (lf 972888582803505212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 134155183489116) (lf 2617319431)) (node (lf 837764100167843978) (lf 1116998268757737496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8929188018558074372242) (lf 138555109113976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 13288128524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957261) (lf 11274616867) (lf 5435957261) (lf 5435957261)) (node (lf 35737953443865) (lf 9298239962830412316700) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398278219) (lf 9127583752) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 134150351650836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1080977173353726030) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9150666016837537234984) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 990900776048754758) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 8117504234619358806058) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 1080943082923098128) (lf 1564815) (lf 1564815)) (node (lf 14832771275) (lf 786478) (lf 14832771275) (lf 14832771275)) (node (lf 16175177901) (lf 7674674271766769500168) (lf 16175177901) (lf 16175177901)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677860873) (lf 3391869) (lf 1677860873) (lf 1677860873)) (node (lf 7583686697) (lf 7822176177757792567324) (lf 7583686697) (lf 7583686697)) (node (lf 121510599237843) (lf 1135009369001033786) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130775) (lf 828743699055018004) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1409187) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 864783491727212584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 134153237331980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 12616957988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 14228488276) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 14966980688) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 8117450199120411656248) (lf 3244301) (lf 3244301))) (node (node (lf 12953329809) (lf 864783491727163416) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 105565330604086) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796814) (lf 115457848393736) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3162439) (lf 1098997069488488516) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 134153975529546) (lf 1204357)) (node (lf 1035927981128999074) (lf 105557411610648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62128917192783) (lf 117660629778496) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 111055640756236) (lf 8255332403) (lf 8255332403))) (node (node (lf 909820593553129611) (lf 927848735286345744) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089973376418857106) (lf 113260167282716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 1135020364117311566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303956054201) (lf 7674692292762348781588) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046451145187332) (lf 12215148598) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570860061) (lf 7822239234749645635624) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353237) (lf 1826852) (lf 16980353237) (lf 16980353237)) (node (lf 909407) (lf 1098993765584617508) (lf 909407) (lf 909407))) (node (node (lf 121508719763613) (lf 94567664451600) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486173319) (lf 963875884916981824) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 74769206706184) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 1062968271664152632) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 1062968273408983122) (lf 2483101701)) (node (lf 101166412513416) (lf 16912449560) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 14362083414) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 12348489740) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 10939531288) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 8043735265026314502172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1117024657037197408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 9002947938064399990804) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 16107462768) (lf 14429642899) (lf 14429642899)) (node (lf 864795044787617948) (lf 927833888658145320) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106390194929471084095471648) (lf 12819333180) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 8117504232420335550502) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 837748701971038224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 1135026964408533082) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 990866690986508296) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178801) (lf 8117504244514963456060) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578863022218) (lf 119853210615832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 9150449851752004452406) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 990906273405468684) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114909770817673) (lf 864783498371137576) (lf 114909770817673) (lf 114909770817673)) (node (lf 11511308769138242404392) (lf 819749701456150568) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104576584825608357357895706) (lf 6375637004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 11945787428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 117658683703382) (lf 6107144219) (lf 6107144219)) (node (lf 106115557171361) (lf 102266124582958) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892515) (lf 936859779543466058) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1098997067743658026) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830105) (lf 94568469200920) (lf 2214830105) (lf 2214830105)) (node (lf 15906611403) (lf 102261024309294) (lf 15906611403) (lf 15906611403)) (node (lf 16980484269) (lf 7453367386077380771848) (lf 16980484269) (lf 16980484269)) (node (lf 3309885) (lf 111063828348996) (lf 3309885) (lf 3309885)))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362412049) (lf 9150341751067296202780) (lf 4362412049) (lf 4362412049)) (node (lf 121510330785989) (lf 963875879816708160) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 118757188206612) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 113262785298510) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 92365419561000) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 13153894436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069837) (lf 7822122127965194256400) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 16107536496) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 14093639762) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 108863999754296) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 1116985074618007576) (lf 352291) (lf 352291)) (node (lf 131405666967755) (lf 119858981978166) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657969261) (lf 9003001974662858768392) (lf 8657969261) (lf 8657969261)) (node (lf 3539273) (lf 134153572876356) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 9002956978249003581520) (lf 1204359)) (node (lf 1384489) (lf 136347495284760) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 136352327729216) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 294924) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206973497100812292) (lf 107213658325016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424767508531) (lf 10469769244) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 9298140914424935563348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 7674728321559367811092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 12885426211) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423205656064114716) (lf 9150404808059149271080) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135028616763703452) (lf 14966669354) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 134154915053604) (lf 2105583) (lf 2105583))) (node (node (lf 990895282853224602) (lf 79171280027664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035941177349128326) (lf 1135012670757371968) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 118756382703624) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 9003002001051137835064) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 134154512400466) (lf 2483200005)) (node (lf 101166412513416) (lf 1080963973643681816) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 14630518874) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 12616957964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 927820697673220230) (lf 107213927710748) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1826879) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 9002956945263654748180) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135011022429847708) (lf 8855392010868080934952) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 827427) (lf 936856481008582724) (lf 827427) (lf 827427)) (node (lf 8658067553) (lf 129753513033766) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 927820694518611984) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 1117024660526923888) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 6789149491433807593480) (lf 16980484331) (lf 16980484331)) (node (lf 3309875) (lf 972892980850081852) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 15839109290) (lf 138546787385368) (lf 15839109290) (lf 15839109290)) (node (lf 46734814781461) (lf 9298140897932261146678) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 14093533196) (lf 8121147507) (lf 8121147507))) (node (node (lf 114359947894926) (lf 981891932425502760) (lf 114359947894926) (lf 114359947894926)) (node (lf 136902151184553) (lf 963864889532268584) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139083) (lf 114355585286156) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 936849882931986468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 131952334995552) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151800) (lf 11543511086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 13557555274) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 114361155321906) (lf 3187075) (lf 3187075))) (node (node (lf 2214797329) (lf 981870486713761816) (lf 2214797329) (lf 2214797329)) (node (lf 15906611397) (lf 1080977167783411758) (lf 15906611397) (lf 15906611397)) (node (lf 7584210991) (lf 8117477194329896861704) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 9002947964452679057476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92368171745412) (lf 3441023) (lf 92368171745412) (lf 92368171745412)) (node (lf 1369129474180055056) (lf 864785696924631068) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 117112149942421) (lf 1116998268757999680) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393785) (lf 1098959680723779604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161436819) (lf 117660831809622) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 100066832859176) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 12819005460) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 13288128548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 756683905322778640) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369674949) (lf 864791195556511798) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 1769567) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 111063023042616) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 100067101294616) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 138550679928886) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347153) (lf 801722100888010764) (lf 141303419347153) (lf 141303419347153)) (node (lf 3293515) (lf 14497136710) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335435) (lf 3277149) (lf 1098997070293794896) (lf 1335435)) (node (lf 3825541159) (lf 12885426200) (lf 3825541159) (lf 3825541159)) (node (lf 132505178595473) (lf 131955220676686) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315731) (lf 11140382732) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 548888) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 819740900531290140) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 981902372954128470) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615731) (lf 107762072190996) (lf 8389615731) (lf 8389615731))) (node (node (lf 116558702747780) (lf 13825064995) (lf 116558702747780) (lf 116558702747780)) (node (lf 139101174472891) (lf 8855274917277769089064) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 14966734898) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 16375513124) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 113259361976336) (lf 270359) (lf 270359)) (node (lf 4765294601) (lf 1135020367338766414) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613)) (node (lf 3260709) (lf 972885284268572732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3260781) (lf 15839461484) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 963875879145439256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 16643981408) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 118760409694220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435957263) (lf 107212853477404) (lf 5435957263) (lf 5435957263)) (node (lf 66524816023607) (lf 9298140883638609985564) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221012) (lf 936823495659749384) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084829) (lf 1098997066267262996) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330428900450345598996) (lf 1116999922186387510) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 981877084186689576) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 13154902084) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 972885283060613162) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 954842292282884112) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 12885426222) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 6936804508817045258248) (lf 16175177957) (lf 16175177957)) (node (lf 3506487) (lf 120958896275516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 7449468971) (lf 756690502392545308) (lf 7449468971) (lf 7449468971)) (node (lf 64327672045589) (lf 864793389479493690) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 14764703756) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 1135014319756378152) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780456) (lf 1116987276863143976) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003407790235) (lf 120952655151116) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067049149) (lf 12348489764) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 702640708586242064) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 12215222326) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 118761215221840) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7453367412465659838520) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 94569274605592) (lf 6509830161) (lf 6509830161)) (node (lf 129757137731786) (lf 136347495694382) (lf 129757137731786) (lf 129757137731786)) (node (lf 16175194343) (lf 972891877848776712) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 9002956971651933814852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885787659) (lf 878294295977984016) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 1080958479038808092) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510599237781) (lf 9298276011418640646208) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693423836756623416) (lf 7231952420594004721684) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 46731190509587) (lf 131952939393136) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 116559507521576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 105015977410596) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872510601273245884) (lf 118761215098916) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 7822176171160722800656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1080963977670688822) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 14967079004) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 8117504242315940200504) (lf 3473689) (lf 3473689))) (node (node (lf 1315106069256880132) (lf 117659287601176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8191291231262545068174) (lf 117660227125306) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731837136) (lf 945837291111350284) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3457359) (lf 134153707094086) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 14497169482) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 138550008840216) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223439) (lf 138550948364346) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 1098959680723648524) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 10939924496) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 100066027552796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 981897974907617358) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283609) (lf 8117396136133673811988) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980732527781374738436) (lf 548910) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 136350717116456) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 120952655151140) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007711) (lf 118761349333028) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 819749699845537808) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 1080966176693944378) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 16375513183) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 9002956965054864048184) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3408225) (lf 134154378182736) (lf 1089541)) (node (lf 31338833158153) (lf 786456) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026216531) (lf 131955623329876) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 936849882931986444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723143) (lf 117658683621400) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669463) (lf 9298023790048298139676) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1135026961187078234) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 972891878654083092) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 1335392) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472877) (lf 8855301938875533361192) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976450695248) (lf 882808887433527356) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023615) (lf 107763280150566) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 131951059927056) (lf 188431) (lf 188431)) (node (lf 180325276221448) (lf 117659287683158) (lf 180325276221448) (lf 180325276221448)) (node (lf 1639371844329750628) (lf 936823494652755976) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227943) (lf 111063291478076) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 134156257230956) (lf 4764803079)) (node (lf 1053944578930204834) (lf 1135012667535654936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8929206032956583854226) (lf 7822284278442500816950) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 13556596748) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5435957257) (lf 11274838056) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023593) (lf 9298275991627431346204) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626072694859) (lf 14966390792) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 11140382756) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 1135020364117164067) (lf 1946378259) (lf 1946378259)) (node (lf 1581121) (lf 9298239969427482083368) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 13289119814) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 114360618450986) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 1134986279256850448) (lf 1826959) (lf 1826959)) (node (lf 15906513099) (lf 16107044910) (lf 15906513099) (lf 15906513099)) (node (lf 16980484325) (lf 101164197019656) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 972886384317087812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (node (lf 4362461201) (lf 8043537106642709839900) (lf 4362461201) (lf 4362461201)) (node (lf 119311307530437) (lf 927847082797678656) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 882786895388770324) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1597612) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 927833887449923624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 81370236092436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 945863679390810148) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15944730714125) (lf 85771570872336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 14362706006) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 118761349439570) (lf 7852564517) (lf 7852564517)) (node (lf 3260685) (lf 107764488110136) (lf 3260685) (lf 3260685))) (node (node (lf 105563922071696) (lf 954855485616750616) (lf 105563922071696) (lf 105563922071696)) (node (lf 100949364644900102929465358) (lf 113261912113206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 14496628744) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 120959433146436) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 972892982192259152) (lf 1335429)) (node (lf 1035920284480454790) (lf 113254932529176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412305) (lf 119859653066816) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 114354578292748) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 963877532305375248) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 116558702215196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 9150666037728258162766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315284696) (lf 972880883537641492) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723839311901) (lf 7896026211044618059816) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832803997) (lf 12819152934) (lf 14832803997) (lf 14832803997)) (node (lf 115457138689183988937637950) (lf 120960775323684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730837) (lf 1080958478233501712) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023044231) (lf 105564659777600) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 828737101985054728) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 1098997068683182136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1098997070428012626) (lf 1409392645)) (node (lf 12349415590) (lf 864791188308672536) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020456222074355730) (lf 131955757547606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681444) (lf 1062950674377408524) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 131954482479128) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 954848889352650780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1135039055815114848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 972892978165727252) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 16107044931) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898730668) (lf 8855364989270316662824) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 12987084341976450596896) (lf 1062952873400983612) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105473) (lf 114360350015526) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 864770299735310352) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 131952938975328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 9127100424) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 114361826410556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 1080983764853276696) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672045651) (lf 9298023804341949300790) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 13959299084) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87970662170760) (lf 927848736896958504) (lf 87970662170760) (lf 87970662170760)) (node (lf 106115288719529) (lf 864785697729937448) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439179) (lf 107758515421196) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 882806686598234148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 117660831187030) (lf 6107389979) (lf 6107389979)) (node (lf 141300197728441) (lf 105564659515438) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 120957688315946) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 85764994203672) (lf 2214830097) (lf 2214830097)) (node (lf 14832771269) (lf 954868679756480558) (lf 14832771269) (lf 14832771269)) (node (lf 9298240007368016167084) (lf 107761266884616) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3350935) (lf 7748569367438147846212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834153) (lf 9297915703657241051164) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206611) (lf 981890278326222912) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 990873288056274964) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 116559776604244) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 1080956277062221864) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 936830092729516052) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 1062957271447273508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 702640713149677584) (lf 51131384569883) (lf 51131384569883)) (node (lf 6778691653) (lf 16644407416) (lf 6778691653) (lf 6778691653)) (node (lf 16443547845) (lf 14966997074) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 8707755016679445807160) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 1134999473395925016) (lf 417827) (lf 417827)) (node (lf 114912858300559) (lf 12214599734) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194641) (lf 129751499767816) (lf 7584194641) (lf 7584194641)) (node (lf 3162443) (lf 9003074065242245660740) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 990910679236706384) (lf 1335431)) (node (lf 2751782949) (lf 138546786975768) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192721) (lf 138551351017536) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 129749620129804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930122) (lf 11544059928) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93694038668630720082395158) (lf 131951865233436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834291348) (lf 1080980466318442580) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315055288) (lf 7748515297854340235284) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 116558702747794) (lf 12886237248) (lf 116558702747794) (lf 116558702747794)) (node (lf 1423205656265465884) (lf 9297978760649094119464) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1826911) (lf 118759201955890) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 14764703780) (lf 2105567) (lf 2105567))) (node (node (lf 990895282651873428) (lf 100065222246416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575395639430) (lf 954876382243618894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 990866690986311688) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 129754720993336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 14765719644) (lf 4630683653)) (node (lf 12349415560) (lf 1116992771199516696) (lf 12349415560) (lf 12349415560)) (node (lf 133605361361107) (lf 131956025983066) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 909834881834975244) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1187857) (lf 981870486713819164) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 981870487116922908) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 105012487553032) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298289549712696230074) (lf 990910675210174484) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301653) (lf 16913031292) (lf 31337759301653) (lf 31337759301653)) (node (lf 1135012671898615964) (lf 9298113868637915480104) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 134151559610406) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 8855364976076177129488) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 1135039059036438640) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 91268592222216) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326259) (lf 115461338054716) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961386) (lf 1117024657037197336) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135158293) (lf 1080963973644025910) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 1098993765584617484) (lf 8121147495) (lf 8121147495))) (node (node (lf 936836693155233928) (lf 107213658783784) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105565532897448) (lf 981879288041783336) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003407855819) (lf 115461539381260) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 945857082320945188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 138549404860512) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933595545760) (lf 131952938975278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990819) (lf 13556768842) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 8707809056576439468082) (lf 3227907) (lf 3227907))) (node (node (lf 4362346521) (lf 85768349646872) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472298791108) (lf 116554675683374) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449927727) (lf 111059801817096) (lf 7449927727) (lf 7449927727)) (node (lf 3506497) (lf 972892981386952772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92368641532038) (lf 3473791) (lf 92368641532038) (lf 92368641532038)) (node (lf 1369155863667081232) (lf 927836091707932700) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 134704470319253) (lf 1135012667535917120) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693423836756623476) (lf 91269397528596) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7748434236364146507923) (lf 119859855065178) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 102265856147496) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 9932890132) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345000124) (lf 936859778536783908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 92368640737296) (lf 51131384569869) (lf 51131384569869)) (node (lf 14295801989) (lf 927841590339813430) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 1827032) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 8707773031077955321912) (lf 3375385) (lf 3375385))) (node (node (lf 1315073083908046852) (lf 102266124582936) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 113813078204559) (lf 105565599039546) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837136) (lf 828743699054886924) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3342667) (lf 1062968272603676742) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597579) (lf 3293533) (lf 120960238452816) (lf 1597579)) (node (lf 2751782921) (lf 13825064984) (lf 2751782921) (lf 2751782921)) (node (lf 16174948497) (lf 136353267253326) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 882798990016725004) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 1597464) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957911) (lf 8855256896282189807644) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 1080981565830070358) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 9002893894868871446548) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (node (lf 103916399599773) (lf 7600923341861002149928) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 101166210285606) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 116557896908816) (lf 778273) (lf 778273)) (node (lf 5436399625) (lf 981901278542774356) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930667) (lf 7674512142180183867400) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309861) (lf 107764756545596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 16376332404) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 981890277923356696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 16912449632) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 13153894412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140957193) (lf 94569275613224) (lf 1140957193) (lf 1140957193)) (node (lf 31339772715033) (lf 1080949679992864796) (lf 31339772715033) (lf 31339772715033)) (node (lf 16644776150) (lf 945830694914506760) (lf 16644776150) (lf 16644776150)) (node (lf 68727731888189) (lf 120956211920916) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10330428896601853558792) (lf 102265520914490) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516143) (lf 1080956277062631464) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 13154115652) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 107763548586026) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 8855391997673941401616) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 13825065006) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057823917) (lf 7231952413996934955016) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522871) (lf 129754989428796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 92369446043676) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 954865382027067450) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 15838576652) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 11543101475) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261800) (lf 1135001675372658728) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956933029675210) (lf 1564684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 1062950674377408548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 94567663861776) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 12483657786) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 990906273606893648) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 92362064068632) (lf 6510092321) (lf 6510092321)) (node (lf 129757137682628) (lf 138546787385390) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194319) (lf 8117504215927661133832) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 990910678431400004) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033271307) (lf 94568939913232) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1135001674567352348) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771141) (lf 8043735292514105196622) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693423836756607032) (lf 7453313349478921994260) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 15944596496389) (lf 138550009159804) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029098) (lf 117659019165736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441861204) (lf 107758515421220) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056887) (lf 990906273405468708) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 756683908678221840) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5839118407) (lf 1116992774689718326) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 15839256684) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 114361557975096) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 119858310889496) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 119859250413626) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 118757188075532) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490127) (lf 114362765934666) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p36751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdea08bc521022d44561a09114a23707c488d4b1583e62c5288bc343222d44861b59120a1af077486b50f18b1243c2867c621219d42561ae9094a137158c84d50bb867642ea85fc521217d100e2928402848b07cc122424983e60922123c1f3048d137e29084de87830da41e0505b83ea416a1fec52507f90fee29283fa8803149420042af868a0aba159c34505650ad61a282b488830dac220430586860c1217fc34305fd0bf61a182fc842307c4108420d83e20832109c1f10425092e0f9824a850f07d4143428b83ea0a2a224c36b0891110e1b58442841707c4105439786ce0e5a25ac523096912ce29184b28963148c25842ad868a0ab2158c345056141761a1905c851f07d4147428983ea0a22146c1f5051909360f9824c87330d9c1cc439586ce0e521c8c36707210e4e1b38392888f0dac22344ad8a4612b2257c523095d0d561a0835486af0d041ab435386820d4a82fc5df20bd139e29084e689c7148427144e18a421382272c52109c944260f99108a1bb078c86e508f8a46423a85ac1f5216942761a2909ca2a7219c43286ce81af035c02a820e813b146419d814b211a02740675151827a453e414877b90b21dea8a6c0eb0235452e2a486488f7721643dd514980aa07228a3c155032145160f18358a2871dcc42751418afa1a4289fc5af0b76156a89ec54b0032083a89dc5190e8614aa826c15d209944de3a184f9020240cc8659136a27344e422b84531d3144e6757845f1fad44de0e88309226b052c0bd4fd988ae3f62899c45f08ae3f6a898c0ab039144be39d84f9206644b60e9912b906205ec3c5c7d90f1544a635582fe8a5f1464297437b807a0dea893cfe11d72116c81b51258bba176c2ad51239052215e42c8856a06714640e984f90a55278e819912313ca0af44f1512385920b0c585503385960b041638a2e9fd33b047f48455206528de389871b0de527b651b89ec989b0dac1b28492962b0da42cd855a86030d0c1804a37946e0b1415d8b14946f2ca415f8c4c93db28dc4f682b914894486075844680df004400c806ea23f446488d511d8a4612ea88dc051042144662be85790e5909ee0f7827a888b0dac0758444a22f1aac18050b98e8e42e288ac74906ad444e1b58444a22300ec03a510f856604bc03a430386860c0a886c3430d560c0a885c155032944262cd808b0495441e0f080d4a20b0d040f18352a20743f40f6807d047d44067f0839d1fe943fe1e083ed07c143f63d48762a1f703140638d8ea1f343e487d8be505922fca87dc2bb0586305287cca2b14320af450e50f78e361c4434b50f58686184c30b8304a1e700cc87650f183da020c11f50ef8c96185424750ed8ac20dca3f0c8230fc143ae84481088ee7208c3b950e98ad61bb432450e78dde439623d864a8eeb1f3c3ba50e38a8e152435b50e18a7e150435b50618afe418286fc7490df1437619490db8e920d6286cc7370695435e28c873f082e14b286ac1e506b120162af8804a1a71ea43cb50d1a1921d1439647b1810608f206cc85f0f61034e06c81b301a53fbe05780d09ddf3bbc2b385631fdd3bbe777855f1de1433e07a844885330cf414c50cd804a418c14182b082f3146429681792197209c3c2c8670f09432635386a50ab5431e2c985e4841f07c4107506183e241821adc3410e9a0b441ad50c586820d6a861c1e501b143060a684cca17f1ab421b84e2a17b1f5c416c82f105942ee351814f05c942e62ed872ca16f14841a186b50e5942d631080f5051542ce0f280ce833318442ad86630c99065e0cb81af033142c622f80dd02151a66043854d0a96151c126815900491a5634c87130d2942be41d879aa15b1aa437950ab901621cc3bb50a98d8a16aa853c02901820252852c6c508ba18d2851c23904a9426e0f4909aa14316142d3509f8fba20ee429883aa13b19c409982b08fdf1fbc42f87daa13700c40fe50998026002c03850978fde217c3cb50958aca00dc22f8372a127115c06f810aa123159c0fe508f8ce204cc258508d83a606b4295878d10e62092845c10b21131e743b8c8430ee1421e3f7885f0ec542160b9809aa107049c32c9081828241fe33e907d8efe20bc42e507b890601e283cc4190b5b177c2fe411d867a049432d829b0cfa1ee44398854822f1aa42714079823a003408b407780f2002403b45a98b5a14c42d446018dfa044a2fdc5fb0e2a180283bc5850b5541d62ad85e50c261cb237ec0e701ca072237dc6fb0e221bf282bc1f520ad0ffe29283fe8fcf208c3f347e590be1fba3aac7550fc91ea642f87a8900b1b1c2d5475b8eb620123d9c75b0f6541ce3f88853100541c63af87aa90c316ac3fac7ef10be20e23d2c8610f491d7e3af87f4a0df120483647a390be1e8a836c36506f541ae075846b023541a6415876d90961db2833c1e10325419609681310049418e097812b00490d661a08358a0c30174108505f8a4210641da83fea0bb0c6c0f18358a0b703a4145465180d601b4012464b8ca2150432550598bde3e5a82bc0e90c2e0a2a82ac1b103720652829c1b303760652828c29d05b107ee0f481faa09f07c42a482810425413638c871104820c0a825c0e9004a15541464d8d8bde3efa6c5c05500b20722015c02b1b1600a40168df29b1700ac6cd80311b1500ae015802f006a3632824c1df0695) (ReplayFast.packedGroup 6 0x13a427690d9032946fe41491bd8fd20e928ddc1cf2366175e18685d682db24d40b651b389f61cd429649358b5a1df65b785fd8b8a09620b6cc4113522a640b68271160d05b661e89a9126a14640e785ad145617f4622874906aa0adc1678bf3067a04948d98c410832307c03280a302821ddc3be877b0ec21db441480c902da14a28d9cbf3024a1cfc8d645fd9456073c2d684fb0e6a14b4414877b232e31043a7835500ca0adc16785fd0281465e1358bc8a327052c8c8c6a105cd45962c882468b5b465c60a91911456075c2d68b6e980b15bc83645ada2ca46cc2d681e101aa02ac183832b063e17146228c05187a095411c824d2326166c1ee5191a366107c8b2cc3d232245928dcc74f0bfd46de368884d0fa546be3f5882aa2cb26a461e8935236616b48b283290e9e078c8628c45056e0b3c5158735235d46d6406849c9873139461c51b3988245cc8cbd1970b5946c651582b7059e46be5f98125235b077403291ab8a5e453c0a051a980be46960ff8230a26f1704614c41f0bf517f60928bf28b5b2dbc61e91a9135216b48d28327182a0c8454c85c30e8e301420f85fd0bb628ac12a9137049a30a4045850d07b946a62d683271269469e03680d2a2cf0d2c8b38140a34b16b419391731881468e3eb882d0a5d468605483e88b5b16b45b751638d6a139a2d6d163188216b48bac41f2331278e2df855a8b5b458c54c8c45187a26a42d68935982a099c5e449338cbe1976094849c8b5b310427d873503a60c1c49a89330e9e0c6460285ad0baf1a840a5833b09f61cd40e98519104a209c3e28785109a0b9c172817b02fa1b4436789e300fa161c30480dd0b4e20e43d480d90a7608f413d865d0bae20ca8b1ca99188a30f48b19173982a09a45e4516389f61cd40e99163135207948ba9172a2c713ec39a916321ad467e32e827aa33b1abc0ac8285060921be3bd813c8f171e2c4375175880a03540578409183d45ae0a786a305cd45a689285f8a2cb4594583916922d626a28b2d17522c913360a784cca337093412a51998b8a17ea8bad19722e9464e2749192a32f0c945b75175a2ea30f462287351532074c27d852d22c62dba8cac051041d464e35087350a1630e40a782e70f8e20b48aa5175987a45d48c8c413135145d68ba8c3d03ca45c42038c1ea21f443c2965175880a30f4622873522ea26a40ee8b6f064a2a6427d9172a2eb107c8ba518f839a28aa3bcc779027546360ab84e4a3171a7c2665189876a13928c3c5632136461685785aaa2eb31048ba8b06a30707848b85181877202328bfc411187945f61da917b82c21ad42725179820205ea8bbc723096545d61328bc8a2e7458c2965171815e03528b5d16b160d41e62e09078a2df42f4296516ba2de2c1c8b58c410b8217ea8b7c41f22d631028b6c5d306fe0fa28b4c26d22d145ae1379169982a0c9c5b747798f0a1de28b3c77f0fad45965838c1504c22f222d6c52d080a10442038c41183e17142d65163904e213441287c5060e0c64602814b0d420b9c36891618472167412a515f8eb61f7a8aec423086230e48adc69f099545660888192a23f4554887c6d121ff213441350ed9066209286cc1571871433623e8078a1831d8441250b983c64312858c04d009e0722854d063056142960d68836a123177c20048238d3e208a846c735210b13ec8aa504b8f9220c2824c0f50c420a324f6c009002a046a4f1c6cf0abe1b4243cc36921fd21de1a290cc90eb14648464873868a443a438c1f1223d05e60e981788a571cec2954867805e4212432c55f2149217e2af90a8823b0b0c08e485983ea412a353c6a72171214e4f189ec90970ce486c482f86ba43b23d8c5890f61208e28d90c08fff00d484847d9806e42c20fbc1e903ed08fe0f6823e847b07b411e43b386c20eca296c5190a590a6e19e829a840b07ac102420383d6080a1d7c361075d0a5e19e829683f307a40fc41fd83d207f213ec1ef04f910ae19c904886970ce41a5437386ba0dca1b1c36308550e1e1af838688530d8c214442f86c610ba266c51b09990f9e28f83e68993146c264478f8fb21e3a3e4c7d90f911efe3ec87be8f031f643c041ad905e06b23c4c82f0f111f3e41787fe8eff20bc3bf40078f9e001a3d0c7cf0f411dae3e7876a8f6f1f3c3db475d90461d7240fc823103d1da64118768900f208c4034849909621223fec84b0ff91fae42587ea90132164404480d90b220323f4c8590fd1213643388649027219c409483390e620ca3b0c8730ec120464398810901721cc40547f990e61fe23e2c8730f891ee643987b89087210c426481d908620723e5c8430f951f0642187c09037214c40d47f190a61fc23d7c8530f5d1d9642987648a77217c29d475390be1d4a400c85f10011c3e43b870e906f21e4387483590ea1c3a419c8710e1d14ee419853a8f2b20dc29d4793906a14ea0d6c79303591e463c881ac8f1f1e540d6478d8f1e06b23b0c78d0359001e3b080068ebb1d7400347598eb2001a3abc757000d1d4e3a98006a2af07a42af81fc85d30cec17442e386760b8a172c33b05c90b9e19d82e68997146c265449b8a3a126a24ec51d09390fa628f83e8875b0d841d643b186c20ec21d5c361075510b61b1842ca2ab146429545278a32149a294c5190a5144ee0ef913aa2530d0c894437b86ca)) (q (ReplayFast.packedGroup 6 0x35846bc83cf25eb4b9c69e52f3a1363422978cd0919be158c661802d258e344c978822503f54bc603e879f0ed24bbe05f8094a5db161c2c28d13258e3552975c05123f94ba63b187e5075d4b9e68792bd073a351a972c61522254b8e15d8b4aa5c30d0c96fc25904a2164412652dd85860b245ba52db930a4b665a4826716c14ae61a18345048e4ae412252d79a7a15a4684480f8ffa203a96ad07d027949ae9358af4a5a7153c32452d18012005408c52cf8456499a691c215068a0d0416b8d22a59b0d0c1a28289050e152400a8212a59701f404a52c98a8e084a963c343258b166c045824ca58716241d752c18a3e02a40d652bf8e4206f4233847909c54af61a292bb8afe017410952b98a8e004c10952b780fe4aa295ac49f2567014c1cb52b1810616241d852af80fe0262956c49f09714aae3f08372a5531e7c3b480988c5f1e74421862ea54f185432352a581ea188414745a590761692951c1f725434a3c04a4b7f97260aec5bf529f8686459294ec41f01a94a6e6098267178d4a6630b8288a52f0c246035295926a0262949c07d01314a4600d8118a51f1d943cd4b6f807e2dba946c68b05b14a2e1a082d8a51300ec93e52878c2a1bac327528595162a241858a9aa507127c22252818c1e038c1b1527f807611dc93ec0eb023149ee5138a2509da28b293cc56f08fe0dea5b7c56f16dd49de0fe863324eb210c3ce5273807e41b2938c56f06f549be3048632a4db1854890526ba4d60ae415f8a1ca4d7278415d8af8a4d30d141a082d6a4cf0d14932c0510415424620e9090a4c70cec3508832a4c306cc0dd8190a4bf1ee43e8525d8a920e5421f84b4a4b71d2c2fc461b8c3e186a92cc6a10da1495e01a81f6a4ab06cc1ff51cf8152473a929c7130e4617e28fdc1dd014647ec297525183c20652380c0a3101e202c3fe882507d21c04922524f82c21ad427150ff8e6a43fa926c1d900ca104c8eb524b815602b4012524982961a8417241cf8cde0ad20b3c1cf104a20ac3b0876d02ce0322923c32506b149160ee84130a5d490e0f2924185aa48e291fc1270cb2126a387c5f110921c3a91ecdef044a3c6a91dc4fb166d48e63a690c4a46f371c1128edca46b20a44158857109219f438485f08f7f14bc91687bf106148ce23484b4a46313d42798c98991f104464740f3858603ca917c14509c948b616181250cb60a6a14bc7bb052d48ae0ba81771bfd48a653c8bad09de29fa53cc4ed09f629e2913c1330969276e27689daa44b07640a052238cb219e2079c125242d03be07980ef039148860939216a43f00f403a521d886212b290dc1952216054c12552198016004c03a52178e7646ae0ec91aaa42b0d0c0aa81c8a427055418152118e2217fa907c06523b9476682791d8a2b3143c8ac91f50049323e2038c8ea30302c48c051ed825247b2906c1890df9482e2c882489373104c20389b8a4130cac8e352078c2e1932902c4310961430628c8127218214ba8ffd1ff02b60a1a901c56b0c9148060328140a3ff42d48ff8288a3c347840bd51ff8c3e138a8fec03b00e147ee1f391f98ffa20aa8fbc31f221547d60a8810f032547ce27b81d921fd47c609984b2a1ff455487f86cea3df112424a510f8e6a443a8f6c65f053147ae01d807123d3005408951e7876a47928dad1b50ff54796388871509ca478e0dd83fea3c31e243e351d58f161b3a8c8c1bb09c9463e092813ca31315fc02e8396a2ff02548b9c76b0fc51eae3ae87aa8efb1fc43ab45ad80be07fc11a416d8b5a05b43be4c458d66090c1814c41807642c40124c3da1fe45520b6d17f02d9305635491889793074c08091d5206505b60b68c150b5a2f24134877d8efa31025b7c48b20d92a6607481189353092405580d482db16b454c89a903c205b488381bb0322034c51580f920a613a402f90d506a630f439782b703b247542964a9995322dba61cc7470bfd2a662d691c715312fce29f854f0c992a6654c8c44960f09048c84a999532463c5b785ad0bfa31048b98c3d2366453c4d4816d01a616b40f2916d06a62f2462082b704ca2c1c1678a2b17e6049461c51b1901a20a28cbc813104d26a64d48b6f236231024d4d1971351477e4058c1f904a14ba0b6c16d083e307a8c8c27f004945b63a790d4a2bb05440a986508f67048c090827b0f661d6286cc14b232130e602f8140986305440a98024983f30f460f81d91455307e620917302da30e454c81e1187a1cfc86e8c4521b214b441287f916de05b420d8c1f22ba16b40b681e106b21c4c20d8c1f0ba645b41f48c3106fa477c0cb9055096612d423584c0987345cc0b6841b183e30e48aec0a9179130e60b68c3d0b5a436c62291b316de20943fc841b183e174c8b683e907ce30c41be83a9187a16b486d8c4509f607941ac87110e26477c61c915d179146461869190a2bb204461e8519067e1d8408f84b3096a45742604c39828a053461c51df8b5a0f4c12c51dd824a050286dc1e521b5476e0ab8194a3b30aa414551d78a5e47568a78142a3a71c4c38d86f8926b1dac420416d926a05b28d8c5ad0bf905b661e89a902da16b462082730e7e09c460a8b07236244128e8c6690e59473e2ec83e68c37186c39651cd83c6472e3a78358a393078c88551c78b9a09628e2c59d04b1470e0198098a383014c03850d98b5a) (q (ReplayFast.packedGroup 6 0x338c0038d410c1a071c0db85210a4a0e146b280d1018226cc4d88d7708ce11e46b784c51af90e161c28d4b000e35046c4871f0e2e148c290852507260e4400a854907a20f3c2248d831afa1bcc6b786c5098a32221c2c0071a8218b41b08ce306ca362438f87170a46148429283d1079e360c6be86f30abe16141d786c5190a32243af8947084e0e143c9462d998e0e7c6b2460d88964cca003cd89000e112c5154007800e00e468640079b1215941b987df1086001c303870f0c6505ae0ec873b01c34554052d1230cf9001e0528d890aca0dcc3ef88430fb603643f18109196a148c28b85211ade0dac8678d1d000e33e43928d76800f18243ba856506ba1f6406e86350c6607340a6860d04fa09ec27a84cb061a049440a88170f761f243c7922d000e464a052cd890aca0dcc3ef88430fc61dd43ed80d906ba042465a85230a4203846b7836b219e34740f786090c5a35f46bb872519f21f6406e8633039a05ac13d80a509f618d2052c5230a2e14842928c9d190e04a491f80a5101a1e32392c46b265118b66c487df10861f8c3ba85650c5a1ae439284651aed1c96291852106d6433c68e93290a2a33e40b287d88c5b3624291852106d6433c68e86090c6903866c4856506e61f7c42187db1002181c214842d01be33e40708d7d0e4a31fc316867322391c9638b8725056e1a4488ecd7708fa447263fc1090a4230d409381d90e6a45448aa40e19b1215941b987db1002181c21680df01c200140848429024e1f7c42187e30ed632d438b85170e4a14842929323192631fc6bb81d9223a19cc348862d056e13ec09e93470eed4c8e6c4842309d20db4246856506e6181c3ef88430a464c8c31953478ec2338c0518092a68b1fbc4174a2b88be114c5158cf8a687148c2928ab2a67f1524145533b88ea4ca299cc46706f54cb6290852524f7022c2cd83c094ab1bbc28a410d8c2e0a32084c10d1aee4ccc23e8cf908f636242328d6f01be11e46a080370896425408487e2947f148c25c4a2ba65235ba213c5230a42109c3048d6f219e3472053c3cf1a81029605280a70ea5289642b867c909f13b451f410d9afa2954686933b02191c3e29186732671043693d8a25065205945158cf9006a1ae46be932d196a1c7c38b8d890de6159c22e8a27021a28743b98743109e1c3c32c8636944b35f42908a27144a13bc4e84a2b94564cfc6be89cd268613bc50053438a4227fa515ca2b24f64cfc68680790e3e1c5c9a185cd0de54d0e193844b0dda19042458d8305be35042b1821525d94d0615a82d8a67f49ec19589f2a67b00fc2408118a4f71c7c38b933b0ded450e2418d769a4b450c31a4a2ba6761c7c38b927b0dee1bcc39286911b1234946be8cb5145619d4513873b0e1f167428b85210a4a289450f84ef13a20c8c2e08a1b14521a8c2e9840d0e1d49ee6be8a558a4249ea4eac9d514aa293427d8a5094ab13bc27a8a54a67735f42918521144e289427684eb145a28843209339897e35da99bc5c108414cd68628c6ca667148c25c8d768ecb17042fc47578eca1d5a998c19d0a5d4cbe2e285f8a65b148c511532b80a201d2101c25b04054ca62918521264f03ac221532586d6433a991c673097d2ace0298392955b2acc2768aaca6431614967c561259d183630686a104f9276e0f8822e8a57146427b862b0a56448c33c49d593aa276c4eb531f88e60dea98ec74b0d2d4c6e0668420a633012c10153178a7210b2845d08b2135219642f883d1086181c43248078e3a137a3dac8070f694c563d0909aa6271aa426f53118492151c107530f80fe0252986c4c126121d2c396530b82ae139a984c4c10cca12e2983c2eb05190ebe03f8585075d4c1614e828a82131dd40845303a1d6426a980c08901160c0a97fc671244d218603f858510c20eba6c8c031005a36423d2c24102ba0bf23ccc7a50f314bf601c856906e54bee2b3860903f609ec06c8796a5f3085c0fd50e78d16439a97bc5690f2b00e43ca52c1a58220da97ac6eb250f15ac3274d6b96be2d841848a728f2b35ac0fe41eb8ad64a1a040c843107901263db8794800f07ac0408049000d4bce2a78646a5e31e8c10152ed80724aaa973c21719854b3e1b9909f0b4d4b363cf87e121294aae6b581faa14f114c3194d6ba5561e7a6b0c07f098a0ec26a3c1f91a1f42bc2d34cc39ac235fc9768d090ac6343c6619267042a07e43cd883b0b561ae41a28051042615cc0f492bd1a8e0d7c3cb853b0a9214f496787190e4e4b3468c86090c1e36146b586490c9e11a434b4d619ac234240188cde9ac3343c6619267042a34240fb8cdf214e344c03e8d0900621e5c3cf87e50ed21f8404a8099018a35841e883c707a64b5c69e8d551af20dcc2c484f30761429e687834519860144109854724ce085468483432572093c1268d2d00f6337c01881f70f3e1da404a8099018a348e0bb8d6107a635e2661ccc3214e35fc9738cdf214e35fc6618d230b064bc468985891aaa0f2c97a52f19a1200b41a1824d00f6089405f92a103f54b9e68792bd1a8e4b5c1e8839f1ac1348e8538d7f19be3424661802d25ce07ec1138d22a5cf343c95e8d470f2e1f949738d3d07a20f2c6b08d5507ca01fc1d750a799be3424661802d0ac64bb49788d5500fe4bcc3cb879f0f361f943b4883b0762026485385ab09ea) (ReplayFast.packedGroup 6 0x49462853d18cb614aa6e8c37f1ba14f3e0b0815706694f3602d84a7072d4f2e176828ca793304c61d8a29277630729e3c503086212329e1d3c31d554f1674e8d651d894f0e2f78ec2a783111c25a53bfa4320922852c65b024a42929dec68b0ae14ee60ef93b8a777075c9dcc40723454ede028804f05694ed670780bf1b4d4ea639d8ed183b214ba767cecf1da2368a4c1d3a904ca09c44c153b393e209944ee53b1824a46aa9d7cacb275b09945a4509fa13e20ba9d5c25b15914ea64b9826b15910fc61f885e4a74f3c6c2f78f00a37b14fc29e85e49de746f43fd4dab9b563ba41ce8ef2a4bf48b492f834a9da30e7476853a5857a27d28d7d1af0a5d4dae39c936aa7470bc412553a180d22b3a9cfc73b26f94e760eb91a2a737077c9be539983a64df29cbd1510a5d4e561bf849ca727077c8d1539182da4e3e5b082c913e54e360e080cea71702bc2f250bda27642f421551a38e86468c215538983ca43129c3cdc9017e38ba876c6a321d94e165a4826b13094e0e5158b66a70314343794989a70209ac1348988a7032d3c1398982a6ff03bc224537d814a14ba9bdc769261d4de623d84c0a6ef1a2c2605375813614ba9b9c65b0cf9026e41480978cb62892000c09b0002025a9b8c40f17354dbe5b0826f15954db6891852e836f06dc33e536b8cb617c433e884790ae211a9b4c82b109217c29b3cc1302da0b24514536584ce2d5a9b1c1af0376033a9b0c0ed051545165b88b5f06160c345b0914514e54d7e0f08190a6bb014c1ca535b87e244729acc03326414d5e085800501314d560f080ce947f037451f5353802609229a8c2ff0602021c12440a788ae029a6a3c5631a8d422e018908aa60700c498151d783b2475a908c71d242143060ec90c090f3164c43c48778aaa21da933c41f01a514ae398852a8e03102c38051fb881e47ea8ecc05923b147ce39a91f2a41f075490751ad882646b28b8c41f22e121c69338870a65b4cb443f4d4b81e2352a454c1d311514d3e01881faa69b00d40fd534b80660dca9a4c56120ed48c6277923083d711bc0f553478e9e4312867c12f219d34763388d1c98ff106c63f531f8ade4c7a6c8c0391b2149261869248a50711ac94151b383a646ca60ac509182943ce1ae90f28f6307b43d847ff83d21ffa215c743085549b623b926ca12302bc848533b9e8e096c7975333835e06ec06a532d84c622fa994c1f503e60cbc19b815506091e562b4845b0f294c8e91b82231b5d4c5e03e858704794c1e01d8118a3e319c48f852f583d21d4c3cb81f6a48f078c923525d8a0e497214cc65b053149d629691f907d14976218815709c548fe01e8070a44f01a415f9224a4471c8c38e86232249477e02d8392a32706e40d88192a2e70054096925c936f26dc8b9840b082a322a8b9c9b7136a10244e251438b260f024dbc4130822101c4db511d8aee0e52869c0570391433e10382b29f933f2406380c51b293f266ee80bf1c95362608c81929adf078405681c89acb116422f8ebe9ab335946ac8dce9acb35bc6b24d839e020e7c77a4d659aca3f4a6b7c3a11add35f67fe839b204d35de4c28b63081e2daa6b7c39d1fe535961cf8fc89ab337841cd8dd09a9706fc0de8d418c360a32692c525015e072268ed227026611a425948a989de4552453c8a71152156a68ac81b100534365458c0b0202287267cc32721b5338e2f0855a8c5b0ebc2c283e30c5a169a663c7150e3a1bca65ac7450d1d32a620d8c89815e32160f280d498ff07847f7435783c60d5a55ac1d302f52ab60e9817c95531cec9114a3f8c1209ea515c73b03b2477c91f49bf8c2a11224d9c05100e126c630b864892db2ab4557496b898a4c5c6b0494783d21ffc86987b08fcf1f9c3cf48b7983a21962038c3a902f2cfc2038b2e902b49d40fd47d98c820cda3e4c18f00f11d7e3af8ac48237006c08d47938fc61dac965475f995213bc657475981d2044a392c0e304f91c7e1b9917301311c5e0b286b90a291c3e30b848925e918b62f384208c1b00ec115932a8a4300fc213c56d20d9071e2c885ce8213185c060c0e90519001e99980070c1a14840848d411a1a15a467180332666112c0e380c106e5071e9998427000d03063168d7d19f204246a08ce300661f8c3b581c70132345403f80c08c5b4ccc8a180068c1b450c67c452199c64ccc00381731afa109e23d8d76870b185c98341c799c604246a0803302e64a4a0dbc85710690426999800708fe35da060d32d1ab1029e3038d252125001e0038d411b12029c6bb93431a96338c29181b7037e148429284b908f2119c2408d7d1ade33e40c98173018235642628aa906fe2ad2060c5230972120467c84671ade11e46be932d079634546c1858710c9029e0038d41014e35646bb8a3f198e1c5c6be8ce3038e06dc0df8525090233e40c981730786359406880c112d6101c4b740a799c6331c01480071a8218346c48109036e06fc290836100fe0e140538d7d1aee28fc23384811ade33e40c98607098a037c0b988b7085a01843ad8758814f001c0534385870a331c67180071a8218340e381b71aca0344060862d084e35f4387871788f235da387c7290e2e26f420683d50bee26fa213c4e9098a109c6b7462d8a42101c4e144279afa338c0db81bf267633e40c9817312da119c6bb4385998e)))) (q (q (ReplayFast.packedGroup 6 0x13a4a738cc70c4a19e442e8855035a1ee412f829a813729cc5b881d90e7213ec5ae809b22a953b6a768ba519c629faa76c52b16c953ae1348b50a9d307c40fa82aea9cf1744a735123a24619ea9fac1cd22aa20a4413877b0f0a04f69fa813ca9cf1674a1751e1a4920c340a591e0a92b4e1438a93af2066508a895c26914e12d4e5a98269171540ce167938899c70764a37915109f240cc0d0912a983f178c671470183aa525237fc12701460dfc38083e9093a1fe437f8c1ea9bb1c8ca6e54e589f2040429494e3a29e04eaa6fc13329be4bfa405c80b2881538647388e50ab5537e31082b4a9bb12dca6e5421a8422d82a6ec43329b712c4256813107294b761b5836709592dfe96e8b7e91f707d41b586210ab523e63df85ad8b5a03ca44bc8971132156a475c8eb11da156a478c8f911f6156a477c8ef11e2156a24dc2bd26e504a632f81290e3a1c8c40687bb0935536632c81d926f945460ec810122a240ca0a7c6a3029e132aa6bcef5073a3bb2405c6591016535642a867ca9a710cc26054d18816028c8da54cf844a3c42a64d4c91e215336a3889f2a9974194259449b893647b421182790c45532610b8f30a6471854326467fa1ba01e233dc67f0dfe19ea440c6ef0c9521fe440887f0ab548de9918229246d52e6a5c840704c22e22a63c5bd1851531628484e4a733196c39d9398a8cf519c29454458966511425654c3810a0922a60cb5b15be09845ca54bf9766101c5ce54bd89ce52ee0dc84b4a9732d442038b54a44f049491350aba1564892a5bc101150152d60ec8125290952ce3c28ab4a96302a48dac12923691e2e3c5817aa95f049c8b34c3d987a49629cec2c9273946d61bf865f2369526625f9499098152b61248085019d52ae5aa8261171d52a609294a2a94f085c6db54a5824e528e39a91aaa9430c3c9f3549f88ce12d2a3dc30f14f535f66be8feca7c318ac5b2537583a64dd28f9d47b27c247cc2fd549d880e2d8aa4dc40715a147ce8f9841f27c1526621892fea92f3c0410b8f2e81af465406b53f3843e089476351f3a7e62612295c1d90a5618ac38291f2a7e74fcc96c549580ca513a3abc75701314b5696a8678a9270bac12353f3a7e62612a48c1d9290220a442b873b056e0b3c9b98996a91f196c931548d856e08daa40c73b0a5d4fce9f093f3080a16f42fd53f393e62dac032947927c21c549f981e3218a49041679425a84a05b29f9c5df27e605b42de948ca7e729cc29e87150e46517416a92410d2e52043128643036212e45b8823716ca51c48d984fb26ba4fcc414548d96c6019438a85d10e4619cc39d80f3248a47ec5ae882907520b3c867880d218a4474a2081b116ce522e8f884b509824fb423383dea913006c00a80b4a90f14142725485a2a214a2a41c0bf1791520631f945ca8ff04cc15a4143880e050aa3ec2251ce151ee2de93e0a8f326145658263169151de5088a0b28eb10449b55473952e0404613547194e651be0808b64a35346a4079546d80be08c2896d12d0a592c3e0928127161d51ae1688690a8d32dac3df8b5ca8cf432c55654659876518e0798bf0a8c305b490b8c3a908f17c4423867ea8bf014c1fe545d8e2a1c8c16a8690a8b70e6c776542f882250baa2cc1250e7248943bf885d26e5515e0929428a8871044a2154558e6a13dc8aa51b5a36a0fa2a29c125285951460f08d24a89f049ca20944da1560502a25c4fb061e42f2a24c40d2885511e07c8494a88b04b4223544383b250ba6c4c01b02a63622a20c12727f105e60d081788533049414c543f84f20a62a1ecf01044a37828b7c74322de10aaa1dc73b0f7d4fe61bf936f8cb212723dfc1d90f7d4d9639f852ea20344046f349899312263c9b28b9096af4fe49b78b9104c22d5aa1cc9f913e209a450152ab898200e422592aaa86f1bf409a54358812319aa19d1ab024a2f92a18c65b058619f2a17c73f26d214baa16c74323554f869f08b6ca83f03c40e453e1a83e4f82a15c12516b950a639f841123554f86a078b6103ca503c29f853d0bca106c9f05427824a1cfc8d5542581e62d729f0d3e1281d508ea0f8b60a8430aec5ae541f84d22d22a0ec4c1086212faa0dc26916a950665a782c913e1505e12d87b0a82b05840ac8446a8271cec0a0907d0cf1504609982b2a81f4e145b6540d8ef6483aa05c47d0f91502639c811ca80f00e40fd49b3807a26ca978d2f10f2d50169839403802a01c27fdcdef1fd60e747fd5401882210544c645a58b4a1e6a9ffc1dd0a5e41a683480c8a63315d498c53fd85160c024c5c4150812262a9e5c0f12795204e0e8830f10951f4e40987d2a7f74bdc1d353f9a6de2b6a9fbc40d15b14a3e0188ff72595425e01880011fef4a3c0fd419d9bd23f8c1ce8ff68303425c1d8417f82fe066c0c041438e76475a09fc143033a04fa9fac1a102f54fce40484b50846118a9f8c45f25ed260e4c18adb131e098c5ab53ef983a269c2078c3aa7db130425f846509694fae0ac8650a7d3087476353e78e7a459a9f2c16d12c20b0c4cb53e382da2fc41618a28a0b341647bf53e18a7e14f49c5d38b01a9459e0eb9166a7bf412415a53dd809e12d29edc5090de54f660b08304a7af01741074c6998d2101c639507f8cb641fc907525f8e7a075c92f53d5948642f452953d3982642f461d4c51824e) (ReplayFast.packedGroup 6 0x4dd4545442ba17a10ac27487d5198e215c4d454218c8a331a9d7cbcb234230829d5c54b275d44ee395871d0e521c5489d5395995a4e4c63c4c759ff20e747f34bdd995a31d41348bdca71f30ec9c0c26917894cc632c837f07d21fec3fc880d104a4cc49ca53538012002c05a497b92fe101c4bd52d981e20bb414352d580ae0e52919c595049147ce04381c8a2774464109512f8042155c22350ed891e125c30a8648a177123407581129e9b48cc25f4b8b826623ec15a4b7988fe0f825bbc50309bd26a6312867a927306c47a6484b8592212a479d09d209212d2477c4f9290922a628c90ed115123ae277814d10e92386281924e916b0b0c5dc48a3809e04d244bc10115f921fea3484b4906b101c60e46ff824a50fa35fc6150c7a1304a6d4129820244ba06bc8a3058624e2052d4810cb2029204dcb6b23e6026c96c887f0bba177c2ed87150ba21c8c06b86970d2212dc31d864111e6225c47588e129d6076439a8f3281af174496c85dd0bbe2e2c04d887f23e61bfc15b82d301ae537431d89a90e86077c45a8f150e86077c19c85190ba22d9c32f8129106a1f54414842b227614bc35f94be916b2ddc5a58f3316f121fe5b591f301364b645c5887f13e6176c2ef85dd11de1c8c38a8697097223c437f9421116923c639190cf213a04cc88e88fb096923be4f986ff056e0b4c45acb610bbe5274a15942d00be499a43fd1f301364b645c592db0dff17742ef85db0e2a1744391924324820b54a2e81cb0d2e22d431d84b7112e21fc47888eb25aa1bfc47948b585aa1c541aa83070e461a5c4ed924103c606c40d7945d248612e485d88ef116a23c285dc7230c72185419a84b521ea4d4c1ca48b5912e21fc2ad90bb11692e2e5c58b6aa5ab101c4754b8ba8f21c545c59389236b2d24565826116c12e2ea3c92d90bba2e2c10685df1596107ca4e949697174b642ef809b05a22e2c96c85dd236a2b2ca4b9195287946d620f92d891eb1bb432748f391ea23cc89248e191c6238489251458a1a12e2799c40706fe3ccc29750bb89f204040ea8065082614a4a728827034252ca4d4cb89080e26a2799d1f92341338e00b8394971752e4a4d4a258152101c8da49a9969e2e245c694b116e924060f8822c91ff15242a785e4909719640eb873d061e212c51287d4827b04040eb830f09fa212c3ea87d70ef61e2409e45ad824a196c96a409b93e605b42d6809b226e4b6247bc36b06ce4bfc47a429b82961d8206bc5dd0bb6538204dcb6b01ae4e3c2d68b8b03c2240414d80d701360b645b688ff16c21c7438a89a9065e451485e84e909da23dc4728ce29353026c5b68b610bb6078438e81551e664e7485e840509d213b44d49213265223dc6714f33860e2d241818b5d04c226a4565840511f1338e0f08f32920316b45c581e10536026c5b690bb11ff23fc4808ce2a177026c2d680d705362e2c5b681e123e61c7438a872316c242ec1979145273a42f420284e909da23dc8fa81e103e24e0285dc5db03c21c740aa90bb060e4ca49ce90bd080a13a427689a911ee0c1414091249f1f0ac4157812f041d3cce9ce840523e92e2e06b852b96e22d84a258a728537035c2958b7f05b2192c14d8b8a972f0574124452b8136035c5b685df23e61c549c78f3316e214ac18390bb22892e2e2608f8e8a5714ac5c593b9172d3cce14d864b00f251c42608ebc9e2b1c7438a8f3281af27cc06b816c99c7107c8fa40d796d6026c5b680d70bbe527206bc5ad01ae1c549c482b703b2520441488570e764dcc5ae40d78e2a16b40f28359013647cc391903329a610145b685db0bba26a406b8ce31e2a4e0447391f58a1e034c06a933323ea064c01d924aa70310140fa82b51e9b070406a4f158bba176c38e871529c23c5419a863d1e6717049c04f158e3a1c8c1409459056923de1b5836909be23da671c5ad03ca534c2028715206647cc04d8b6d0bba035c2ed89a927120d641838ce321ba192ca3784bb05363d3478a8f33042e4eaaa37c5dd0bb61c8c09982b511f613042584ce38e461c5438e91f30bb61774539873b056e0594a378ce329da4fd447784e909de2e7c2e086f3240e1854a7382b4a9a71c542d693890e76076415b91f30ba21c8ca4088250ff24b642ed85df0bba2d8c5a494e129b24684a698b66a9d723fc480855aa9a70df409992ff28d3534c25952d981362db22d6c9850b5a4b6285dc5db0e3a0554909830103e6092414094ea8b5b05b45b589f3130a53c4a3c809b0e2a0d5486281cb16da177c0d881af23e616b42ee85df0bb60c1c39182b104f223eca7a873b0e3a17445b18d7716be47eca4083a9104a139c3e290bb16d123e639d88f88b5b1cec6bb8b5d0b5a51a2a7ac28129c153ce21984b0a9e327cca3c82b70e760b3c5ae8985024a46b2a77c1af06b153ae00f9124a9cf06e408b409b813627caa4ad4eb17114ebe2a885e4a70b0e5497f409b8136508a8a7d14f22a9026e04d938524864ebaa2cc1b906094f860f0905d815e106c06a409b8136508a070c1d90cb61ce427d80e085374f845b8409ba92a026c0b68b6b0e721c5482e90dd0ba214640ec84110a5e20945ae8b71291e2d7a04dc16d292a026c5b5409d8b16173a04dc7390e2a4e140f2835927120adc28c81d914e6026c18e8b5d16922d7c19e81250cb651640a5805f013a)) (q (ReplayFast.packedGroup 6 0x274ca17936714861af44ec425f82de0b8c41a825f13b2295c51a8a531496256632d873b03a6101c9be48358e2a1e3615b938921f1097e638816f05c61f44035913b0856167404d87150ba2097c86a824f02da51dc3c6933a8fa310442048a488f1b101462d42e382de0b8c51446bda896173452c42e382de10ac2ce87150ba20b8c9c4908314210b8e0b7842b0b3a174415b8ca904bf284450a9475141505be638842b0b16017c04d8715215205bc923936704be0b8c4ed86bd29ea1e340f0806d00d61cac3948723056246bc0578d25242a2f740a9887705191af60f0805f0e5632b44ad8c7922ba1d0c960937485c7097c63890a90e2a026c0b7924726ce017c17194f50d7a1e369608c4a8d7b08ac38a924700da01ac4d48251060e4f849e442e384561c5492381e100da01ac02f872b12b232b44ad8c7922ba1d0c96089a91a4a094464783072729097e6388715013605bc923806b05b254020b7cc712152017c395871502da05bc0f2938920660adc61d873b2582518c20293331a4a20d20b7c42b0136173463890a926ce05b4215806b00be026c2e8872329c205bc60993e729a6312c08f81a1273a1014a1585cb2792097c551950284bf304ca7c87d10f8a07d413c8c1f05020cc4128823905c6300a0b7d4f5153e04940b78c73157e5284657416f824a196c19e851903b24894a0987770ef61ee44198829245a455435e8c7b158a2f849f3825f02de1e3261ec4fb18794dd669291aea1531c54854938926ea10aa854c42b01360adc9dc90a8935307cc0f0872b0e460ad44d48155160e34949d553b98e2a491c9bacc4b0b3a1744a2152c1823e24e420291aaa15310ac2ce8c7100be1c542e8816d215240cca21873922632fbc54a865b024a073484050a98b3a312c841c9d3285d2f76395872901da507a215cc7101361c5421590d503ca40cc18c8255135224e42028bdd14521c549c482b70136491c0b68c5b8e72289c4e8937514312f760f2809b0e2a435418c8255135224e4202811f27120adc02f946101361c5486a831904aa07944d48939080a047c9c482b719f2491c02f85d102da1ce490b8ca90eff2a545e28c3f18362fbc9608c00885752fc638809b085607843bf93e118b51dfe638877f26ce017c08f8939080a54245ee942d18f11dfe04d842b03c2516463885d10efe51c48ae9083297e43e409994cb03c205b439c8c4b177a30340ec8f3320ba3022841c72b1a4a316a3bfd4bf210631c404d842b03c2316c638877f00be047c49c84052a111dfe841809b08560784638806d00be2f74647873f2356047c3bf5083a7c210aa62dc06d0eff095412c877f1351293e120808c93531cac39494dd10ba44c2454c15d27d51dfe9d594590e4609542ca824105d646bc11582d920c60ad2382c741069510ae04d945918e2017c391816d08564d9c382877f1152284452189d927aa274c8d193b909de10145258a4f26663052454cc130e3a1c54a6994f90faa1dec09f947318964e7485e840509d250aca1086f30c7a307c9e4477f8efe026a382d36729c2304c3828c5b14211c16609805f27ce047c0928a9f04aa096419882eb18d910aea5f8c710856532c87c9471056e05b439c809b18962a2c20889d30a5e20943e289a904b20c1c1908bf7029604a4605825515162fdc0a5871d0ba208e4962885d05ce1c14a4388a89353026ca2c806d0e460964198825504820bac854477f860e0962215d4bf18e205b404d950b2a1a0c1c190877f1272095411c94dd015603540e58c4b0e721c8c215841100be14bc8d589a9104a06843e28bf705c609e4636c2b1154708ac15a477f80be1cac3948405019603343bf81c904aa217604394dc8eff1ce408f921727ce2a8c0e69083028231b43bf813310ba4dcc624550d84b2026aa85cc7102da026ca2c805f2a1650ac9998c4b1272095412c83070662090417586510e72543420891d7235603e4686812701ee10d4606550d88224e72a85cc7102da017c04d840501960334395872904aa096419882f10392047ca84d21718954b060e6833f02961a8432d851f258146be2f28579045d0e968d783a4aa0f17bc821550583b2504aa81c7230562540689d822ea9ff15342a985e4a9f31cf41a5542b86ce53e2454cbf7181e2a2c19d88a8908f1ce44234c71a856034c2f9858b18e1316e4ec944b14b1315e14e823097bf09a45ef4c4ba71e304254fcc4b18b62a7ca258c56a9fb37842f78deea9f7185c14554f986d24eaca7bc0af07f953d639d873d18e5532ea65816ca9e3016489d54ed886a12c21cfd0191bce0e7c7fa54eba03217bc81e49d383be074c0ec89d2a9cf1cac3948600a9c32a5c609830f188553762ca824c97ff05340a58bfea9b704e4753538d83624e3250aca1514ad536689d8230941728bc1348a0a942b29141348a14a97f52fc50e54d383a2075c4ec8269139d26a64d48c10a9970b24a5fca29297309a4504487f8e4621faa15d2670136034c12a859518e3106ca154a1194a62844520487f896a21fc1b58c1e954f2a9c2778c70942309a450854b3a19e21daa4dd2dd299551c648d816d0592227aa37c25504b20c7c126546994820734551545d981246845de4f4d898212fc391887f1e9a12d42338571224951660f98254a85750ac2f2543f84ae0c04126542b8af208c24d4c73b17ca) (q (ReplayFast.packedGroup 6 0xcfc0d64299817a076c37f87bb187e177c9dc816d03aa026c60d851f0e621c542e88723178a0cfc14c82cf06aa43141838319036206b660082b102961a8413c904905ca1f1c3e781ad07d2049c1be92ff18590a665e2833f0a3e1c7438a85d117de04943bf831906b206bc1808279216a0a643de87cf035a0f9c0a683a909ce30d23ddd3ab0dff076c05e809b0dfe1f5c51684130bbe179c3dd89d090eb0c6412c47bba36620a43dd84fb0e6a077438a871d0ba21c8c50f889b113a175c051927514360df418c835506b20adc16781af036228641808279216a47b425a8a228faf05bc4b046ff83b61f5c0b688750826026c05e85df0dfe0764a4088250ff21cec28c85d115022a3405083e906fa23cc54382c311d523ce38a85d10e460b3c1aa90c5063206c454482b124c6412432c92ff152123ae0ec94811052215c39d9373150d1bfe0ec9481104a1fe43e2873b0e2a026c05e85df0bce1c742e887230dfe0adc1618355218a0c640d781b123760cfc050937523f60fa41d4836106fa23ac47982b091d7242c2eb8be28dff0764a4088250ff21f1439d8715013602f42f3871d0ba21c8c37f80a323f60fa41d4837d11d60b3c1aa90c5063206bc0d891bb05620cfc479c2792092492497f84e717fa2ffc86048eb8e76076439188eb121a2444032944f235a2fac08f89b9096523aea0688288dff20a43dd87150bbe179c38e891d123e175c5fc831906aa0d6416781af17ce1bfc18048758fae104c54d816d0fae026c0ed80bd03b2520441287f90e761c542ef85d10e464ebc6108bcb06fa028c19f8875056e0b0c1aa90c517ea0c640d88c070562052c82490c125fe30ca43ac5df18420764a4088290ef61cec0ec87150e46483c032944f235a0b3c619811f06aa427425a831920911f5e0ed816f02da26ac4b380bd013605bc2ef8993133a101c05481d909f61744638837d0e76076438a85d10e4652447998355218a23e44d08319036223cc4cb440fa0924bfa0edc16f017a177c43a89af02de02f42ef887502da23ac50b81db1439012e025820483b7420c13381db139e283c3eb840f105a46ca475c16f017a177c43a816d26622a2c2e8816f017a177c04d887502da274c9988c1709f61cec48d8bbd01423024207927506fa23ac48b85df0ba239b48f88133137317147a649718e7627140b8924c91d70b6447c8be490eb26946ee89d312c2266c5ee874306961f5c416887511d603844b348eba77626ea43ac971139226e48d940bd8e2a026c05e9247191d1efe07c924c8f730cac38e87150a2646a205ec16f01361c5439180bd191e0b3c1aa90c506320c9c0e581b1056209e43df87b9150209ac54b47b982da1ee46218c3b180624ac49785d701c11ee61358bcb158a1ee45dd47bf92ce05b44cc89ab134a1ee6924904b01c10a6e27e917881c31cc484240bd82de026c05e8c8f06320c9c14d816d215203845f8826b177103860708125067a2a5c5e38c03188602840a58731187613ec43a40e185862b1420b80e0853725844cb89a702da4f944b387391356264c4cc829b10aa4dca14dc7b90f8a48b412d90d8822b00ec073811481c30774a4088250a3245445f88a97178e300c19e812501420a6a05ec0e1158a038494d82b726fa1c541ac81cb02da05bc38e87bf2152105c05e80c70e7623aa3dfd0a925360adc3df40e182de269404d929b056e4df40b6816f01c2258250bca1704ce291a380cc090e0230324d7c9af18210b8e39e82e2a773028c0508bd2a75705bc4d2539b8bde411a9cacac513492f5e1358bd6a6fb0b6494d496983ae07344b45375923e24742eb8bf8a41f2fd49078a2ca663420c998533b97ca523c5fb51bb9502241c48191bb17752a862768aa0a663099c540944b1795468e0ee826723462eec1858bcaa583077c297522f83be468c4d5830b1331437e19390de91d714645e38bf127de2a5c19f8125179205044758c270eee30dc3b08503076a48ba3dfd1510f7e2fc28a8c1dd290220a442b873b04d64dcc5dc40e18e2a491c39d871d12ce265c4d3812522a203844cf91af135517262e4855aa53708dc117805122751b3642686cca353173437c47bf8e7646a43df51498e561ca4a7891490425437e2e690dea35f0c9c2e6850d21bd41a6834852ca15328241358a28814b1cec05250838592099c504503381ea111a736cc11177a3034604873b03ba3cca6ffc0a9080e1cec9984ddd82da266c1648960991f2a7c0b78a5698f34b5425a46bb90661aec33b4c718e6a49d262dc73d27352f764d5830f12cd076e13381db29f2273c1878a16958b2f141358c3a954713a485e4a5794ae264a54fd29b14b309cc1358bbc94af269c134899a938b1cec0328413235a069c9ff494784b6251a4cac99514b209cc52b4995932a271252ccc7304ce2f6a52bc26b17a126be1338bc4932b265413489ae949703ac2464a358a1a193250acddd29b63dea505c41313b3102c60d49a9880e26724adc9a7082630ea392c6090e4920d6395872904aa08dc11882d9054620d40e44943832a11f40c8493d8e3a1c8ca5e483585e22172215c14b28cd0af606b82bd114105be0b7809b0b8a10aa35ece6d006237fa215cc2902dd0b8e3988c7684bf250c15d893c82df026c38a816f04be491ca5f425f82de10ac2ce809b0e2a174412f90331422) (ReplayFast.packedGroup 6 0x11c489053e58a3614649f253eb8a3614743038428998b157429e851b0a3a34fc1d0839b198a35d46a492b3093e35b4229860708521d6c3ef83730066338268ac51b0a3a181c22793eb1a2a10a29f5c51b0a321b1422784fea2bf146c28e84530c0e457c41753e58d8a13fa8afd15f08514f7e28f851b0b0a0eaa9eec07f07594f5e0b9850090330eb43f28818a7ab03ac01253c98c1e09ea894c51322514eee3a48354a5f315a497c51b18ce618ac325903e893b4d948d8849ca7731cfc296516f83be45ba9d7c6390c7e307a9d5c3450cce1cb24f1c5b313c54dbe02e936ea74b19943484d8b9b16084a9bed4d71b5d4dd64bb806513c14dbe2bf8394a6db01a40338960a6d319b4259533b8c360a2293bc56724ed1876315816c8c33187430c872ca66319a4396861d09693b9e2278ee69e13114c78452f38c26184439652c38d560c12951c5c30bf5172633186610ab516de2db85c8a27f1d2c89f86610c721a4294dc665096e1a3a93ad30f210e0eba917c12726dd48b63a69388a4030754900520f80d250a28f6c7450de54766194916ca37718e465a51a98cca12ca8d1c58f078146862bd872c953f0f7421383d894af2a7c52b497584e609a44ba5179842e088c78f49bf892e26fc2475089806a07ec84481049fb73f9c2288fdaa2e715ac97985ce99c7153467151518a7a151c2e751338ba6534202bc391072e015c1ff51298656173437d50c7864a4352860c71d0e2217e2854c50d0df5421609991f1211e3ac49ef4e6b8e9617fa59bc2251e99297652e8a6b04d2298a598c3671cd528ce16282b914652c665318b2b061a2c624e7c9cf166e13b459850838e7e1cd463d4a67994632bc27a8abe939f13e453349c9939e2722594cf7f1ece0e6c7b64af195e209a4594504b81da47625e8c59517a12a362b48a8c85c71cec171496983aa25a2819c66929e53ff633894de9f0f17648d04f618cd245ca7a6c563269d3c5633894109d6315fc9eb47b3824a1eca74dc05327b939d649c82b29cdb12d425f4e6b8aee156a722c1d929c538ee006801500e92e2e5c5908e991f021c17b80f102c531c6007801700e931a6029911c989344241ec4bfda85250b45934be797ce2fe65fc8bfc98670e6c7d04c218aee0fd49ae4c0780a2285a3eec4ff10361f725cbcb9715b52ffe22b8e3a97fb40d422a8ec497f3114c22f8eb297cf3a748998fec940b2f9c5028e7497cf114c22f8e6a812705cc0858005012527964f28bc916412f66130826f17b12f6e2bc820c9483312415f8a40939f273c130826f17b527264e48b24962727ac4f2826913bd2c2e5858ae304d22c4a5eec73f26d214b25e8c5790bc92efe5668ad913ba03cc56e48ef83a604044774b97a7ee2b421f8c57707e12e460ec948490bb21745c74b87959e4e4c56c4b85902e10242088b2c96ff0e747fe4b3581064b0a12fc25f1721299e2758a6695d34fcca538dae95532ba45908269166908862b28f1c843739f474584531d05086610d8daf1b8e08646db421b843608841138ec684373b7410d8f1e951b158478d4a898ac615a47f54a178af2083a507ca0f08be11547c34a0f9ed6115c7b04a0588aa3c324ecc6070c69275e7738e6708ae3bc24e9c2651419273e639826517a1272659f826915d926ee97f84be934326846f049b99d3a0e846d049a19e02086c797499d8ac63c424b8c3f5218d247e3109032913701f495147cf8f9e226a48ecb7f13f110ae0e9842a921b47e48e7490b96fe4e9450248f3898223c6a4f84be8b5b0b0c2d6489b93a651a212fc89b14f9035e06b825e91d73ac42298e9a857b31a4208943481af0af416480d691630e74722485d90ba29ea44ec3b507f9226e1848b8690bb0c245c24835a2522e5c88b47d788fa13023e7c9d303ae07444eb47bd898210d425f47b981ea124a3c5c78b0da11ca68d9904b21b1097e12f88b08e0315ac4d846bf8e764db455443e9873a38f20d6c72b0e521654126885d010a07220b7c5050de502f604d80bd0b8a026c0d687b9013606b438a924702de1afc0b7809b035a1c5492389af02de104c0b6816f03aa520441287f90e7614643de809b017a06b4a2c8715248e177c2e887230e020fa460b8e6d26765174099837d1e9a12ca3dec16f013606b438a9247135e05bc209816d02de0fa43de416f82de1c5404d81ad248e266c0b789a502de02f42ef89a902de1c5404d81ad248e37741f4922e8f7b0b248d147bb863e09621f4c1ad01360c7ca8641ad817a026c0d685c307d21dfe19382588e03242437fc26712350fa63bf83e90d7f28241338a1c87d305bc0f3877f013606b405e85c30bbe17742ed85d102da1bfc1f486bf056e420c87c88f11cd91afe05e81ad0136170ca2c877f02da05bc0f386ff07d21afc545826715011afe4d7873b0bbe17742ed87230f761c0448d855b249a1afc78a8d0c8f77099c5df897127750fa605e809b0f760fa23bfc16f12c21bfc0b780bd1bba177c3bf47bb82de026c12a94dd010a426441a477f934a259c4ce899913360c249dd46ff813602f40d685c3064254321f4c5bf04b10b96038823085331714a2c41db83e609420d6c6ff144e1bfc05e85df0f76276437f8a95017a076c37f87bb0bbe4ee461f816d03aa1c5404d85d10e460a6415b82c306aa431460d8bc517de0c1c18c81b10a3e))))) (q (q (q (ReplayFast.packedGroup 6 0xd14095941f20f3199c158502d986206426bac5631a1e3d326b6cf4d006235269bd879e9a4f2df415d8a029a37006c005811299e3093c94f490b868e242a674c6fd260d328675d8fe308aa40b264cc5d92961318e2db86f483db07b403e8752902b159c40a89d898bf17e41e885fe96ef190465a442d81be115c303842c938f4bc40fd49ad8e9e17e24b1c4fb03a643fa4abc1b12189255633284ac9297190c31d855a929344942ff415f8a12321a0adc15f02b5045608a8862927f0c948e546e19a56349c22d8ce887671ab41d984e4822b04546ba43f58e961d1c3234115a7fe0fd408a84050d0e479c37090e4924f07941a9460387f6249c1ff43f587ea04543018d7508f614646124603a7fe180c20283b51292252c24f8d748c07180c1fa85190a3a324428d85190a3a32741da851b0a32147464e8115080a25242348d7491770b441ab43bf8d5a156c1df84e48d63495c01a80dd21d5180e28e851907ea324428d85031939145e19883b5086d0fe60b086b506010fd65bb83f5038a02bc1fc8603022a146c28b8519080a254c4a889c3194a199420a8ca30bbe4bcc39685f70ad616342ad83891a920f2c1fd46038a3614641fc83f5015e270c2258115080a105465185df0c0615ac2fb4603838a145c08a851b0a3202bc4e184151946177c979867320f2191a1fcc44b07f213046ba43f987f210141da83fb07120d9c1fa81bb182a071428b811525e607042258707034a067c38185190cca42dc39686b112aa180c25888ad89a20f62301c44b07120d9c4aa83b50c4a127c4a4850b115a156c2b583da87f30fd40e0844b022a1c8c2f185e107f212d41b5861512aa35221fad3ff080a24f49ff871d1aea112c4d6849f07ea10dc2028949261617841b387f1022a189438381a5033e1c0c28c8509115a271c3018954915b255c45688bb12c624fa4e3c115080a0f6c2b58603166126b6202889c92df15142ab864692c713f418691d5053525562b7906d001e156a3f8c5e307121002301c1150c2a185c301851b0a3a355c68d8d6d01c610bc40187f127ba33821d9c3690ad60eca4a7d2f30c2a18440e184b082b7056c012493d876a0ffa493c1bb07ee139a448c2c320fd0d2e8db834a822b35d428d8519022a30d21bcc3fb07fa1c8c13cc1c10969045643191c106f2147428c8891022a0dac49382791942255c4a7427990c6470420282790a12252a13cc11504f2112c95649278a3a146420283ff07f606ec24f8c1519410456448886323820de428c8405124e24f41b3811507fe504c0dd8957129b1aa42734115a3821c74273930b080a218c448894904f20de46c38519129a10542848115138d25368e088630bbe224420289490a3214246574927880a252428e85190a123282448c51d0a3230b48e08c5f080a0de44318519127a0d9c4488927282522461bc827910c6361c20291c1129a13a462f8437127a0d9c252871d261625542738415112204560d7844b1fde017c1bd81151a7d25562ef871d033e14644aa8c63157e307c64c8a5291231c740cf8519112225bc4d68c1f12c63266311810123c1317e20283792382218c28c836b16ee127c21d83fb29ee177c60f8891082a25525bbc51d0a3230b24a6c51d0a3225244a5849f1859252e1fd83fd0e3a46424a4c4df09c21c748f148638a3e146460d443782c2458a13cd1c10a3e147428c827910c610dc6418c81191a10c42829312886f147428c843710c609e48e083790a32252425b894c929310144a4894b1932504c3548c1f08762abe28484de929b10141bc91c110c609e428c84c1283a25341ff83fb03760d9c27094130a0a255a4a6c863283a13048e0871d16ed218e8e0851f0a36147428c8405193a321c64984b7149a32946788863167a02f41ff42798a36146413c8c3490c7146428d851f190e06cc05789c3082a01946519081056e0b249a38c6e84f3147c28c8c1b080a0de48e0894d0a3209e41ff83fb03760d9c24f941309c2140c4a44279a382253438e827908622dda13cc5df0e3a1c8c20283792382253438387030a3225244a58c97183e105421d89bd09be4c2c273862309d22abc0d7816104f2317c924830d0f8a3fbc431837b0da216741ed494f8876307a4a6c51d0a3210de648851d0a3210148e0851f1906146c64e8379086e0ffc05789c1082a327c28191e50bee17145d344378a3a14644a6851f1906146c64e894f0e3a307c21b8b76a3c309e48f0541387f60ffc24f838903761ab4273493d927a0fea356c6ad0d62156aa08c5df07fd35266a4839b1a7d33c60348cf0a81b02bc20053ff8a36146461a53f78a36147428c8c9ca7e7147c28e8519076a320a678c2cb210132fe3d08f4c822b117c2298cf1022a32fa8e0c5192382146c61a50818e16067c0d487032101470628f8519076a306a08dc00b0235455e01e91c09ae311646b84d158076470267bc1730fe6331640e8500903f093c905478b82021e2a1d9c58f0ab5020e28f851b010616241d943799b0e33142b68d811aea342c2a0855d0a3e14741ba837922ae0f246708d7b006234543628d6d27e61e5c3cf879b0eaa1da440f883b27ca16ac2d4845d0a6e105467b80952506000c1c38d48a7e71ffc93e8cf6a2af355c9ef87f70f42455c67053ef8e9617da8abc03122ad33166628d86a7bb147c28d93dca243) (ReplayFast.packedGroup 6 0x3e1c0548b1b14d21ff40a581cd0f21326e64d830719f2431c12a859d221e4214584510f93962984092942914d5421627d81d3221d326e56d89dd28ae2b32591cf3709ba38ec59189e50fa2014c9ad84051d624d0c02f841b13922acc1ca854919353d8e03f917f26952c8e4f28e1d0fa2032c06684051d624d0c02f8b1313921a3438c872f16ae0adc8d5811f024e04940e48b2316164214a3082f705da094279bc4dd13ca1f442028eb100be0df49168f3715663c545898b0b024a27240ec94429e6f106c3e84ecb8e8a1a4434b8641097139de20d8ab297fb518416b42fba43238744f287d101960334029935b080a4d0c02f872d0b322f54126835905f62c4c0e4811f17fa272270ec57b0cca4aca5eac59905e6093226eceb100a645e470e8bd51e5627943e880cb019a014c9ad934307d6528455983950a8e01d490c803b07820f1c1e284dd04b20954a1a92c705e23d8c92744dd96ae0d043a683590e5a42dc35484dd20ce0cd270ec02700e92f5675887d11c3a2f54a424e1d80a6487a5eac8b700fe032c06680b7268602543b587e317aa085c2b48cc306e6112c70e8f3708be33a473b4bd580a622dc5ea934b0442387634594c897ab5324888868b1ce2117c78e4b1fa69615a476594171d8d279620f87d0916f387410b8e148fa3542c3e880af190a2d5c3e880af00a62f54888934300ea38ec01e80d5036a2c7c345868d0d0a22dc25b83970aee0ffc3968549076a112424a850d079a438c12a82f304b122de5ea8b1f0d16014c03a803d222212e424f94e50fa22f5402984b907121a1434682b7015e03540da8b572306272403a8c711c763ac49a1805f14ba0b5ca3088b70bc24ef4a848735289627929dec03d16ae4ef414085cd28694ef61b385b7277a2cc245bc72d0c3622da58fc7d123061f3c4e48bd51d6245e49f484b7163d4fa65898eb100a60df41cb8b230af6049c73a8b0b0cbe2c14208849c963f3ac48bc87d123061f3c4e48bd509723c5458f5179a2f24fa4a4054e597ce2f3a58fc05f16262c2c52e8b05024a50a420882bb29ca2c823e8c05317aa3ac49a1805f06fa52845598395223a15243e8872f0d1a1d3473a89c9119a525c5898b0b03b204942978bfd104a0aec3fc8ae595ca3e1c58f47d19c76017c3e889c9119a525c58981d9193639d4585812528872ff415d8b0515ca2c7c9b291f91f0d326e5898b57056e2ff40928b0b275622de16b9461051a0be417782508fa307949c4835b056e326ca4b85eb916e09942f785eb0fa2510c5e24c9b970a2c0c58289e1284e2bd25ead34300a6542c5ea83410e9a079403a921906b200f499989391a4a52845598395223a1a3c5ec853d0a921cb436b864f240a326aa85c74b0bfe177c6344bd59d62272480c841129922c1246cd50b15f123364e48407057a10445ea8261102d230646c88c104d22332a85cb0504d22b82a84caf3168e09a4595550386024b7aa80c58b0b1a1cb2a7ac12505864892a79caf912ee53c61338ae0971719c45c54d8d92ea3632a71c56b29c318543274d8d982636344d354df95fa09c44cf497592ea266c1388af892eb09bc4ba54db8b9616e42ad54738a2a247264dc46f123931aea398a2895632ac46358c972896326aa6bc7110c45298e3a2869693cb2794531544d95b22b3c52d944b15bd4dc69b88baea5a714fc969465d8cbe049ca26865ca9a72fc451482bb1825534633294ec951b1c8c38a869695132a245468eeca97f18e431f855aa97b0c9488254b19fa617bc7f54d8d84da2c1259dcd8d1f5d2c8e59d8aeb04d22c8aa53c67105b5410675d845f208152862bd86650731527e879917f806645fa79acf1b042e3cd2a48c83b0b51523e286849697b319942584bcf97b22f3c1328c6aa90f1d2c4a454859dda085c7934f2b9df2085c795427d8c1209f2a40d1791db951fe38987230bfd51de70a81731ce151d61118f10a45f412484e51bf824e513491750ab8596049c855922ea31702bc2ef841d07fd132e0a684ca9047074c277852c8a4b1044266d1bf26c913264a5929a884b09945de419b815e149460b891b122e0ea41da83b9181e1a7c2769475105220943bd88110992208c8c584cd151606840cd814517ee078463f8343242a017c858915918161094606812d026628743288be502820afc57c5475876a303c60b84ed0e6a45540ec8a1ca8d30774a405467813617e2a31d46312e601a44af546380ce01944ee54618ce251faa2ec3eb26dd513e161936a82fb052c186817c8717177c1c58400881f103c84e44cb83a613bc9dc9197099550de29f854f0c9d50d6005919aa3bb0aec8ee50efa1de1922a15c4592695507e1938358a827001c97951d18a46474294ec1e125394ffe394840501a9238621888e0927f078c49f53d58dfa04629e4c56703f94dee01d93d4996f0cf4092878e843f330c10f8cb6a61719ac978c2df05654b762ef84190bfd4ab63a78354a3e70c9c9dd51e5a6de47c28f1c5c504a947863a79388a3ab1b6c39651cb97b617fa8dbc53d0a92193a45dc74d1175283e122808523e5086e507821a823b080408e5191923e4bfa8b1c0e3279143fea1b81c8923b0f648d183e09217242c48e50eba5ba12c40e480eb249543962b48f669f0715842b290469ec712ac0e44e859ec63e0c22a8e84a1031d2c1698696a0ff)) (q (ReplayFast.packedGroup 6 0x2aba288c9130a2224a4093836506d61cec0ec86bf272e1894a234937856e4454a3849258a1a244a1ebc36506d2170428683d6922724dc0b693bd06ce0dac44f890912260b0c4dd89109227227c0b68929097e1464a038731282e0d9c1b4836b25fe244409291ad11165354a40883324c61a7c4898437124952061b385d50bb224c48488920a80f0d9c1b586590cb6501a453c5550a8615442a5836706d6196432d88a725fe2282a2bc2cb02d93cce2ec8f32a52f0d9c1b49296a26b0c3489a46cd8d9a209aa0fc749283d510e1bf8f86a86b096412a831904992f760e9840d0ba62f7211fc07f0b1208faa0bc33f121106fe0df872c946b15542a18a350c91501e48892ff1245429e244811890a315a4a0347b78aca18248b187b710a2429a9ded1390022006403a821500e202dc9de83691e2215a401c81fb0f3e1da4803930f1cb54ff680c839b1fe94fa628e851b085d4ef61b28fe0a5db15a49764b458e9a435258fcb45163d4d4e00c801100e9343e01685631a1e07ea9a1c74d06a94c2e469837f119d44e61b383652201420633390808aeb12241ef404b8aea012a75ed1391fca3af422a902ea58f1a4438d86f4955f2abc00f83650a26247213cc279080525361b4836b12994a8e1b3836917514a5e20d94f6a4b312e498484b4a3ab0a9410851c783c649028dfc327238d44560f18329222945fe260910091ab235427788d6a2db0da41b59312a28f1a84842510f8bae46ca855c749063a53bc88b505f9f6e3ef42268f9ea0bb0c3492c4aaf86d20dac3548aae9de70064008807091073bcc136826111053bce43e82671185326e81884551d7d30a61b383690bbe100a5dad02b1fbe114c81d4ba98bbe0fea08bc10d209203c408b4b9b85a20d521adc2d10cce0ac40d8835a973314f42a49168968b0c3c9424b1fa52e4a1258dc41926dd2c2e20c85fa95e31aa45bb84469547143424a49e58e5a135c1fa49cf9e224bdc7f046d98dca1b6439648cd8836205e1e683fe8f23093c19b45eb88364dba266c1e506b5107697b8f66823b047403b43f58c32111a1d2d2c507bd0c4e18f914685f70fcc9a9411d874a32a408e83a5068e2d140298075007a00ec0138e3b24320bec05b8eb12686017c1be8ab3072a44742a38b1b07ea107445b94850bd6525c1e983c71e5601fc04a87630ece1dac3d487e50f961f8c266934b163e14c42b4824f049a0ec478b8ee505c205dc2768312899b112c26094c8883b205c20e92df064a2794582441d83ca0c641ac835304a21cbc16d946105ee4d7c5d489eb099a272a1fac259063250d21d2c11d168a0bec758805f15e20fd41d28ab305be3c5420e85c516261e440798b0a883b171446643a587ea04742e28b4505f62bc402f837d16261e440ec873b083a10141d2441d968a0bec08e8af10f221cec58981d907ea017c1be918314ba0e942088b2705921734a25950887eb2d1417d811d15e2014c03a803d00be0df412c830707ea10745898791139e10142088b2705922a8c1f049cf8e762ea220ec41d0bf50fd6029807504aa486412c8bd526860e5488e85470af650d41a183210e5a30a43a8411d968a0df404d8b9b17322d5c4ee81d9023a17ec2fc8405083a1cbc29788250ff22b247c38ad0823b2ed475882fb17322d5c5cd809b168a014c03a803d007631c471d8367015e462c20e91710b1e24e42ff81e10e5e1d1c1fa811d261641721fac7470a7a15243f884bf20be0f3422489bf07ea273c569913920752ed675882fb17322d5c5cd805300ea00ec559841f16ae026c99985ff0e8e0b7c78a88531f165134260850f20cd2e6604d834103ca2ed45cc857b19352ed65a28b9b0136017c1be89ad15b627742088bb497370bec04d8b451d62017c1be8ef31e6a443c1a081e5135a2e6c9d985ef176b1cfc5d4c1d907492e6e1be8bb5140642ac39d81d929922ea41d284a7080a101c9998d251735443e6148b569de70bec758917901363bcc16f505da98e156a79bc57b0ce24aca779c341173215eca5392b2973307949a18ef3173214f464d4ef383ca151c64dd05d26b92e665cc8c9b0b9d2e663a491d521b52d1602f837d168a3bcc79b809b221e10145aa8b231731443e5aa826104ca2e3c8dc8bae9e6f02bc20d80d503ca52aa779cb4515b1326e20f91b8968b014c71d921905f63ac402f837d178a2d145788c9b15660e5416f85491e2a214c19f8b41164a27a45968b110e7a075c28f80a90bb2196c092814122ce1ddc183876110664b7c0a2869b27f9326e4e48b41164a27a420e82c903ae460c95191bf14d22d0c59c830f05be4f9c78a812516212d165e282fb1d622d146548e3b2686014c02f837d156644745968c9b167e2c6e3a78b1b2711326e2048b22968b3ac417d8bc500a638ec9a1805f06fa45e41328ca91566447458d8c8b0bd62c8e7798f8696370d043a7916d06320b6c6a0946095e30bec7588a7185be45e2266c1d30999293e0ae8a4e93cb1cfc1d281d314bd205e20888168ffb3f4480e845f1d4d1f460e984ef22591e465788b44823b5304429944d0f222e4c4fc8b4f023a2dd23c8c26109bb29c4a258b548337066c60842fb9c3a27943e880cd00a64d6c202934300be0df426e8f37056e2c8c1a0874d06b60d6439682fb0d36106c64d8ad913d22bb45888b2d0632431c19f81250a3e) (q (ReplayFast.packedGroup 6 0x210c42086350a72217a49dc60924ed24de6c18dae8cab195429d493189c624720dfc1bd037d1ece0e987b2925300ec85348c1868e2c7a44ac8951181233605788cc924b330ca0945238a46253a0b7c6a902dd248e01c92f8915f155c45748ab886622aa490d32903b521de2ab88768cf7056433d491b896e5342489c743258124463a68b9a843f4b9c10f438b81660e2a484c6a9298923de01893c891db1594a1542218ad20882473c6612375238e3a1908291bb045467748db822a34d246bc1151979235608a8d6291a704546af48d1822a340a467c11519a9232e08a8d4c919304546ad48c3822a357245ec33d2149024e0178092812f0afc04b48b983a644b2459c1dd20d11ece39a8c3c83df07bc3d9489b8062226a14dc1cd053522be33594b2915715249c248a78ba65122452c2c927cd21de335887681c3073407048a18af2452244fc2bb24bd076e0ed88e4913302bc1ff42e5802e07c400782e4912b241413082651281224e0ab850b24a1223e16a9342911b078c8ed488ba65a2412441c1f115d121fe38a81b3218921f6961832c855f0abc156871312ad21ee0e980e08f8f073492484fb0f8e20b426346ff85aa01da33dc27f060917d624f91888be712dc8d445d98d021a1c39645598be617d4979454b984a105c4cf45058e461c5434744f38cc61602039c03d00e50f5e27984fd09f2329a1b4c30d182d0d9e7188fad02e63a321b2cc2b061e2a3a06bc1330ce24fb48f840a99f3e0e746e5401181520044445826b121102a60548215227a0da2054c0d70152246c92188c884f312d425c40a9802209a4484406f8e7e28d2008c01111cd019e04d8e6a803f0b548f94011926200448cc8405015224a2008c06701ae004416a836506ce356420f891b1212099c445401983c2250a008c01f06ce0d940338b2900de00642a58011042609e411a40a980ce035c44f8019002201c4921891b00be01bc00f874327622442033c019002201d40378067003202a21b4c019002201d457440a98a960844574406780ce01bc46d88cb015221f41b4840508164a8c4674369803e2254092920103aa1dec41488d7003e528ca16852911ba246c27490dd22da235445940a99186004400c80752272225409283672122233c05485d90a3e0cf400f80d711ae48940ec8407144a528c3bb877b285a234c46e87611052246c25b91d9028a14a4468894d07ad05062ec8a2480cf019c02f836506ce356420f850480df035c03782d302820da2282c8af00d2236a0a0c8c906ce017c1b2822526f9019e0a0806711290dae5fc948486d3035c03782d30022006403a836705a2246c1b592ff1262248c1b48dd112410da61b4918b11050506034867a80df050403788db115e007c00c801100ea01a46e3406f8282141406b887f00de44f42a1406780ce21ea037c1c118520d9c1b592ff00de007c1b38559112a21f498586fe8ab3007c1b3826d111e21ec2ac888c90ff050400c801100ea499a2acc0690ab11bfe0328dc082830504498455986fe37020a0c505003200440a0855922ea01c22acc01f06ca3d9c00f8dc7003e0d9c2aac39d1ed9050647b82371132049c0eb88e3003e0d941b3805f02821ddc3fc8ef3212223b4594837f080a3e1a282c0d712361d34282913d12ae150a282c23701ae246c00c801126a6490c03840238806108200fc89f003e141415b80d70aaa008c2a5828d0ab2199c37f891b24863e3a37fc55906ce0dac97f801f03ae24a43a1890904d221fa2acc01f01ae1bfc921855890ff0d9c4988929124624248488f33124115662ac891a8dff232415f89108cf7019443e401f9212007c28280d70aaa008c146888b06b61bfa2a8c71d0ded007e44589090a0a244400c854b0426008c2aa828f002201c4032801f0aa2093433d825b1b6d19ee6dc82931b65141628282bb1222141433d888b252e24841b3836b25fe248c0eb890912521d0c799467b8a0a099c484455985762442282c2b701ae246c3a6850506a9150e33382b28a0b246c18c88e6898f1cd48aa43d787ae13ac27c88b887af22f4279895286f31ce444840d781ae13049de40d782da244c06b836506d214342e083de84f3107c03840d786ce0dac1eb92ff1252244c1b480d706f224dc39d850504f24ea429388ab09de2abc44942798e761464282836506ce0da41b58829104a1dec6ac805f04f222ac45088a7115e229419e85d320263ffc263883284f314141b4836b29ea24ec8098fff098a143480f40d786d60f5c494891300460d940088405124a035c48d8749189a10842a1855910fe20a442b867b0c4a125413c86f70652044a13cc36706d20dac38d871d04f121fe9d4946910f515663a482b72189150e2ac854306ce0da40d881b310fe100a626c0d7124a316a06bc925080a0d9c1b583d725fe24a41a380d71899316e489855500460d94008836906d6246c3a481e506b24374089849521d20f7a626c36706d64bfc39d8365258220a442b867b0c4a125407c8c4d09362282626c1df06ce0dac39d9397023e12d43298c5a946b07649cb43d787ae248a4a2c0bd07f524de20384111289144625f848c8a0b14148b643d787ae00440118113093212fc28846bf8e924e22288c36506d6313451a848e87af244c44f89370a22101449486bf1116105c1eb89308d7f10141b3836929ee) (ReplayFast.packedGroup 6 0x1cac2fc4f3f9f72116c7474c339f3e30cc7d74dbb9e7e3d041ce8dba9cdb1ef4736552f9f5a3e8c746876f1f513e862e48690815302a47d0552d8b022892a95d36326bd54a63888300aa4f357c92d51d58afa47527e0c74728cd3aee22c8fc0827304e475d552583fe330c30d82ab241a156aa91c1ff198607244a98d8aaa430d24686551f8e36547638886908a97152c613551b826a0722a7ac5bb0e8e156436994f4aa330a142ad55178dbe504aa8ac22b2329544e2538392aa2310641c8550f91322192955c5692555542e2098c10aa1342649055501a232084aa7ad1190ab553be98e86950ad61722a72c0e90049517e026945ea9c315bc23994e0a9b7267c4b0810112cd535670a85631cbd440e88192caa9a307840aa8192a847508c5b654c58a9e0a2245ac16d116a2822a5fc9f513e227ec64c89fca9674d5c3cf54ab929e12d2a53c15b09c552760da81c501a9521e1ee808b04a9520635684dea85b013ca16533ba676297a9abc02f0ee61da49ab547182c60722a36c0ed026951ae21083dca893151c12652a9a55207daa23c03d08ce12fc25a8e9b285b24e403846cb8b8a2192364c6cb0d9240a2136c26304da2ef2a15c25505e20962a0bc56726994ba60b98563212d392e3628e4a8a63501c29892e890cf42bc4335407818a3fde0188ff727b54ba6062807f25d24f6a5f5cc0d14460aec5f553e7929e12ba9edc031261d4f562c28d74830316140c053c9809a01c29ded0cf21f1392e40a80311c9507b696581ed0ec526a64d489a4a75f52745b553039d4e403c725901b26063bf29d5c61b051521969d5840910c94eae60e841118354e5e2cb83c089b7136c0df53858d5a13923b7c0df02e6042e017896b0ede042a053c02f014d456603f9158a6ff096412a833105e64d4a992d04922f64c92981c0df26054dee614802508920ef60ad83bd01194d4e39686f306860cc299dcae115f62c244868b02a6633bfc0b98e0e9ccb382476d81731cc94cb606a933301ee30a20aec15d12f70564012440b92f6102c2098b2ca5df00a4977490d921a46ca095c12b01ed244e2088912a65330a4068530d83c246ea985c5df083246e2982cb150b220f6a97cc2251be14bce175904880b3016402a81c89d8303d4310930486c7181c1b14eb5805e05cc8494e9f85ee072274bc03b0c0123ae4758e9f1d6a116474b4e9f889a113c74f48eb91d63b02973c6ab063a1bda961ceb125760b4c84e52c1929e04448c9507d8e7650c483e94f4a547021c0e452a18cce51aa94bc6a1061a258a933c1c91862180292fc47729c5492e16a92aca4471c8c2bd88990729016e2b181f8800f001c02d4d5b800e356a7b6c0071ed9156600385588bb3001c2ec5215800e4cea906c0072a01279600389e487eb001c1fa46d9800e1b6287fc00721fd480600393d4941f001c50750eb800e43aa674c00719d141fe003907ea3eb001c9984d41800e350230cc0070c31362e0038d8aa3d3001c9d54d6f800e35ba8edc0072619186e003861aa3b3001c90651bb800e4852077c00701dd2e6e0038b9aa163001c85846a7800e1a9a88cc007223121c60038870955f001c5574957800e255a300c0070c011bf600386fc8e5b001c39641c9800e0722620c1e118814686003861926fd1a4e2e48692a2db001c02d8394a2d3001c0f886d30dbe16d488c855aa2bb164412782471b8245ea8acd09b0fa300c4950414d829a1f428a4c4790971121e24387c8900b15ac402513f9566160289ec00923d144e66078c1109da305a834c349151525ae3f2880112d52a4e83484fb09da2a4a896c25904aa090c19851258076044a402c5910dda093c2e7463596d22dac2768b708a7318d429c8804a22b1f9495850d3a4e60f7a5cfcba509da2e7a5d6c4f709d62eb2868c1271469432633186610e46278c92d48a58a1a190451b489f913e04940ff946d1149429e39a91aca14b16c42de855aa10716d42e385c8a0eb08bc03b436381be11541b146698cd204b42575069952a13d461a48e583b623941928916a0cb1aa49ed488ba8c20b623e9c4f50fa5221ea30839885cb221c482826b05ca0a6449642e585ca222a831c1bd036a064a47ac56b11e940b6285815720cd016e02d90d29edb2e6c0c94ef383c2143c6e8cc3103253706045859b0491204e05980248fa705348ad87d31025352605f802d1a922cda334c4ad23e219a41454db982de058a17ac2f5066136ce5de8c0917ca32646064d83881e4dbc78a4d638d3e13b44198825098d357e39187150d21357601f80eb08ea04626adc577234110e621c861701ed004600894869a9b0044a5f4d358022536a2dbc0110b6d2e660088b98899300442644d0380224dea4a5c01112950ece00883b298c7004463143bf80220efa356c0110d5933be008916882b700440ad4cd5802240b24a4c011129130c60088c30997b004489f45c98022172262dc011275d278e00889e2960f004458348a9802222a2626c01122b9307e0088c1e988300448fa4c3d8022488a614c01124952fe60089158973700446204b1f80224492557c01121a106660088198944b00448644957802241d24a9c01120c5253e00890648ca300443284025802200922adc0110ab5253628791f692874ccc0464941824e50b2433c6c50b51217e12a809a8ecf219c36287670ed6)))) (q (q (ReplayFast.packedGroup 6 0x2b3c4ee8adf15ba075c1648ad9289a39d456693d11761280606680cb0391101e0a191e105ba2b3c203944b15a24f8452d4143883e050a4fcd1d10e5927363a58b988287050c5c4822b01a51ece5b895cd16c114ae2958a008287050c1188b888cf70c343d941438286079406681e10bf6170415b8b7a8a5727e4503944b1399050e20f85fb0b8229dc5ce82b717120b3c8b88b6b02da27cc90885fb0b6201b433d892100be2d8c2958143189a03e49af4bb1ab9e2b4a5cec2d317130b745654a77883e29da5bdc52b16d529de04d806723720b6244fd447113e101c5c48b9d289629da44fcb8f17622dec9d0889ea88f27ec2038a009b6b36d476e53af8c2a03da9d0d47b171d36d610b8225044636d29c1c059041d0b7604d82dca53b2dac0b6938313e53b8e0ec80a496ab3b8c97b8f9c85bb107c069841f05b929c61778d4085bb085416e8b5528fe4a7490c8547127229c4995857f007a42449fe88f129320f02538c21516aa46e4538529da37208548ca929ca61b0474594529d842a29c45aac41f16a9472e0ab959c989f0cdc986832e96ab034c3a585ff0bbe085460393af292d19ee4908337065e441ca61867a85bb137410a95b909ba0b7410a89f916ea2e4c5c793a120f927d62b6944706f5137620f806685bb0b74202826113e90b7626e8215068e2d5416e8747042a472c8bc4b55883e313a4fac9f5253a1d0c5aa4c4f842a53041a3821505ae45e226ec215189e27d41a384dca9831d2c8e544dd84c21374a604c4f883e313a94ecb55169627c403493b0989f534418381e1042a4a740dd80ad189e034aae8ce3b173553461a389f516d64e4c85e840509d2534494e832f20a5534610a90bd09d24a7405694d12222034a4fac2c5057227d2ae7c41f188157361878a72ab971aa4396547ba8f62ecaacec1bd037e0554ace42279eb63b941138dca90fb21f419b55c9897e19c4479511999864462ae2d1df2b89571ea308eb125fd571675881cf07214e869d089f8974b53441974a7994f22eb45d255c389e22eaaae0c0ab123956fe94d84b708e62f62adec1db032a065c01d8c309f6b056c2704fa59d1e3ee47da8e331f4a48ee228876e94cb48ec53253ab837202344a946478ad6191a17fc30302b24eac17f55bb868a254c01281c901e20ad2627d11103212cae59582bf189d447e39a911e957335bc55c40118e9651fc008856b0d212c864f48b2505762c42586cb2105762c32a8dd0b12a3529be27c84f714dd56e63a782db2711462e1dc918aa7fb4ff47f05369a3ea4da42ad55b7806e37ca163c2c702d956d63368580858f0b2c1638a1c957b0d0c0e444eb89d62af2ad9c6fd01de124aad8c69124f21a5aac7c0d7097d562e23f864aaa2714f42a48646811302240ad83c0a3cb54cc836414195fe2bd45708b0302822bea178c0072a260722153c2a7068a562c178958e941f4794a3042a7868a091c5078599054d3a7e1a28e9ea73b05b457c8b03273a278274fc1331d3e4272ad7c7470de904d63328134ab5b125426055aba6d2084aad4d47f0561569eaa782b0a747021c9d155a581160f7aa9fd54f05693d4ea098f52a96f078c9a35281a13a4aea33ec7390cf93dbe39d8731195d30765e38bf1183a32646174e43a96e2822359c3050d5e1aca6cacebd14412fe6a09861909250fa66ca83e91c852ae60558bf88ebf1d7c27d84ed15711c9639287b58f6a4a027b4c6af060937267b48dc9073a3dba7bed53f141d3de62e4868e8ecb1d1c3b24e819d023de47138f710ede3df2550c4fb154123c626088f127da0f62ad1c50d2ac519ee33d8c28ab4348342e7559fa7c24d728a0d1410d22199c109558b8b32562a9ecc6b527b1567690686b6a8b73c04a2d8ef4894312fc25084c0ab371d1c2fc5577aaee47a2accc56b25a6173aacbc5c70b6a553aacac159039203b41825593a826480aaa2c0132a89564627086b6ab1f0724153c2a70e59563684e9188ab170bcc12355898c32444aac3c3b907fd56160da81c5019d48be917908eab070b547d052a18e9a4a82ac0c05904154cfe99f8394aaff1d44396557d8e360bbc15a557ba232362aaadc6dd2ab54ae695c81b32986151c6c55579aa9e1cb2abbc71b05de0ac2abac8a516ed22c671f88b11b3155ce0038392aae31d148f4506f807e41baab7c4bf22012c5e15d8b168cd342d4334556d88b623aaab5c8eb08be3fa22c6c58d0d5e156a8e8d1d10cda156aab4ca272acf0b0c5f7556597ea0b0c516424b8a9e092a250c4a10929558e26093a509715586225930907ea3af2aafc16d17d250ec612555d89560722937c62301de10cc09a4f538c3212526f4cfed24de3d4a359c6b30ab504e609c8de8899f133c93d4e5789721d149d2445588aa117c72b4e0781de444a6fecdf91c0e114c6fe555b8dd21cb2aacc50d07bd3e560c681e69ed73e5422d845d1ed53e567b2845f1f29555e22c8e86aaab117c22e8fdeaaa7356c1ca55519d3a36841ce8ea0aa9f19bc335855aaa9b1ab4aa5c15b09c9165e2cb872c9c8b39147685041a0823f8aaa4c6830d121cb2aa3c5910ab5551600d8134aa871bc419b554187a2034aa9fc2f1039154f636d86e70e5954ee342868d0e5954e684e84beaa6f021405a553587264d742538699039154ce23c83dcaa631944614808caa5f54bc7184f418e32) (q (ReplayFast.packedGroup 6 0x516c11188d8857b088c780413dabde55ac02f83f5027a0af401e932b00ee38ec8f28b57292e02dc2a095df1c4e2ff457f42bd87ea0f6a09ec3f5023a57bcab583db007a01d403b8e3b23ca013c026945f16ae4ccc2a0910704b20af418383dd06ea13a498484b9027a12d4484844687eb55ac08e95ef00be0fd401e856d267201d4995945f10ca525c5ab85cd13922c4c47193b115fe4bfc57a43f5823a2ca4af7956b023a01dcafd805f07b213a41fa917105be12dc57f43f580ee527416f86852bee0b5c34693331272444471d956b112a0474a4b805107ea2decafe844b0972145497f843b09a256e2afed45b25ee3f4a1fad49d188240b450b84b907ea4bfa189c1e1062545c65818b0515fa278457c873f179245c452f51119c76444403b55fba9ee21921cdc39b1d4145c6a4e889522e20c1c85e89c8abf328a41328a08a29f04fc0ec914e978f304c1308bc6abef173436cc09b0db12bfe57f8b0313c2250457c5111a22235bc8924c19a2f2150c935440d983230942068c26abeb2acc95985e311310b1e16389e115f257ce164816c97bb55c416b4afb94be2bec5828bdd160557c60759124abdf01dc08e94f72bd64062af6c1e5216201d2af5d56b10c957a6a9e90daabcf04749fe47b981d21ee2af2c74d248d578eaf18b0512ee09ac57055e3abc6098c1388bc6abc7269c1328992abc30ff41fd81b3038206b2aefd18b051957762cc85952a9104368c5810c85830b0450c55db8dd65662aebc3450cce4832a68c68929a14da68bb9368aaf300e4aeb51138e2a100a6b2d3c51aca116c8224f818e8a3e8237bc7450ded39661a29578950b3eb472681711d5128e616282b91471277e4ef8b04950739640b88eb694bb2a14541826f14b93dc68898ebc9c4f3b547138f8122b23dc24f7c9ef162d4c162a3853f26091cde38e846706ea138c3118c1f24f504f685e873704de04f455855d997aa1cb25e7cfe11d72117c81f4aa9979e2aa2adbc0332b6d575e01880351bf157560aa8ace89a7145425184d31401574e029935aaba31c6c388868e954b2c541ef4a85950a2a92a82c65b024a5412ae7cc2919094a960b8935698e70f0c26f4c47aab60f7a579c59b07bd133e1ed84cf07c12afe226902e93bf09a457182bb13bd28c61348af293cf279c5188c47057e2882529c56d06f504f66398abf14a604f465740f583e603d49528241004913ce2798d34a8eb15042e74c51a8ea3e2a58ecc51244929ae5358b47167e19ec58e54b382e252caae6cc1f080156ee69a871b0e3a1602456c4d711592f86542830f17c209845a34a8594ba098454255b9a23234d2541ca5d04ca2a0aad7cfed08ba3f9aad3d597056952be87191188e7b1cf4a57479380661e4a439d32b10e5567620d8898aadb28049fe556b828601da708c6bd005e3842a8cc7b120e24ac2a7ad4c915955346341920d1295533e335866f13c6494a910d4c915ba277456c922115a945a62e39168a95f0b24a5749438156250a578c6a515e133560ed8cd49edf1ce47b7508d83a64232973c74925cd429614c90a4923704b448d429985320b9288cc1ff22314e2e2be872ca363112c8d852358e7248d2578c71b15e13f2e0a1938a89371d0424d4b0783ea2c1a79dc469254d251e79d8fcb1d2a3f544a38f229ceb00940acc1591ce9531e7ef8fe508ba3a62982c54f26093a367d98f9b08be3a32a60c3db0782140c1f0547ba5da3f429d7c617275d45d69db95ba828745d40a14c7d987e30441878a9485c70b8c39a8c7ca89b0ac4a748952a88f533c6f353a1ab4e07c4156537984b250ac198530f804a30a44a151e184aa462c12651d1a43209327eec4512ada3f726e2cdc5044a3b528c5c25505d609628b8c1e12666034c9af92192ba1212e0b68a95185a30fc513884b182122ae25f88ab098144de60491cf1779107e2e1841ea123304451382bb17dd3fa6190824c9ceb076c73a8302961b03c40e449e7961a279a595d30f126a4282518c2c5057228c258bcb2b148d27be58b89ee9e53516ca4b8217290a0e6c7944fd985aa0cc20e8c1d106953d861438f6105111cde5a189e916662c9409e8a6886971cdc1a54f4191522b3a58cd219163139d61219519060110e6325843924050da61b48bf6997b2874a5a8be4850b076c1208301050a19425d8d2bb04612e764a784b0973301b4328894f01de12d25c4c747173217e42ed8d4d0a092c66a6e8254959f021c1264a779fd255ac7ec88ea93eb123c07789be85330a640a1489f91822c6243bc1ad04a916ee07783f48b5f089478b44dd97aa0952203c7470df24de4ad742dd85ba276c20f8407045d107e4ed87471e82107a16ec7470bfe0b742fd4143a26e050a20fd2531732549c3538d4c880f07fc66187470b7616bca7a8fa085bb17746af8cbd0dda076a0a1c41f02860b7411b85fb14ee07c444f82dd041242942d894c7040e51fc26e814300da21dc00d918b072a24e49998c6d11f6413c25a9165097e54c41e593fc85bb13742fd947f14ee050c8f082dd159e277456f8eb115ba0b245948ad90796101c49c88f11ef5227e53b8143171208dc53b8b8909ba4aec0a191e1121651fc2fd81f100d6084c29e889f1ef627d4594489fa122050c8f0890b1652227cae7837a971349940694a77883e050c117947f09ba050c8f082dd117e) (ReplayFast.packedGroup 6 0x514a1b5c42500ea01dc0a2852909821d3491682b7099a55ac932892519f2431c1a084b9080a017c2dd836b15ea2c0c58494a913c10dae6b284d306d524965ae89f3024a465a438caf51606278409291948a532c747718529028a01d403b80cd18a248b43a6835910e22494a648acb19f20c6412a943723a1249603a841b16c121c60ff911b0af2249488d88710a7a301a628cb1d05ae31449358f8aa32f2b2c5b589f3241e2db28cace9f11de528c54d4ee3963a14a40a2807500ee033406584052ad6017c34a82b705ae0d043a6868f0cc219947038ebd0b752c76294956b00ee133420e45298a5201d4202805f05b631441654529828a01dc294864b163a1afc5e34b1d823a47c403a840500be0adc16f8cf90e92436c91086d722324652294c14500ee14a458e86bf18a205b457e91b116112c7603a8145023a47c420282b702da3ae47f0903f08be28846128ee318452bee5b58b6716e252944f9452985be2f1a26cc7af04e90af612a95d904b105160a28077057a48b421242bd828a112c03a8077019a032c05b84052ad6017c15b82bd0d161a1434684b7243238ec2128341099a0d64a8d88a325b236e4932841b0a52431c09e8503092a136457d81408a534f3c56586352bf214a461d8265178914a60ec852910521dec58e922704ca2ee26dcd17121ba42ac6dc4bfd95ee2ff45814f63a5be0bdc12842ed85da061c1984e9f945a27443948a1a857b01dc0a28425099a01d420d82bd24ca29aea648140857b01d490c8c71083603343a68359099a0d0415b811d2ad6017c332895523524a6c90e92c116ee11bc08f82bd0b3a53448a8926506325324581903714d650a44ea4425aad6107621288d8828b273c0a28075089601dc08e84bf1d3e0d044938f6300ea101402f816d05960b0420e8edc8597525c0b642c185960b028adcb6b284a27ca7b1d09d02664bfc31095e89d3f01d408e8077028a273c25f8f631d3e55ac93295ae9d3f03340658345213a04cc97f8e9f0c4228049e582509ec755ac5ab4e9f9d3e103a5e3c2c71f1505164e78145097d202e39c880a828b273c16f82db00ee047409992ff01ae2f1c211814495f7521445b8f2b04423d8a0a2c2df068201d450081451c76486415b80cb080a55ac0b695f719f257ec09e841b238a456c5848a9315f5456e7b795f922b6099491a8bc517960384540515b988630ec61b8a9322b607648cb852eabf70c940cb55f795964eb45b655ef832e29caaf6c493092e03bc2818448abd34f2c50049cf8896273aaf3c32526bd525e58189e101e62bd2960c955235211bc96054718ad6483436985cea84f1734acb86d32677026c3964f29a24a249c0c78f2895ff49ac57f51a38daa1aa49cb83de980f1b5c3274b6180ea0334ab5868905ae0d041ac859711e916ee5108c2517d2509c61344db89b616ea1a6c0cd01960d143339175069a280255ecb6113e60b14565434da7960a3417b825681e353ec30b80f101da2af414442bd92aa487423783df0b260f0209ec341069a0c64a38407580ee4ccca4e813d007a57b409e803d00ea55ac995949711b104f609e8c0700ee0af464280ab29be2b2c15e8c0700ee04f464280ab29be0f84644811d00ea525c9329195099a14f42a3854929820f0432685092bfa409c888c61d16e1340ea6d827118d50af6603834100ea04f4ab5858f22220adc03b933303ca321464493890d7e42c405591a30e220f344988d03205a0ea415e933a9a0757c468185452bd1444608e80771652301c09e8c85015632248d183cd03ca4ccc08e834100ea0ea49fe8c711c763db45e382db24ca1a14a4b917126752f1e2669498884b2f1c1378424980f301cab5807522214c363a28690a2230af446c4c07823a2ca416f82d72bce1a2c03b93331272516c1a2811d00ea35f48888eab0ffe1e7c3f090951fa501d603b9333293a01d401e95ed180d2e1639187152b6101d6603930d00ee32140558c8900ea48b409e956b170a537c5cb822328ae4e9c5014b85990a02ac03a93890e22249c64486bf12724ccc09e956b0b1e0f3449895ef0632172c82493a124ca45e45c255ef972e45448ca9178a61b01d498655eb8dda4eeaaf4d0dd297a173a794c341224a078c7949104ab97258451384171451301e03a956b00ee0474af5940d180e56be8bc88d8a78b173412a825906424b126b2d3c51aca56baadcc94b1a9a1452a6fc2550b3650d29dbc7492b954b362cb864e88770f04470828c80eb01dc21d8074a2e30d0467c809b2bd1440e6e083192589165e47f94128b27164c2cb4f2983063db24a3c977160a105c5814075aad6236416f82d70cce04f4ab58947079600f403a8b57276e09548c592c49c4f1a2c9fe494780ee55ac432811d281a301c794476788ba1d9a268c587220504f6af7813d023a01dc49c917109a231c409e80771c76573c01e8341243207949998b9b2bde047449c8e27292e0f641ed945b128e0d64389874d11e1251e755881f21ce251c6be91e5a59a21428b8d22d27121c4c4784e2780ee4ccc09e834103ca42c449c95ef023a475493284cd11e130662a3943497fb2c2433d8a5e96f7537c6134895ab2e57da43fc3fd10fe0fea268c13d00ee10ee1a089392666079469295ea87eb1bb486d413d827a0adc16383f5007a01d4995804f18310fd609e956b023a))) (q (ReplayFast.packedGroup 6 0x1382561cac309e22ada011c3c700453c3638d872313f13b2622c844d1e193a5614488ff24290c467348e0f02e20c42745c07f1d9139f638d87230e4e27e2720c44f1fad37f654b8c43061a300a6e3c16d16d62d7447c89f296ff37c45bf8fec8d5b1ab42734bff9bfa115622a8bff1c8129a627e8a689b8702fc93a4dbf9822305c5458c09121a2ef20a6c7430299001e00381c922da02c40124db7a13e16a26d1c085254528e62d490af00b5214e1f08a3907b51556a618f7c84533d9c2aa8dc6843b36fc2e2821d046a214c3a5814305ca273492985f91d2a1a442ed894b04520ae478a84b8843b214c3a58dbf248e4ab418c8327046a08a410e8da29b6b12e4aa984b48453050c11a8db513c225dc0328dc6843b08a410e8db69b7f08d46dec14328f1368e2f3889e997f542c4cd4bbf802a02d409e49798dae1762366c125214d131e39a86cd098d227e5848af7160623144638b7714bd214e4b985c5113e08d44b9897910a63c5425f8e9492f3050c172934703620b04a6782b292e708b458e489f913e08d42e28b1c913f17ec20282351d2a36d479881430982112c44f83071f2e38b44b980bf1b7e43cc3f18cbf1b4525ce4bc939312fd227e11a85fb1b6a3a5425f8f1502863cc44b984c10896106486085e7080e095c4bb8e2d177e02fc93d8dbd11c2497444f4bbfa70e02fc5df416b8cb605aa6c7cf6b1cfa555c7454bbf9b7e363c9ac8dc292e72efc56c841312e53cc6956874f218a06c411a92530bf626b474a85db1e620954a1a910300260f7c9ad93ec9e631d3ca334f2b80664b3a5dfd463177d29b60e093aa94c329b41618a609e531aac1964ee382da30441648a2692bb07740e9895c9d3313d46524e958bf63a5458d91009d2b494c98e85fb1f160b0478a82b3220210648ef4e3b8c7a19142ad4e398c3211026dcc2551b4f08e4639cb031612297c3948af698e3088c1148da6962f004c8f048678ac6219c0fd42b9857249aa51cc3b50a2916962d281fa93df2c5c51c89ee98a344649c14631a6de18c2603c13d051503461e980d08aeb122c2ba4bfb8e7e05325bbc5d721192c4e23883de8c6f553c15946319e2a0e448ef857b05650e8680c8de707423f82299c6370a6618c2162c4ab24cd0afe3318b1285730afc50e82b914310afe16282bf17c92d860c18058963b48dc5654b1988365032589c66121492c3609e828c95ff1d341ab47cd983e0fea188d2a50f9a0c42275c3d709ee13aa57dcc01061630fa1b2c365181522fe3449413117d29de74c8eaf089a3ada535cf3f1f39284e1f083db09aa4e5a502c54f28e91886310839693af3a54a598e3893a705cc9ab4925940a275a475d1ed198e54b245fc6b72a9122de54a8c3518221f4c61f41d198162fec6158c25151e230435084fb03a121ce8e5819090e3038c01892fa8d5355e40fe4621a1c6356a0c6c6df0da639620c3c18d030e07222ddca5d02022aa22a5c6a9235d14a60ad84e68a23050c5ab44cd8d5a138a212c54b0b750d3639387190d1d0bb629e914a858305b4160816d15ea0b0c4f042cb851a23fc6a042bd920a22fc13288fc84df2c4c1378a1304c2290a0a2d3b3140504f60768b0c821315f4a9e9150820742942ee858080eb017c03a8405023a040c01d8425068204241e8921f1aba01dc63892191c764cac027913d019a3ca45cd933d056e060c257835904b21d349104109884a0d04081803b023a01d403b8c71243238ec99580cb019a3ca45cd9125023206140c1815506b21c4c3a682db22ea042406090491ffa1442081c11d00ea1014ab5805f028a00f41e8921f265601dc90c8e3b009e013405b80cd05da0d0485882bd056e04f41bd83c30a8215bc1a6874d099a0d64165868509723a6c2239415098640b483293cf04aa08e408188710b75040e7958f35116e01fc2c283b10b7645643fb876b000202540818e70859746a429442bd80ea051403b82ed007a4cac202805f245a4e248bc871310e60b2a09ec075028a01dc066921f05da0d04858804d009e38ec90c83d1023a101402f834d0e9a17cc266835925b2188493c846708f21a146dc88eb064a0af409e871d18e523ae15b8afa8c430bb403a814500ee03341a6874d06b2487c1a0804f023a17cc15b804d243200f499583d1080a017c29486410d062bec18c8b19057914a6266850529ea537c2018a6a869b01d40a2921f009e00f499583d1023a0b6c14895c929923c447988e5b1fea40f402587991e990bb6ab58075028a487c5ab8e3b00ee0f4417692790a520dec25c930909820f3c1e185411d360d3422395632a3e40b4272874526f114a60a282ed00ea0f44ab5921f16ae0964183804f007a4cac202805f0a5245e49ce84b70a862bfa294c14505da01d41e880772ad6487c5ab80cd009a4864638803d26560b7c16b8685069a45d4269c54f23c10bb60a282ed06f615042b7834d0d2a2f1a1a6d56b00ea487c5ab804f1c7648646388077007a4cac1e882df069a0b5a176c075028a487c027803d2656101402f82ed22f22f1c2a184d285db01d40a283d100ee55ac90f8b5704b20334026804f1c764864638803d26560b7c93482d72162199c1a68b7722ea18ec31082ed09210dae53b88eb08ba3f72137c26f13a505160a28529098201dcab5836b0d1648b420e44d395f22bd458189e124d6) (q (ReplayFast.packedGroup 6 0x1b402985cd019a032c1e9841b19c62acc26d834d19d2125c162848c99d3001c03a821519d237446a544db800e032c066807500da014c26d8497091a31ecaf882d9189a4a9226dc00700ea08546b984db19d257ec6a5ca8f1d6e40ec7878fdf2aaa4bb263dc3450266499a26dc2d90ea2136c8474bb59dd238f47b58f3c89b703bc26d4425804a204cac34085800e01d404284248a4746dc9438523072d205e3e49502884b2ed400380530b9a10942b5920305da184430a8071072a0e5c01d84b121de070440b4425800e01d4029805f056e01c401d8a57059e273c5e78424929b078c4a642f586620d0c17a41f783ee2a5a5dac007176a2f8637f8a56976b173400385cb07a6014c02f82b700ea01c401d90ef21da2f8452b832517692f862e590ed21de001c03a805f056e065c52b8bb5859e2a3c7f2842494bb18243174a3180660dcc3f1876b0f42025496588511d1521ee2bb92b28c5f18bc0fc419199d2064208ec0bd02391ec66929572810708c416f4007800e020c06947a9869e1d422f5cc29216503061348bc08107001c05b85eb01060d0467c81e5168a0b54168874d049e0c649c6936321663494ac080ad15d216e41e983c7018222c49be8dbb10f64a3a060d16d07265284aa985490d6e138424f8431236e1a3a041c5cd0106093c2f58007016e0304458937d1b76364443d83d3078e4b2c94787630ed608943d487e50fc6373c6f58dd725624bf43d884f104ca098463d487ba6fa15a4764868b1fc103069b1938d2b0a10148ef89c91d620f4c20d887b03c20c7c0c98d6f22da0e4c2a482d70182518243dd1df056e09bc4718ed123f221ea0fbca8104d22a2a041c5eb083a085400380b723be02a4458937d1b220f4c1e3808326fa3b240fb90970f3e05dc3b493db201121ee52e837d26de2ba4572939317c2512c51845eb800e17ac43d90b3015a07941a0938d26c634941a7831919f2390416d90b3015a33e42e585b907a60f1c6a5956f25fe4404338941d20922ed415a4d4b99c64dbc9ad8d4a9c834d8c0f2834104620b3c8a38bb12a0215f488090e307a60f1c45e487b8bd610141e9800721664e3486a871303b621ec6e6d101098212fc25a87bd08d60104614487b800e07941a0938d26c6349467c936f254a167415b8bb115d22c0c0b68a5f160a2c2491a887a8bd70b7c6e6824f0bd636ec9be88b1000e02dc10a889a8bd717ac16f4dcd85be173405e8dcd0bd60b64003938d2b0a076c11882090ea2474425f4dcda20217ae2f5800697f302a42f5c5eb0461292e6b98bf8917b12fca0e8e40847f09ac1bc8bb8818728a44b0826b1411001eaf180071d823562003d5e3000e021616a8a5681071a2c8804007abc60f1c1e98085000e22c41278dbb00fa4df46c885cd042a08c405e81ff1986295c1a782cf2b263b24525928f03f609ac050825d018602fc3cb879f0f521f943b492931bae162411f80830762052c351816d14522fc462187311179001e2e5800685eb072417a872c800f17342028085060e16740038eb115d20b7c18c83251e69352e72c858d0c3e41246a595908b1b5184ae240078b720fc41e985cd010a0b941188bb126de4aec95e857f05460a941f9855b0ea2186439691c50b1a13041988f5323b2060c0c4800694974df40188b7f1d9207ec94787970f3e02fc3d487e10f6237544768dcc889312345258448a5834dbc5744ec19762295a042c251010a295c16a95e2810b578c2e6823103fe330c52b8bb1059e35641e983c7084202f420181bb036602146c5835925be1524176871106024404760905b2b594a961929250a547143cafd5285864a4a141285291934a26ac4b3867b13314a160f1850f221549ae54989aaa4d34b14af0526582ea05dc6fd4e7583b64b140458e749497292c24b525da5f23c72443d13d0182221a8a3c341059e362c1184f3594be2c0c584914715ed29be5378a649d332a1c4e8943b15292a3e79a8a8e99633a64658522183a614ba90fc5d5178948765f18a1b2876300290cd55f1441483e9b18d8a800f04440034bb1859e2ec26efce4d017e377a8fac2cf29b119e639d8678a37746ec126510b832a442c56751df84620b4c95d51d1a3ea34d28e2d189211e4aea8d8ca29296a2fc28cbca09296a2ee2657ca1d21a230325efcbdf195d465615282d8a2f30ff41fd80b3142d45d622293270a924e12445cc0b2726309225dc88b0975452e1da90e2a2371e9477550af84260b4c10750a78e02427e969953f05b13fd60ff8cc29fdb08c41698d8a9fcb3adcaaa903a9fbb0f4c0694b6183fe082c6618b6113d93f5e1a0834306d13dae764928e91833ac41058bdb00aa100a1b4c8c106d24a1241bc5d5106d32ce7b787350e7e32ca778cef10e59204e05888128aa31c542a84f3f8e2a1602573c5d50ba62b9a78cce7d09613c2600592909de344642f24ce5811a253a66bccd708a6339226dc4db0e4612a4ac444dba41a0fc4ac484db2ab93bae4a982b49dcf05c472e4ec98442159c7f64e41a97613825dad4af041d2cce5998ec91c812afe55f8bb49d7740fc22c8fe09c833b9c7784c2b9d763e7a599cf191e123baa547cc25151e13ec2e68c2a957f2afc22c8e40957f2afc7f24a6594ca2cca786c7131e192bee57d8c109e6b3cd427c84f70b9a2a6a79aca9509fa173461f4f3182ae) (ReplayFast.packedGroup 6 0x3d5221fc71b0e3a1abc253436594ae0b3c00386ff0b9a017c29141bf800e10fc03580cd0f6e06fc192865c837f001c21f80cd01961edc16788e505aa0d040368405045602142e6859d0c0222b448b834f097e05b40df8a0109460f4c6b2849506c906fe1a0860102da10142ce83d31aca0d9424a84a1283a10cc90686b7017a06fa1b2c365184e17545e049178682032c066806b03b60d642c0884b097e130438987110e2a2804ada926f1a69239618c82510b02212c12081ca915b1edc1a38215087e02dc00381d11e22032c066806d06821804abc81fb0f361ebc13a82770baa0b5416784050b3a05b41e984971aca0d92425c1db04a216447a047b7800e10fc31080cd00d601b442587b707a637423dbc9050f6e2392425c0070b9a212c18380f9080a017c15b8c4b11c64e4c8eb8a1c90971884003843f019a01ac32ec3d32b7918862e68621000e10fc115808506620d0c127806d109622a450088ad01da1972456c84b0662093c1828f692b75212e48289170f6f09a4496465d878e54c2310c5cd000e10fc06680cb0456021415b81db04a216447a0862105a619742c0c25103b6160232ec1db04a216447a0805f0472076c2028c4b11c61974180871d0d5e13ca32ec3691d3e4ec49c98be48c43094411c81db00da101402f82b705b20d14500811f0266254c120816d1096186e90b8e9e8b03160400d92e1027916063288241050d0bd608980e50c02539c00d87270e320bd4970443f800e295c16786ff080a173402f843e89cf11ac4dd41898312060c85844a78b0234d2217ceab08be3f1498c8f22881b563c16c436594422fa4a278c2686234bb477242c5a12a0e6c7554221801a500a0e8cec904423bb20e5c3592a524b7a08ec8130801039e892833101ce0394abe8304810b001c0e595d3010a31a40e891830aee4ad443d8c210e3a17341ec933309ce145425b811c83a3001c16281cb810a173448d81cb000e1a2c25f84a70ad601d4115806d0982120c0e89333240626c421c85572b9e427a0e8c0070d16106c176935c8397001c042807506220b4c16a8e1d0d1a19cc48d806d016e085402985cd00be167415b842f293a54ec0e5849f096e186c9ae8ce303a20784883836520a63744183824f01f22194625888b0fae238c9c984f723ae291a1b2c2b709d2142c871831301f221946258cbd236209a48cb41d185aa1a3415b807903a242dc28a836b06ca103444541d185aa0adc7ec836910ca3a340e8461b856e4f84466807906d62ac41b2888b082230920e5d333293a50b4029837d00be2acc25c95f50f624f84466844b076a072c31082e10cba108c30d8725916e10446218c1328962a5a30dc61b189607dc471852f266220a497687e90745197622584950eb219747768ec903f21e744218de88cbb4bb44ad8f0b1e2e3b3439287b70cba275230dcc4b03ee238c65791d7289628b2217c91b000e021403a831105aa02dc10a85cd080a39dc1e983c70836127c25384b719c6186c0b28c4d24a228041278d3d25ae10bc9768a311995186e15b807906d60d94445442f9a7a335c84b8b328623021400385cd123612fc253849f094a126403a806d042a014c260844b139e186c1678c85191202ac671865101b60c4448e84c310ca3c0476481f925da1e5c7e78fd51002181c21747d79c9a3bfc44d8f44862332240f283470982112c3eb932d1ec20b8418c8865115a0c4476481f925da275a30dd333293a001c03a806d04560b643a882b50e5a07d430d8c411a6a1d6424a83cd0a06438c13f8b072a61273e02980cd01960f4c20d849519c631ec945926692b74bb478e4725a5da3c2c3928ecc9237001c5f0800700ea173402f8a57059e148e21f848d92b6105420889a4887f0adc0b68f6f018605b421f823f28c910fe4d293b1132d02160428007087e21ec61095d30e4601d4036942d07b212c40f580850b16001c21f857718d254542e5887b171632a428282d8887f021400382c597c20472042c007010a014c2e6807500da0b1421f942d091a1a2402989cf0a4522fe3dc8fe0915b3e6c9768ee089b751ec77e448da4060bb43259033072d10fe162800700ea0214036821500a6173406585b907a60f1c20d935d19c62acc17691b712360b542258651149e10fc779848f1fb20da421888bf1a7a4bb467e443fa4be44945ec8f31038622fa162c00700ea021403680530b9a0b1426d82d5285a10fc225848d20662f6448d93c7115a125c46683cd0a1e338c9878651049e09041b48b54915b57c4890910723065702246d5f515664acc1e683b50a92112221fc085000e01d416285cd00a6085403684db05aa4ccca1685b90b963874347834d091a22b45ec843f14e3219480c443f919a0e248f3912f0ab610fc21248ada66602dcafa87b115664acc1da81e10a92110475e83651f76093c5da87b9a5da3c4226dc085000e0b142e685cb0b725274999807500da50b426d87b903ca321464487b101564d7467186510af653b23dcc05300ea0b643a88f3718da1cb43dc8d4114e22c1c12844dba93a4ccc03a806d285a123426d81e5190a32243d880ab26ba338c328857b096210f4af3947289b701b416c87511e6e31b439684db211e22b448f44db83ea014cafa8ab3076a109413f8620891b01e493e930703c200843d890eb0e263c62162c00700ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a460b4aed9cba3c5c821915920112b1e1a093632b012b0e8c594c523c12a9e5768b391622326459647678abe1d9a550c337065a143435591ec915f0f4412a426da45222ba130c26d04c126465508aa68baf175c0704435803610d45ce4669a3e219a24a0cc251442308c4a08c0a931b16d44fc4987879a10da4afc9871322257ca1d898c8db305b44f98b6b28762d721b5c6d906d52b065b88b6b14e619ec5af435d86ba0d7c7e14abba41a3bc2558c5190a3a147c6414a6f98e23712534ca6f14d22d0a548c3d1000d2a1687a83308b5f16bc6f54a61908e46a2527c3d1147d29066f180bf1ca128fe2e280069467446410941598036056412641d583aa03224bdc7131e7d17462e88c108f4b544c95386ac85fb0bf43d2897a894308345ed90e327150ba60a582e884db09b4a79426192ee266c1308992823312840b640c5818a377a072c11924fa0392518c5c514ad28ae1e983c709c11e665198a4085eb09fc17a404b8f32012a4f4c6171a69275e18d91c8939f0d049db49cd83764ae24e5c54d139925b62ca94c292bb07d4a72495b83e6551a47ec2e5028623f249dc7132ac11aee029953486071cc435d4285850a0c0a496c06d2a6124a628d8d62802300442fd491d8e9a560a48dc1f12a45245e0fa9524876715ac1d948e583b6318a275c96d09d62b0a457cbb3175613d453d48ad915e228e1048d3481b7036c2a084448e4b1c945608ac709da2aea42cc35506a61c5492a46218c4214ba425ca611395211e0dc81c119c915462a8809c906b031c0bb81751bed08f603e929321fa08f240bc03125511ee661881948f6f02343d7c111021e0092392ccb109f613bc655470f95222a5451589d084ef09dc54246c3a8022db2063ce7b1eb205cc71040c5818e03146cb40e581ca12d234eca6d05611a0e5a08b11058627a232ec591106a4592319c59122ca530c60388348c4307644ae461b93e62daca5a8b5c80973f1c0258f24894f129c0b646058e2639f22e8c1dd133516063d2852386d23eea279c7390be112ee10482b2894f2ef41648a0889432a2c16489d082a704f4143408d82a6023221fc3ff07fa178c1cb442f986e303c206c26917850fe600a950086cf55ec11841bf837e11742278ea486cb0f54003434b85a65362039c05100e50c46758917885eb4134012427984f200bc01a8e0e84f339a40188dfa84ef49941b341cb837e404422b8ea8837f3ab480a84512045039e75b903b08ae40aa06dd32702ae45d2042d017203a113c8074007800e01d42e680db010a0d0416a920306ca32a4073834f0b2d039e04285cd01b60b54325834106ca0794003806d2406184c2ab92d3250a112c2b589b10c4a085402f859d056e094411c884b050a072c00d80ab2b9e0724202811f01ce0c447cf40e782da37f430d921f108d021606d8007042a02142e68a5701ce4f840df80210aae53fc90192870d160b4c34486830896143c8e5906724be255445193fd14021ee469e41bf81ce295c2e680db04ee4f84003824f037e1a2c3448279293a31042cb928684f331340f0806b00da032c1e983c720ce54c40728d7324cd09de0f0800700d601b42b5822b03b656f466a89290e1e0394244801b213e4a1c970868927c2165a073ca5701b602142e680e7049e0cc4310933321ea389c90140e783b6001c52b806d01b602142e68251037e1a2c16986890d064ff406680cb07a6106c17a858101ce3f5c1b4824107f2165ca4d89f5250d06fe2b5800704560b648539203068a24e420d87510b2d039e7de8b551d1e116c7ce40db800e08ac10a80850b3a0adc0df8365016e036c16a80bd281a516c1a381d102da21940fc87970f361e8c3d7827504ee17549b58ff300963cba06dc00706ca06fc0e88215010a173402f82b701b6527499980e704f20c7c8c1906727fa516cabc81fb0f2e036420682d30d1a3a546be945b02ca07444328eab1eaa312c51f80dd11c64ec4844427981ce0d940df80db1272093c183800703a208ac10a80850b9a167415b833127fa516c6be957903f61e7442182790ce60b4c342842f216a12d421f844b092a1f3c27486330a661a7488f834b182110fe25c93fc885f19cc0e8945b2af207ec3cb87a31afa4ccc9ec83050e3a5034217844b12761282217c71d281a2a3c43285151e8a3cb4445825b085d09e649c9333293a0b6405e957d060a0a84abf40e786ca06fc06d8939000e01ac03681d1045602140739107063e02ac42c93fd28b610fc25d868504f110fe0b280b7042a112c84b92ed1c7d09e693e827881cf0d940df80db2666093c003806d045602142e6833102261d64182919d0042039c38e84f305b1036e1b281bf087e036c930910681b70d9400381db0b9a02140df8c3306d222a421f806b00da08ac10a82510482194406d8b0706021c6c88d40dba8b607446198d7d03f21e5c06c836905c2036c13e957912723f5c3ce884327fa0adc16c86730d1a1a1425390b505f212d439685d10972112c24a92770a6613a43e78c7d0d3a1814361851922aa2094419833d067e2ee2253cc3306d203dc1fc8f5508461c9221fc1bf010a001ca2d81d1042a35f40fc879701b24ff40ed836500da08ac2e684a7220e313400c80ab20a62a6440b843f25bd129e61981db00da0da4089875905c222a418080db0e3a09f4a0684a190ca) (ReplayFast.packedGroup 6 0x154c00e83c095af2b6c56b8a5b172e2fec56c4c57aaf256da623cc4704d24b8a317c5670c5d311e0a18d2697f312e45f4c66529552f3612a825904820cc25d7c14310c92aee9c88f8a94d33b6c9768f6494cb24248bd833493b329a453249cd80ee2c7237bc14312ed18ae315912328a91a9639682a1242902d602680b48a670e2425941d183a22f0a040c6c50a66020483b458d854a2fa21f4ceb10b190d9e06980598c360424921814315220f4c02c86a50dee1aac1b383e91ad51a9602c861b07a6050c548810924860d9c1f487b286cf186c02c83d117f1016602c861b02120b4c35286db0dce27340f0818306cd2736084861b0836050c54882d324862aec11846a58c36050c548810905a6490c8a889d9066d186e06986a504b210144e681e102120b4c02c80f9056e4d8c0ca84e90c3527364e680d2957308c49b79100939b1a9402c810900f242a492182590f66106c118936f015226362408fba8d4b04244e687450d4a078402c8183031e31fc1699355131a3fb4055899d0a7a33a486949cd95720424921832f00b21a940c7818303c231fc1699355131a08c47f680ab139a267429e85470a9249cc82d83df27b20f0255cc10900b21a940f0818326aa0c7c055825528923fb2352c1092486016403c86a501a527660f08c7687d307849b18194833b1c4ca6b404b833a0fa46d58f4d25da012a42ecce3144e075c60841ad88222172084c1ad00b2034c20d83d104624dbc8bf80d30836050c548823126de07c41e8899d02122764541c4e72201276667e82d8933b4e349b181e115724d52084c23126c6346c89e810920a2482c43e410984624d8c0a181e523ea04248a3498d8a9a31da0d6c1ad131a1b660698405059e08c40ff86d8931b06b40f280cf01564d8c4c647938f2643ca4c6cc19228d20f623e848107bd06b60a19423035a01640a1825900f23c24968912926aa0c7c3a8898c835b050ca11823103e24e349b180591506016406982311a360b64152841b0896050c05b825904aa2f445ea872d0ea21ae419093c52ab209346ae84810b0640f44ce85ab107a210c4ce903f13b206b25c7c32504b116662cc8248931b08c412a84dd29ba2632541cd6f26aa02ac3d7498d8e5a0a94a8048fd979a09a462e48e991d248ac54148e99d1e38cc0b98fb88f4f2e3ca0d8bae89b323a413488fc8407080c12d84d90f4d016602c80d292e354cc1ed48a18ada001a2bbc6e70db626320e5c57712e106fe0df81ca80b3311c62b8c83114201640a1942319fb050c0f290db22a231da623cc47059e320c1fc4c47914233f4641823103fe106ca95936326de311c9218a7f222e35ac0544cfd87a20162671c1d903be2872450c0590286320c1e9823126c6419c20d88a1059e0a9414e83372a7a2f4443e48a180b208c420d814319060f4c9b190671576079463b88a102112aee0f88143066e0b6437386db21062aea641c05902862a4263bd20f04612e5681e8c831cb5092e14f824b039106b67298f0722b2400a02cc1ad059e0794920823103fe01645ca816c988f101436c4bb78cd251b25cac14316ba2db4a0489f280b306b416781e504624d8c067825900b213741a79500954b199465a493b96b62e541348bb6835b06b412c83f88e1f2eac27a8bb2892712441e78492835b06b41fcc143284506b61fc81ad0d4b0b4c183938d080a0adc0a191df0be6106c6d98c1d27264e020d6c6a505b20fe40d68231271a101420d83cf26de57248f88491206e05b4211870f1d7205cc72d46a584620b641528209040e09549c6857108364dbc88093ed11562a921fcc2550d4a0fe236eca950202289a352c231028631da1fcc6dd23be0b4c0d683f904aa0c1c9c69363080a0adc0a1841b079e0f0c352833105e645eca9d91a91ac633f2352c909146e47b465a8bd50d4a12e400d93c08dbb06b41fc8143079e130481b80c1207e117475c41ad84aa4e349b18231028607849aa832b062602ac26e81ad19c6151c6c58fed054a1ea439643f98462311c1698255028631dc95d825526c6365c1fc82f32a7644021fcc331258a1d1463489092ab61b741fc893a9b2f050c0604c4784aa08c40a18c4718ef106c5e84c4784620b641528255188e0b642b881f102860c8412182f30ea23962623c331258a311a53ec497092a127c9924a7594fa29d25efcbdf18ed36462518e069ac72a4c5884d4b86021c6cae893409a83050ca1c416b82da2dac5ae816b13e533f66d98c1d217a4e02674d065272e1bca672c5130329338e189919a99af1c5438e86f499970bac0a94cbd8ac646147a64cb18dde31a2657c69514c6193a641cc831e2132ae1e882589933356c1cb41cfa8c2073c1cc4c83a2b2401a26ec0ab09b92f0e5e18e5a98f7158c5994c718c562c22634c5cd278a0f7a631d541000d030660580c1184d31668c8909c94fb44ac53e4a7f8f6602a253dca7b09f213dc53f4b5396a62e8a53dcbb309fa29ea620c6f31e521bea53cd23114f22eaa17bc27714e5092e04382f704962c32611c6050969301e23280f697d32f443964be19f063bba1c8c41b07212f6e32e81c697b34df4458928f1b752f0e7a5928f1e212ed60038254971756149b187b096870f04aac4b418e361c44a384b3996c62d9c5ae8c9916912a7662c8a9d09ea314a599cf1b0abe3c72588cbcb1886)) (q (ReplayFast.packedGroup 6 0x21be78a8eb1081d203e510816d0592302a3fdccd72b351ec689193a88b4b158c2d2473998ae0dca360c22f00e91966a8f86f28c6718c497f45f780624adc9a74449842a01d491b43918d16481a052c9f303b20e445b6844908220292224c39116da10441c88b6d0ce64e444f98b490baa0cfc15b86590932076439d851927524a74412842304d626140f283530d7e2dc4931892916be2da418d843714e60ea448683b516c50e4639d89f30ce6049c0a189850a3227cc2098065248a39148d682b7272252dc5a48a73067e02840b3434d802e16f4a0743298f663eea125c5d516a1005e1e9801680b318cc125865c802f005c2b6856b07f20d040f280590b1a032c74b83530d7e125c19a83c722f629cc53c903680b301641fc874d068215acae885050e5a199492180750ada14f41c8910080b30fe42b5856d068201641678075206e3f8478894471d764bb202cc40505b6016402f915a83070d141a682d8802f16f4a1183d30682060c0f0854513ae11240c9819506520f1c00b80cb00ea47648b2892c802f0d044ce858d18ee005a224d36306af313403a41838b7a15b42b5854107a60f1c0c187b10d820d040f184210e7206e40ab815106ae47f42fb8053089245dc2014739a1621ce23d8c1bb0366013439cd1fd0325060e0c186c18b7a26220c1c5bd0ada060c4c18bb12201060e2c681830ad619fe34a8aba830715ac2de856d0a8a15041e983c703c60d04210822121323db40ab818306af125c2238abf16c9060e0dd803b030601c41ab8053222517de01d94048bd70cd4a5b832e8b1b08dc58e452b832e23a453944e7a16a493c8ff44dd8136496c4c44135a3d204d2177c2ef06690b7616a82dc897b01d458e42bf8d220afc2fb446ba7f2102421dc80f288505ae15b83f9059e05aa1fac7cf028614ac3d388e322aa20a43bd9225024a2d2c5ba826916f90fa61fc82b7059e13a40b541d1863e466a087c07501a5005e1f481db0096079403a83590e9a005c85980ab015a30a44ae80eb03a1005e0f283e900ea076c0258c5d03ca0fa41ac874d00ea005c087846a87d3005c03a83e907ea043c21d846b897a511a21dc07503ca0b445638ae887eb01d40f280cf002e012c1fa43e980ea079406780ad0156005c02583e907eb220c61443e992ba01d4075810f2b8e2d8457441d1ab8e0b6a084c075218503a6235927c802f0424074868b05a21d3400b840500ea03e40f282b703a206ec0e080af06b210ec25b83e907e910ee0f280f90682050c25c87b1154e12045bf83f519f22784587806f146a2e443608b4683a301d485940e98212012c25f84c105b6139c758946103ea07443ac401780ea042400b84bf098212046ac8eb10096079416d946103ea03a4994401780ea042402581e50e9a1a2c21d84812536356426e8017002a4ca226ec1e51fde0e4a21dc2d10e9a03e415b8079218e0fd60a189dd15b62b3456c812500dd04260848aca83a301d402581e5021e3172084c1090096079403a81d107ea076c5a283590e26440416d85eb1a361d644a98eb105690fd60a181d1000e012c1a7832506820794300913d00ea02bc1a084dd2aa644020e8c07519f20744192831901a610141e88db883a301d465580d28213012c08483e903a2109c12c43e9864a01e20e8c07503ca0d040ed83590e2644049c6936321d62e2a084c67f009603e415b814313ba2b6c5698adf15b21ccc27b841121a252d456a8acd24fa423a037c41100dd012e01d81e50212012c1688ac715d207445fd804b03ca0b44084803b06824d8c9c68d2501a6101407c82b707d20df44ee8ac915a2296c5668f87039a049443787fa87d3012c5fd807900764e342f981e502120b441a093631a4a05020e8c1e500961d341ac803b02120b4456383f517f6034c2028cf904aa0c6411c8ae918e5012e08483f517f60d0401d936303ca4e3469280cf0016050c025825904aa50d426e82db069e01e418c85470a9e1634443803b007e2a0a025c3f503a204245fd834100764d8c0f2938d1a4a00fc005800907d22ba48ea9383142e151c03c804b139e2d0a1f4c3f503a204245fd834100764d8c0f2938d1a4a034c202803f028602dc56e8adb15922b4452d873907d20df47c387f9104a488456c43e995122f621ccc46b00f10746084803b001600249888ae91595012e5fd83f502120b6c025834100764d8c0f2938d1a4a0b6c01d803f001a002c004807903a222ac41e84bf09ce0e541f485470875074605b944703a1012e148807908960d0401d936303ca4e34692803f001241ec23b82ed211e4e0c1cc8ae9009504261a0803b26c607940049243059e042456b82ed228d2b5e1a090db0e921b5ca80823087eb00ec01f83410286001c56b924302120fd4acc4ad795ae050c01f800717f60d0401d936303ca4e3469280cf00f20b6c63f915125aa2a0a63fc03b06824d8c0f2938d1a4a003c006814321b61d2418e86db05963144ad34ad78016050c01f80070076482c5fd834126c607949c68d2501f21d341688359158e0c1c63f8ae906824d8c0f2938d1a4a034c0a183c712122b5a63fc03b15d20c1c0a1803f000e03e4502833520b64f6456b4bfb807643740888bfb18ef0d04921864b02112fee0a1803f17f6001c5c745eb821e04442f54c5d9852033a5fdc1432bed2e5e238927c8aa7) (q (ReplayFast.packedGroup 6 0x63207ac0d101a60a1436081ff00d6469c49c824f124e02b42c881f301ea172c0638209274234d4583861f053d031e0b690f9018e27445439409152d03d602c8285015a034c36091411abe547c999824f03e6172c18d83cb258a4c0473a830105ea15fc07a940d12610c6e069892711320f6454f8baf2672112c13b952f20d23a02142c24f015a228400383cb07a2034c08791a706f62d2c1429243139e53dc18d4285800e0f441e580ad049e2d2c14287110e3a435444c831b975e09dc0fb42859142001c068859107a2034c087806b015a093c5a5805f234e4ccc1e582b703e60a7c1808285160e34d41c68baf04ee2a6c4e88a8729522a5214fc10f293a07cc126801b2b9e046c3a880bd0e5903462e680d0831b4aec7364131a09e156c104828a81a30164068916525ce0fe2063c835018e38ac0b88e8681a303442e686e500b23f7403a81310456568a098c0750d820b4c1f440d18b9a034208dc6050b9212fa068d1450a1a4a7c2c882490de21974056805902360f5406890b506d62d92068c6e50b2207cc391866d144902b60f08591026202b40688fdd2215034609880ad03c216440f9824f103e33c4a61800b002603449008dd082631644aea8019049e459418d9422815b04c42c884b9015a0632098c591001600ec9058313049902b60f08013015a04c48dd418d897207842c8818d09460a7c66a8b9722150a7e2c8824f19e215520c6c1f31862109c25c930903c2164414f824f19e2530c900818d20cd0a7e21384b9261207842c8910b031b0f4c0f0859127c224e406a84b529864dbc6d540598b2207cc2b5880513f201d40368059038e0a7c115818d0e361c4438e861312b615fc7a088f1098e224c0f0801910e61adc93684b90482299a263c9f9100a01d402c856b0b220a7c115818d0c26256c0f98f4111e21c742bf8b190d36249c44b8baf12ae131a515c1f3249e4b147da49578ad6184c4ad91b70c2612dc90144c78f9e18942ce84b9090611a462581f704ee28ac5888a93098d225e4fc807500b215ac14f822b031a184c44b88f18c2643dc901429f8ad601640e389f900ea01ac6d583cb07a249e498f8939053e57d491184b0831b27e40c683cb07a249e498f91c5053f53dc6ef418d900a27e403a822b124e07fc661856b00b2164403581f3031a256c2bc857f1e820a7c94392030bb223c428781e12b7923c60ff8cc306d20c04825956c853f15ac0c6895b0af220140ff8cc300b24a1c901844b0bb22d520c6c6110c2a185c2a4880513f201d4115892703fe330c2b580590b22071c035806d03e605647a082131cea30a41808c6d036250b420d83d312ae49443a886870c020da47d2405993f220142b5859103e61bac02c855b1c76185c1bd8c6917b501662e6856b0a921b7c369911913f220142c881f3253e36e46ad8bdb04923704a61801b0d8253ec02c9597031a0a7c06688f1183e377e5d790189b8b092400d828a93f3034c1e8856b1b8a071c36f8db90da64a7c2c881f30136545c39689f912b615ecab74dc59b8a08dc4028dd7924e10726e2ca4f01a536e60f9856b0e8a164436985c9253e4cea6d5c0070d81362e0f2834100ea2ba49b193829a4f307c44c4a258b8e28944fc4cfd8b161792674d36f0d81338e9b7822e99af12c4257857b072932f668d895c99573c042b48fd2992f3b549768f5e9907112c7b84c7f84b23fa412a438d8bc622641c6940f0bc622641c691b925b50e362f18899071a4664af1438da332178c1ff80b107f60e3444c8c7f0afe151c1188a5700e250d401e800698ff178c44c83fb0afe31de83a823498bb3634003835298170fac9ae4ac9966a421c564418180fe3d340c085850bee13d465e44fd8ac202fc1128b37212e4bb43cd84fd29212fee10a807497e7177c8ed4bd9871225525ebc5051cd52eb6adf82d8972351dc78b4a0b832e35dc17b469f8d3e13b488f49a9941626a25c5c1bb0366064a5bed09d122e3c5202ec56b00ba15fc1cb84a5257a07c4343920d0ab6185c9614b7189064dda5b4c6151b21299e4a78c228ebf1d7c5334b67846e082a387d2290e1d0ab695d95aa825f04bc1564b6197ae325a10fc21500ea087a5aed2c904992d465008ff50d812d2e240807896870f3c1ab925081cb2d0c240837b0a7a4c2407284b8968f2eb4ae18bb281cb00ecacf80e49687088499e4b0fa71a0ad246cc2610286236256fcc3b0286269238fc0330e3d2b7623284c095b72d8c4c28b5d16da44cc5b34ad9a14201fc94a496d87f625b41fe4ad787aa17ea30dc61b05bd2b561b3823695a742eca474ad181de4dea566c15b088d016602c81c6959300c4965489788f6193a052c16d16d602945b3415d82ba44323c5c89714bd1c5e35081cd029613f43c543b1a1361e7c3b487970fca00c42c2807f0762461c04c84c30e2d2a9e9fe935d07412a6678684ac950704cc95d4a7f88fe4dda53cc03f09022a6252dc2210239288601d906a93bb05cc53949d7845601d24e7c053096e57d4038499da0924bfc7b04935856e050c366cb5d16e22dac4c286cd13e505166de8983021e45444c180752b0a4d8c20d893502891e463c88a7e926b14440f29382828b16740a28ae915b62b444538ad8921b1644a5648e98d420c3484248878c0e18247ab41998e5a17645f98198910701fc9a489352385) (ReplayFast.packedGroup 6 0x17fc52b421f86820a3c6c6821f2369091e1a0824704b63634147c0752b09096e12383412846096c0c18cc303fe08c41bd85450a7e00f421392710e420d0c39587190e4e0d0412c949d04aa0f3c12693531e121d6212dc183198607fc118837b0a7e00f42138341048e0d0c4c490992335091e0c1872b0e32317a10fc72b0e324cba10bca3f04a9060e0c18d3d06861cac38c83450682096c6968d13258a355466f8033043e459412382451afe17e42a7801b0ac20c244c4828f016e3504ac28d191656049402f87a7042e50a210fc18304b6344c66f8343258a3554696821f04b2342496b94071a4617da184c343068a0d045b98b7506120c2c4414835947e096212dc239030609446618343036a06f41a0825b169a2d3c6968309061629cc6728b5a842f0d046a08cc3068a0a4c6238b748307330c0ff8341106a060c10f8d7316e221ca0c1cd091a7a361441a8cdf198607fc1a08923042e1e7c3f088ed1af2060c439c22f11b1060e1a0940b030520d66618d3d1a12085c67a81ff06860d0441a8d8511b208bc43983310dde1e546bc4873a0c6439c6b948359a7a34249f88cf4903f116c97648058c2a4a0a3dcc1bb02ae46823c8c0ab00ea276c32847598482419a39bc0bd13591c3e9b1906687fb204c1fe46e788e64c8a2c4c58921e241c46b046e58d16562a19ec33d0cb606da0bac6e502ea05cc71a46e59dce3ef236fc3e107be106493d46b781ce1174228902e8d3b531caaa845b207514e6363855f0a711a264dc8eaa887710eca20467f9e6e0ad2336c311136d197699c853d2569110e3448750877b0d14221401d803a0ef20aec1db02b906062b181808c6f1584850461f8686565221ac00d0869181616980748a6719b429945f386da315a02ac0552a6d16062df88a086bb0d841ae40178286005a2bed3091b6915de23f87368aab3fb411b434b869608da263d4e90d3912465d8823688cb477c11b42ff86860bfa221c6df284d0fd636991a2877b004c1de43e98e6a24a21b5c1db0f710d262b38a5c863707cc7a042f9868a225217ac3b52b390a7e6a691ec84ff19048f642498286096400b8250848331349b141c791d2458439440d183b62d0a063c2590f6502b6860814305ca1d1c379863d19dd029601f8475229901666cc82251c29005e0638017038e034435f8241018e005c0e38249015a016406880a50d2a026c04586e70db616449d1929f03e615dc72c959d2a8a2ebc500890b1ef5029634a929f03e648cc2bb80a48493092406380ad04fe377c04d88cc84ff005c1248059015a031c2a88ddf1b825672124c0ad0482031c2c894c3253e0f4c066921b1d2e14aa068c0c7002e071c12080ad00b2034486d83f881a34a7c2c881f327461b6c3738f7900ea01ac068841b1402554c1248bb705b242ac8b2424981363962068c0750b2207cc3738f7901a2524c49c82d92a9e31b200bc591018e530c05680170492441c2e38c85066d092606380ad002e09242c894c31909092606380ad0a82090402c867f00ea09242c882d32ba245946e293508493005c9998075127208ac2b681f307d20b6462483d91a96022c13f8650848302b4063859129860904859929f00b207cc06781b103c2313caa185c70db61b9c124915d01a6002c009801b08360f44569955326d2110c55f8b52850b0d9c16b4241818e1644a6180c7015a164406781e101a60f4c1248d1b0a55031e12780c701a6293c02c8927083a03deac28ad4818f172c2e6824f015a016403a806d00d603dc20d83d107a62a4406680cb1b5656f434a892703fe2f443a88cc3048218040634241849e249c03a806d0b2207cc10489171e82160448d40f780ea01ac03685cb049e02b402c859103e64ccc49c80f72a9e31b45839049211e09046d5901923124b14a7b8bae84830f541bd92510eb2124207bc0750b96093c05680590b2203dc3608dab07960dec12082d90a0a22646ef424180da07ccae790d519521c4c3888715086a44fc0ac40f780a240645d780f5a2764aeca0640d18b22436c18e8246815b02b42c880d101ea45946e080f722f6090414293bf02d729cc387805f056e05ac92182d307e90a1694f8059121a2b540f28b568483164407a8249002603448a88dc1038e15b407b83d908360e548b2917b010e006c50280ad00b2346c1208b510d82084c09991ef0971090648681e50f2103de07a83d30b22530c642942281eb016407a83d5000e0a1411b822f00da01ac07b840512722ebc12092bb2312427458392c51132357c05e4241a81a1c8c6af93ec81ef034407a83d5000e02b41278285046e249c0f9829f1f5e0da4120865101ee12e428a843d130d03de2c880ad01a2093c07a83d5000e0a140f98237124e08bc866829f1f5e0da41208651127207fc661806b00da3d0423280f705f22c1ca80913b25761d4446685f316520d246d9429f87a603d2142c3d3021d03d607a824f050a375a0c6c5cb0c6d03d6142824f01a202b402c859101ea0634962824d159e346c11b89270d822d440ff829f018e04cc25f429f86d2547c2728d631f79063614280f5049e249c05680590b2207cc1a18241046e1b047a0806d019603345a8865103fe246c74b813d12a615f4180951d018d03d606982850d82469c49c9333049e02b402c859101ea449468d8759049a0c0438d951f289a)))) (q (q (ReplayFast.packedGroup 6 0x2aac080817b0f0e1dec09d806500d226d459681432486322c633826917a50a6e6c383ab0a36146420d829b0a1630d214dc6c7034a067c0d48519144e269454a829b00ca04043bc4459870e0eac1e7851f072f341c84d87970fca0ebc1cb43878896361c1d5855f0a3e1b1422c844f08ba0e1c06d8d370786155e4308d4e870f1164362855f0a3e34e41e188611aa1036e1d58d870d8a13a42af851f070e036c2ab83c30ac9155e28f83c324e6150494188611a85036e06d8d3108a60f7a1c3c6c50abe155c6758cff0d8a00c49448cb9166e1f9c28f851d008e08941c385371365155e1e185568acb218467645578a3e21846ab44ff80fe147c28d88191989114e24f83eb15610eae06d8d80872f0f0c6a940db91a634fc46187dd1996361c2b283ab0fde112c229845909fe1fd46b480eb11923514941849f0a92155c1cb80db13d923261ce8755a60e330227fc8db09fe0f4c46e44ff8a3e146c3ee83ab00fe0eb43fb876b1b0e15943f784530066230c1e988c919be4abc46b816514410eae46187dd11b623446c388cf19920eac22c83d319b90eae28c83ab19ba11f45d043ab919e147c28d851d0a32232c3ed87df0eaa1f94400881d075a0eac9f584ff000614dc66c86b9070e339466848c38fba234c6c388c31a7215946b887ef19b5232e97e8ccc91870f4c46147dd91b6234c66588d11b0e334c4658d3319da1f741e98d528fbb146c28c88ed08b21f6c3ef8801103a4fac2808d4f02ca1f746a1839d1976288466747dd8fba116447687db10024fac6a786b911963544672d283093e1524a888a0491b7361c66588d311b5331628d851927ad236e46d8ce119e2146c28c8ce51a660f4c84a8d53198a1f7a678c45f08ba0f4c69d4ce599ca15943f74ce58a3614641e993dd19ee34ea662c1731989236e46788cb11b6159422f87ee91a7332c6c383d10ada233c4658ce507aa234a672c51b0a324f743f9875b103a339446e845d27ad3396939847508964fac4644ccb878e23523eec51b0a3223b422c87dc91a3361c46883d1119e0f2c4658ccb11ae337e03f93dd210e4bba665c56d0a3614641bd83d508964f7446987f30eb620749f58501119205cc23a88dc91a3234446a47efa7ba1fbc9a548d199c228fc6c388d11a3e0f1c69993dd19ca1fda468cce1147e23446658d86999f159401983730fb61f949ee8d509997159401983c706e61f6c3f293dd1a4200cc2b283c706e61f6c3f187e50f424f7466f8d0091a3361c46888db07a6361c4688ccf089634ec22e844f19d6332c69b4ce58f4233fc66fc56719ab088c9a74ccb81d6236c1e38d3300fe4f743fb876b25de4c1c65c48d188b223444698cdd078e354c9ee87f70f4223dc68348d191a20f4c46748d187a6234447b87970fca4f741e688ca99871e8441047f588b2117c6794637875e1fd431b4c9980fa01fc7a14c598a1e142c62c84b8992b48b41604c79800e096262fc0530239315e1e3808c83230784626819098a3167438c49b38ac646140fd46b7936608ba2c4ce791d0e3a0c6fb85891cfd039e35b80e71d8a113c75747b98c4a1bea0c1c1830f710a160c1828496d3060c5b44c4f830651425f9c18317e52b460c18ad09893060caf6461b8306186a0c4c1830311311e0c18da28333060c0cc4a9983062a621b3c18306cd1a960c186a49863060c64c4bdb8306332a5dfc1831b21054e0c181528943060c2504191830606425dbc1831de115560c1855492f3060c4bc4bb1830638e22bec1830af92e6e0c18c509733060cac44b0d83062c325cbc1832b6504f60c1813c830f060c0c34b57830656825a0c18316812d560c195dc8b27060c2c945978306165a5a7c1832bb127d60c189f4969b060ca9e4b2b83062e62500c18314012c1e0c1951a85e3060c1784ad58306556a569c1831ea52b3e0c19552957f060caa44aaf830654ea54dc1832b011aee0c186ba9523060c74b4a5d83064682512c18322d9282e0c18d5a8ab3060c2ac45d9830617624fcc183242927960c1920c9373060c4f249af830643fa4c3c183240125b60c1941292af060c6924953830635ba498c18323b524a60c191d881df060c077491783062e6a486c18321611a9e0c186a691e3060c55746018306180237ec1830df91cb60c1872c8393060c0e448cd98624d7a450d3430c9513ae275923107ae325427d8c92912f13ec0e991b3219605f2184c45b061118660c188ff0c31225623f8c048597060c165801b177d224e0e08c789107060c6d1824c90e7060c8b4483783ae4772403c9af15bd07360e6918e85930b24a7c475997a208ba38cc8250f8a1c623abc4b718b11cae25b866524091c9e16791f28b87170cacd472183064b3238cd0a321b11abea3e8da0868b060c7be4343a58a095a1a0c21500ea2ba2187cb1f24b50c2e6e0896c82b3076c2ad824d0d5e0562184c4591d890a3e2028a0b0b8a26da123c3470f660c1c124421f950e2f941878bf4838b0bd41da8806838712dc4aa41bd867e20da0dac07f0ead060e66181ff043e08bc0e181bd036a0d040c1872b038a0d1416c925b048e455c210825b8786100a123c21f234a330a0e1c1b507a2060a0dec1bd036a56140c182471ae611e4240906708fe1c6439083d10de64afc0e18b51043e1cac393834126fe05aa0dac1c5036a03541a0872b0e32) (q (ReplayFast.packedGroup 6 0x470428c851b025a03ac55b88d50a3e321c05280db0836270c5d584191946038c1b6815107be1b842e6824f07ae34446a9826b2a31036e28d8519025a03ac55b851f190e038c46a80a519c2106c20c89c3194609c497680db022a05cc67340db814a04b428d851911aa147c643841b13861064651827125da038c06d8ce6822b23541e28d7a81b7146c28c80eb025a2adc670817102e6235403487070e0604542ce83d301b634ac42286ed109a1b4465341158a361464075812d156e33840b88173192602941b680690c4a1c1c381955901b6329c8a9884481b7146c28c812d0a3e321c46a8ce1014a00cc08a870d0e06106c20c89c3194609c42f892ed01b63402096c8d50a3e1464096850302aa320420d841916c226f20aac0a506de04b446a83c51a16038c052836d19c21aa43cb87e527ba355a096c29b025a235428f85190836306a096c0eb11aa02941b680690a3a14640968421076a0f7c2b5815f14e62e9c5a0815109be055430a84310dda191c2e786650e9a27920afc8d5084202941b683b507be173451f806902f6112c224815e82f74a1ca71861309bd057e07180a519c24bb40c28ce682ab038c052836d19c234a474886e109fe34aa0a8c0e319c205c40bb8cf2825b14644ca40eb81c6235428c88630836106407583d3025a055c0c981e3132904b607580e311aa0f4c43184190836146c28c8ca3138609cc63795fb175503ae46a8165025a0f1467080a5006603ac6ab412d91aa218c20d80e3014a0db428d87030a32464c1ef83eb076a0e1c4e1812d235247c46528c5311222932096c51b11aa218c20d8519076a270c20c8ca3070e0fac1f680e3032e0c1c8c9816519c2029401980690c4a0454386870b0e0e0694381812d02a20554630815f194a19dc42a885b0f8a212417384f304d6161c11e415f8cca1a1c25b89b9096904b628d88d510c6106c28c89c30832328c071819303c609cc63740e381c605ec09680a506da01a430a81c3088a218c46a841b05ca01e430a850b02ae0f7c2b5818b07664154829838902bd05ee09680e3038602941b6806902f64c4c26f83df0c264a1a0bdc0e3025a10dc67080a5006605ec075812d1aad05ee071850909d203e446a80690c4a1c1c0d2819f0e0614641cb817b0f061e243e2886d0d9e3194173823917660f4c12a43978a32300407185190a120c3461f41c381c604b446a80a506da01a428e8519091211dc24184df09c21c6c38881af03724814558841b083215d44e08c9f168209cc51f933481c704b446a80690a3e146c28c8c8701c6106c20c8575194601a428d8519138649b428e8c9d0906423c629851f190e25445268379194a18ec5ec8d351755038e28d85190a3a3274034926d025a33840e1908f1aa2359c82b80e28387146c28c851f190e23540348b71083610644e18ca304e62eac63781a9a97a01e2071cd1727ba41cc071412d90c60e1c46a80690a3614641f5812d076a49b497f8c52825b01a409683b524d904b646a83eb03520e1c07c8397076a23541f58387038601a428d851912a2106c20c83b916e2270c6518271167a4c2425a81b9036204b448b8236872f01a4312851b033e1c0c28c84ad12aa12bc38d81b909c60e5a0e1c1a901f2235403486250a36067c381851908ee120c1c3908f10c60fac0e184ad095e1c6c0dc84e318a60e5e65285ad14990e1e9f993f68537235420c886283530f1446a418b88ee185447a40a599c234fc46a83c307a202920c2cd0709fe3402052cd571b020294685415f877e307c2a385330806308c23484c109ae1762075d3dd210e4aba071c60f01c64fa2034c06919c1036e9a293de80d301a446a40a58a3e057a034cd870756157c03480a50066457c1b987ef0fbe20749f280db1a9e0f146b440db80d202946c383ab0abe1fbc28d851d0a32036c07583c519da11c46a88c931922142c24f8a21035103ae019855f06e61f7c40e93e50fc61e8484d8d0681b7361c1d58069014a00cc2af83730fc61e843ff87df103a4f9406d83c51a0d036e019855f06e61f8c3d087ff0fde3402052c0690756361c05280eb07860f3c06d80f90315036e05280eb079e0f0c6a9818519da11d406d8d50831734046a98ced27ca330c3ff418581d6029403483ab1b0e06146a793eb1006206c9f283cf1aa506161e180eb814a34cc03483ab1b0e33fc1e28d3b27ca20843d088f6814b01a46c383ab0abe147c2c283af0fee1f943b587a11072029467f93db1e9a09c42d340a5879e147c1d787f3103a4f943ad93eb1ad2341c28f83af0fee1e843b580310ffe4abc6798165014901a61d58d870a3e0e1c03480eb1ae20e5c69d40eb80d20eac07583cf030a0f1469941858a3e33fc0afc3af262a1fda075c51f00660f146a883af24ea18dc3fb82710f42214468240699b0e0eac2af845900d203ac0af851f078a2184699415f80d203ac6c383ab0abe147c019915f08be06141e2815f0ac9061628f83c50aad057e03480eb02be112c25c849f09460a6c510803b03160614627890d00e10a6e1d583c51b0e157c28f8861035332ec1ce8d4282bf147c28d851902be3232075c459070e112c6c383ab1a761fd4019915f1ad203ac3aa80330a3e0e746a284531b86354a034c3871af6361c1d586c7070e112c28f851b034a067c0d4851909820a6c5248c870a16) (ReplayFast.packedGroup 6 0xfbe9c48420830f45c499b401389fe0adc009823707de138c270847500260adca5b8143044208bc028825923fa01c418f90f9007a360c207922f213a04cc24f83f3098204340c3849487df13fc92982b7002611d4a5b81430a224ef40a18221213211d425f801309c208542f3817923fa01c4a37803d0b06153c9698f1119060fba288c4bf1bba396c05f8de689ff171427044e3a332138615b94b7272211d600982b702860b943a584e109c613fc2a4854f0a8253bc7d086170c2611d43a582b7067913fe27085c509fe050c17282b70022138c270801307a6464c28882090a851446270814305ca0adc00881790e9613fc20c85470a7a3e84a778405236e12dc59c44ffa14a1382271c2b709c6004a27ad2eb045d138e0a1822f25d608da270c74b02860b9415b89cb2a4e17e42ed894b09c2138c784946e89c70adc929801309c6433c27089cb2a4e050c172874b0bf2176c4a5931d0bbe17ec860935b18b2065c8c9831f20f241242be44e3856e1d2c860833d002513863a5946680270adca5b814305ca01d4270874b09c6494c86089cb2a4e17e415c85db1f1e185c58f856f043a0eac009946f1579138e2e28075056e2c72270c2b7296e0b1a26cd0210d8e408a23ac47520f1115e807901d08ae3a9a1b5c18f17fd081e3cc8b20825f081c097411183c2065c088836a815b1704acd9421015912be2f78e5e8447088c92b44ad883633a2244c0b719320252241c4a3097111d68c993cd18b111c64aa8615288911663c589e088a71c6c3328c3088a301342014445828631da1f7d2ed07dd10c678992ed1fc510b67e88efd0ffa4bb21f7cd471fc50e9612c8255063e063c1d243eb82860b9420c842487af0cc48c58336878303b44d8422d837206c40e0822d14490ece12c852a875f0a8412a43978832177c1da8603093e2ea21c8cfb11dc238c41d88fa287133eb47d98fa91dc20aae01a82aa864725ac3b192ae8597113c2288ec48557505c3cf87730f2e200440a842d09ea424a150cdc1162a166c8f08622831300ec8fe818902250a3625a83f311250a2e0b6921d2ad23a643949564845b1064a08421183ea280406580cd11522c320dec0ed21b6045e12483f881db1bb407686e30dae045c8f4885f05d60e1400d94dc822f03b40bc86ef0dae1bb413f811720ae4a64190819fa99a3ae2076c61701da0a2c00a9299063a0c8437186d705b228cc0cf40ed81da064c15582a1022e067c19386c104662f1a076c6e30c2e1b5c05e81bd0e460a3400a80ed07564bc4193809a837b0c8404d4199897e09fc25c4117837a050c08b86e30dda1b5c183861703ea08442b7927908fe034c9c683910c9a066420285432712316c5e89237046e095455e8b86842306f40a181170dde1b8c37686d707c2106c1ef82110cce1a2c7658593176e3c52108c6e3022e185c0fa84bf098219c468e86450326164c5984117822e1bbc3768b7909824a6418e928d0c2e0a2c19086ed05d6084400d832305c21bbc27390b520ae1b5c13f85d9299a0e242c44211a5320c7437186ef0c2e0a2c00a90b526c21bb436b81f521f209fc31f85d9183e15f208bc2110c82185c94c8321063a4f2c37186ed0dae045c145801526c2280416c8a33045a1442108c6170516005485a93610dc61b5c0de841b0af906f63768117822e191431f84c0822f045c37783e107be1b8c36b861703ea08441cb81bd059647a20dec1f50c2e1b5c37186ef022e0f7c108839707c206f4165cb1f084106f60de8211822e1bbc1ef86170dc61b5c0fa86b920ae4a6414584e7063a006c43c81930bb208441db811a84230f7c00d801507c22b3c1e085830a8e0b6411090f90842087401585e704223b3c6e482150b49045e30b83af051a003444a82cb0c2e0ebc144811703260aac2b786e30dae07d472c86a507ae0ecc20283eb1e6e0edc3e643eb846608644a343b38596185c1d78289022e064c15586e30dae1a948f486ef02f20ecc119897304320c9c0f382c7161a3dec1f783ea8767185c1d78289022e064c15586e30dae1a9436042cb8c2e0ebc144811703261b8c36b86a507ae05e415582cb03ce0c9c0cf411787ae185c1d7828d00361bbc08b83b287d73b647c48f8d1c5206047b943d78c2e15bc37181f519dd0ebe1d786170ade07d458f959a876715bc0fa8c1f228651aa1d7c321063a26221d5d119041d0e5e60f83b71cb10e2630b81f510f2450c2b78c1e870f050c1728b1e8657002c6c4417b90e608ba0bcc17b02f2482486e832a867b08bc11b805114650cae2e08988837b12fc338819280d301a40de430980d20cf20dbc069036d0c0e034830285cf01a465b416780d2059a14dc06924c5093e0348760847b01a43c741c380d220ca0c9c6e30dae1cb20bcc1932b3605e20d2c23704622afc8ca419f8d8225ca0cac7450b6a171c7d04193a412026a0c5c7450cb105e69048178830b43048f4417b8a2607840bd81db20a606541ab935482f7050c1958179a1ba508a0afc8a50c824c320aac4d91209035606a80af175d05469f08bae825b0fcc0e44115a98e1a741848eb681d71cfc0bc88ee81c7026c8dc40db99ae0e4a052d58d257501a607188d5014a3384034851f0a361464075812d156e036c1b7844b238204541e98a550a2a1ae40a8817119da218467d41518a3e34bc4308d28822b))) (q (ReplayFast.packedGroup 6 0x71e3af872513aa49ac1bc89c5153906de0f2855f090a0924336864d0cb21ccc0e38485056e0c641a7816d18021a840db859d1952095460d85d306122fbc1678602836f19642428319038e18dc326866d18021a8419d8647152a05b41838733056e13cc38b905d184a2a4c6548c1b0ba6202ca2781b7185a2fbc3298133240a0b3ca4c807525822c0a279c86910d6215c424867d0e1213ca336d243038e019c5814659890a071c67c8c3e8c9b071c0a18c3a8c8f0c941244637944e071e2428cf902860adc0e38cb30c6e05b45148a2d082232a41248a1f0632191c2e98a1b059e1a841848a188c8f01d44f0943d2166293c6c580ab183118de0ec848519f2050c0e38cb3056e32a41248319069e0c940b688650aa23b4491a939f0b3a196c12a8603059e2a1c5f1871917e9180e11c8249064a0c6467c81e500ea31cc859936315d202ac5ea8b9a8abf101406a41c7890a2d1418c95e505a2490c67c81430abe28a451689d1143610440e3455f83b215440c388290ef6157c30186370e32167433d46379612489c5fa4603950e489c52f455f95ee489c5f14551952e300c621867b18a24232242c4852486019c5654485890a01d4167805f02862db45b5841122b5122e20887b0890b1b6417743fda2222d921c4c0f909d205ccaf7428f87fa029c242848b24f21542088d25b0841029e1fe898d02220a3c05383890c062eba088c0a70c060a3c08883899f560f3c1d94111880a17ec4db40a79d22029c301828f07fa112c23c846717f6044491f9157009e0e242fd855e87131084860925311e65434557411187fa11e4053860300ea01ac088828f0df62fec2338e91089600f40ed8baf07120f0c12c8fb502d5157e4db8388814f029c13bc6b700ed029e1fe8fbb08ce11e424092790c060a3c5d780a7078618da053ce911f6638c413b8fb11f523eb4362855f014d18de1fe8fbb08f2120474884671f7a3edc71a923b1f4d180e31b8603007a0f0c20d845100e118de147950c8c070a3c301460f8c1e1004a0693c88c1f065c37d918904b208bc0b586c28aa30ecc147c551051e0f2c1e8803d28be092403845f1a8be50b4038889929ee349c819887a8aa30a3c2e288650be20ff422583d107960f5424084672a5e1b2c147c3d507a20ff430784810aa20a3c43282f6851f15441ea83fd0c1e12041e88143051e0bda2a8c60f24f20f542b686370bbe154231bc3cb07a21876ace915707f5183e1ea83cb07a215b430786370a562dbc2a8861c8c6f183c1e888651f551876a2f959d23f9183e30783d50a55183e2f8814307960f4468a8ba91aed17c61e88faa85ef065c17b44e382da28a4609873d185d0ff627183fd0be200f421381431d22076c03a8b3b00d609645d18a030202233453944e387fa17c4748803d084e076c5a184e287fb17c4748803d084e455c11083fd032e138e12c94cc87fb109c0ed83cf07922cec2fd83fd04b2263c2718fae8c072cec2fd825916d917c603c807503b617c45a18939007a17c42d683c903b631345a181e1084e255c5d783908be300f4a0245ad83b63134928445180a6114212dc81304b50af610a82bc807300e441745a78ade1b9a17cc57f0d81097e0118400841b15e467e41ad868219b4a1e41958de2076c17c8194834306b412f41958de24eec2e385b50b9a065437881db0dd63e0448541959f16083437881db0dd606520c8c4c11f1504de0d081371569006662680cb003206422d2c64b0c3a3b122c4cbf7177609a46014583a8be48fa2bac899175d15960d880ce8aaf2a0c8c44543974a065a299d41916b1147e12c82ee8a3b4db49ba4105805e1474082808f25e914763b8879d24ad146e3d0934c87e71f447a640db87e6036a28cc68d0f510b2e165903508ba3aca289c1e11ba114465ee82de89ff2d1c5cf8ba089c7262c9b844e181ca01e2250c7b522c511d62d894ee881f0b5417743239536055c250410b9d120f442078f99079e4c7c938844b0786042c01a84751c5e3ddc7c28f9301be0c8a23ac40f1f3200f444a8e29081e3e641e7931f24e2112c1e1810b1d1200bc2b181fd0f3e4d5c0b98f908217042c76b440f8c4a0f0c1e88f991d12103c7178f77005e0f3c7c98173255e1da43cf87ff1dbd103e1e78f991d123e442078e2508ea1da43cf87ff1da511d60b9802f08ba0264002908b1da5103e362855f20ee20fc42087690f421ffc7048173005e4aba191c1730645042e74480df1db63824732810b1da50d6647d93a085df2b2c9d68dbd16d90af603a943c81d7040427c80ea841f01d41d0420d8a1a13020c3c41126c9019e10a80670682061c106820f20c2026c58c8982841f083404d874d0cce4a84168835b122247a40c990b905dd083610a8075041a0b4491b420d80ce08541a088c1041a083c193874d22320c648a5420f80ce0d0410a9061041a178c3a683590366100446083c704b1083610a820d0681061e033874d25b9051610a807500f20af2033c0670e9a08540a289cb0682519c2fc820d041e176c58b835a828b05140c342bd9a061aba0a2c341028a0b4410a807503ca2b1a0c3c21500ea10840c34145842a01d43a6938907de103a033c067028a085403a82bc881f26dc53742bd842a043c0c3c9b72879019e2e28067028b08542248a4f028a0a6415e4145949e08540a29083030d) (q (ReplayFast.packedGroup 6 0x47620e80d5007600fc1d28007046d035608e82ef007600fc11b823101aa0d9c5b88477238a440206ac0d525b5047606a92db023a0bbc01d936306ce01e40f08179236e1554325411d85de044601d823681ab0bbc01d823705de026c01d803f00960b5416780d5046246e40ff840512be4aec45880bf22b50356025940e818f0c1c06340a79d6e40ec78793f11fbd02061ec83db032a1452026c5050bc2178c4a540358a7a15243318cae802b00ac2f98659009a020493c8015079e0f246af861d009a035401585f30cb2020400a83cf24f2357c9f7886504f1005606a85f30cb200ac0409279009a009c053837b0a7a14fc2a28d5f2a3e0a7c01a811104f20f749f78015076a219200ac37b0a8a13ac432811d002a317a08ec4250a26088201ac11d006a00c4700411d9c2600bc7374111804e00ac2f98659009a0204053827707860dec2a292792a3e14f4360841b00ea01ac1ca84b92a961d5c10940a781aa17cc32c802b010249e402680270ce612dc233951f0332047426f83dd00ea085408886c1019a490c03581f11ba2110412a80a702a3032c06686c1027a323c5a882a9160d044693c8d5f07ba044420d8451247d047604084b70be6196401580d524f201346af83c304f24fbc432811d23121b0208ec46d080202cc91f40d58be61964015808124f2013401383d114a60f2c13c89cf1abe0fec432874b057d013602680818cee3842026c5dd0be619640158027010201c402683cb07a2517c4db8278809b013401385f30cb200ac040909905ca455c5f491490be6196401580810dfe01dc84c802700e20884346868b01aa04740a88161121a50ac0b190ad1fb1058601580810dfe079c08ec02b0be6196434580810dfe0354026802721320b948ab8be900e208843428bfb0bba181433981610972060c13c89b728be04742f183750e3a0ebc3614183805617cc32c8027010242648ab81790bba181415b931b030617840e886cc82c300ac2f9865901aa243496c80a782c2066a040c02b0be6196401381b700ea01ac05383d1079e033404081791ba251642a14081805617cc32c868b036e029c1e883cf01aa032c066807500d61a143468bfb009a1814013867302a20954a2c8bdb03422f349bf935b07862fa425c844b033600d4017869d1666386470980811c19066e7628e710062381470086c50335068601580a7019a032c2f986590d1606dc1e883cf01aa1814346815104aa2f6c5fd86730d720584762819b006219ea0cdcdf3069237d20b0c0350cf50546620833681ab1bec0cb82590881029e01585f30cb206dc03a806b0d0a1a34345804d0bba181401382792666029c23c84b720ce035443281b3038a10fc1e583b902a25434307415188f22a8412a9459158615dc5a740a784f200ac2f98659036e1a14346868b009a1774302867314a6058401585f30cb20dec2a0853f14a606dc49c827917f612e40a884b50336096c37a80a704b21aac0d0425b84f2096c620809b15a9096e18386b9056e0c8463f8289290e13a49e9939b0bde4e9c443862e8337110428a825904aa2f341ee81cb169d0586832902d0882219428b8258809b00ac03a802b02c217cc32c8467267215b42a0865d0bba009c0cd822100e2111c026825b04f222744db425b8d161a3483283cf03060f0c210917d0e3a1aa20cdc02b0be619640b093390a8a1504233802700d6066c06680cb01de2efc56681c8833700ac16a81610be6196423393390ada14fc29e865d0d1a1a2c21185dd056e09e4236871d1f9606cc0f0886529ee22741e486f32a1a0c1c27588b7217a066a0b0c02b084617742f98659056e009c336931f2ba209fc0b0807500a60b54038825b04f2035443281e111320f2c1e48b1105ea2a4ca838a9718261f4c61b44418f660cdc147425b87a20f3c06680cb0d4a03bc328851304b5058613f85f30cb200ac336931f2ba217740138161235219940d881c10e5a01d43a6844107a20f3c0c191930d4a2cac12dcbcd2845058613f85f30cb200ac336931f2ba21774302802702c21cb43a6844107a20f3c0c180cd019601d40778b0704b61a96a2c892084b701ac328851311522f347ec852a82c31c4c13f85f30cb200ac33685dd004e11040b0818384420b9412d842082c3181406680cb00ea01ac0778b0714ba05840c1815b1fb2076a220c66d04f21104236d40d175d110613c802b0cda177401382e514b626da13fc5f30cb200ac336931f2ba2177465a86650cc61104236827f07960f4413c92b307f62192220c02b0be61964336931f196a1994473874517321104010874521064192336c5f30cb200ac98f85048bbb17cc32c802b02860b942ee866d0bb61a9435b85051a9a538235bc71d0e96050c345933900ee119c11085410ada111c2fd83cf20ca0f0c8bd86a9aa1a46347ec46a58cda00ac30286a50286426404d85c515851a9635280350062380a352c5f30cb200ac3368e110bb6050c172874b0d1630f403b86ff247e42642b6946718fe0964a3781e71fb250ac486469d9c2e00bc739466d8e9619b42fc467b9ce200bc70a4677806a1af2336c5f30cb20f4473545dd8cc61d2c2ee872d1cd60f448604659aaf2382c0178e668c9b12fc7c546198c32111a31bc5df2911180e0e1882489e706dc916448582861e9a1bcc6fd0ca2033a184c1b7124d) (ReplayFast.packedGroup 6 0x7e69fe84bf1652356403a893903f2276c036827f047e39b4ae7939084ff12fc260893900ea01b44ed86c1047e39b425a95cf0866228c87c423f8e261c6c338833c83f34ff449c8b2907c2563c9f687130f19040e6ac93fd00ea275c05e81f90bf646e4a3f84bf05b23ff408141f984fe295c6ac807504fe0afc14382b700be0b3c1a7924703f20c9c18c80c302da12347b793950aa24ec411f899683f34ff46ac8bfb00ea2a24a2d81f90f3620ec3ce884302da0b3c02f8c33091a1304812844b25da14e4a5882aa869f0d3c12c4287800e0afa13fc1b704fe001ca11427f9ab24ff403a945b017a503413f8b6d29622fec955427f87b62ed425f92c524f623842604153850e09fc0a9434ba4f208da155ca2917e20aac61d418984420622163cbf5058e2fba197c74d27490b1e543929717c50ace0388451084109be454861f160d061e2b1904682df050c20e41278b3a049c67c892706320c945fe41278286049c5778b2713d610141be8b3f0e863b4441287f91f0e106c5974127824e10141be8b250e7e05bc76888250ff2106c572412786fa05bc0eb8075080a3ac40a18269030e18c478a80af15d62724093849d0ca61594159418784d20df40b78075080a050c4ef8ae3024a2724489806f1f164e4c41480f9101a215c499849b15d605b425b85bb060e54aa0b7c14304dd04be389812f065e1c6c87c82c70cde19ac9c888e5064205bc4ed85b682df050c9b384a70e263b8c39f865302f21f3c0c3882d00d205bc1348c0f0d461622197c713025904be389812d065e05e40a190f9058e4d9c3e78ee3030e104441487e90a1a4e4433787130e36191431e89db1c7616dc8e983c1025e30c41a5839927fa032c06683df15220eec4fa439980be0db41d3434b8e460d2638d81a4865f1c4c338878c839b0b0c0e6432d84aa0bba188c5c90d2d0bf67218bc085c7120c50042db89fe40da16bcc5505762942164c74305c50afe4c482af836e503a155c2c32a090a96202846c8547113c15542a18bbe0faa00ec75723e1002e005801c853f17cc32c429d83ae0b220d0c469034100860108434851306dc37f427f828618da13cc7230aed096e22b930282d705ac177413183e204c210bca3711d5082e3ec8aa083b70db439c4135826a1cb20e8c96f0f4907160ed82fc834307045b4404f80ea13d4172819b00760adc8fe804f00a603a489e8179147e503c2d885bd184612fc30286cc8337120452941999d620d020c6c18d1d7e3a742268eb2831b3f6c22d8c9a830b06dc35f4145828a06dc28e81b700ee379a0c1d13d001e32f20a2c075036e14741778183036e0bbc0c6816d064e0c940a282ef16f606146d7418d836e12346f04185949e37bc6cc909b0f3e1dcc3f090f31b9e11e423f8b4b08ce37ac6f88da11d6a37920a2c44b0c9605146388df0830706dc2468de1149e09620b1c735248904b60db9388823b105450a411186220d0206ac32f02f20cb2041c0d3266624b2025c6a718fd003e0c180830286012c088800f02c6035401d803f0016002412c8255030a0a8c152829d031a0e945ea811d041202f4acd819b03ce0cc40cc9101285604b4507418d939642ba0c2c0d5007e0e940c2803b0462035412c804b001e058c1eb946105be035412c825500162f540418163007600fc00486670e96272c618819b2201061606a825504b2020c0b1800b0e8e0c840c694dd0309063601d82310096047616f800e8107003c06a803f176a31e4003804b02c600ec006800b00122f540c68083023a0eac50b8eb10a221464880411d801e058c005803b01aa012c01f8007023a003463c818d01060a945da8bd502220b4c10480790332066c880908f28ba2c4a0cdc00f007e002c5b88399219a15c415083de83334624ab7408394ae2c3c3338082831b134caef404b801e058c167804b2bc60354005818304b2095418c874f29ba17e20c1c183001d044601f800f01aa28fc01d80d5007e09641f0940b0741003e0c681111d62003c01d803f1ab1063601d800f01a6044401f8198801f00ec91b819b01aa47cca5e811102c610140d082af001e09548c58da6801f058c0cd81a1055e00fc01d821d246e03548f994bd0222003c005859d17fa0c647b1892718ba31140d8818c8343044475881a10b3a00ec91b819b01aa47cca5e8111007e00245fe8319142e249c9568c5d0366008a0d0c19b01aa044401d9237080a095411c8259063247cca5e8c72833700ec91b811111b1060e01f8a3f01a9058e06a8163033606840c1803f05b228fc39b41a18076058c118819b0306035401f800b001231e45da82d906322d720cdc18301aa00fc10b803b02c6060c06a803f001600241a5846522022abc5ea8834830704440b1c0d5007600fc0048163030652f491b91f30336096412a8319047206840e2922d128e31ca0e2d1f3297a0b04639840521f6430c4bb41a1841608720cdc183007600fc004819b16ce08720cdc16301aa060ca5e803b246e47cc2ce95e304920c645fe4199843a578a0c1c03f01aa28fc0b180d5007e09645c782550306433488183de8307035412c816305b60d3c12a803b007e002c00491010742114c9ad8b4e82c70b5c01f803b083a087483082b9007600fc1144161883649ea08ec16101aa191c08e416181aa00fc0b080070749058606a94bd14ad))))) (q (q (q (ReplayFast.packedGroup 6 0x171415b82ef059e1b32041c081028a020404e8a4f036e020c0408a3f0796293c0db89450b06124204ec2af010302040ca85cd0b8e16d4af593bb0d7e1d2436d82e5097a08dc1178221213206240289119004a156c01e809b15a604545b240818212029c985803b81c604244ed8237010206a401d80a7140a02742e7858f2b3a11440dd81b302ae47f483a92b304262df41a8852a8377038c11b8109014e00ec0d4809d0b9e163c228959d140a276c0408353218a1c4c11091fd20ea01c401e83d903a206ec0e082fb077e12cc4df82da83a3173c2c7809d2b3a28140ab80a50aae4f2c0e441098212038e07184bd0b8a32a4af14157983e008cae64109807645443a7854d0a7a15244a483c707a24d1c0d7823702864ab4a5b80810212299412840e3897a1714071810f0105038e25e94bd0b3a10142108309060e0c642248f34814f029c07184bd0b8a055c210807521664b54880415781c6029c10740e3814e0f4408784bd0b8a020a053c0a707960f1c55340a7821208dc040803b014e055c1e880e32b31055e08482370102029c01d9599214a15641ec408187aa0202053c03b03a208dc0d489db014e45ec9c281af02ae0cd41a940a7845e014403891fd007a125c27f80a683a3276c0d4803b046e050c35f806d00d602742e7858f2b3a21940e883d1203107460a19151013a173c2c7959d002e0204aa68aa7019640dc13684ff0f6e3bca0d4c03b0a7a15b41a685bd0352322455341a98d864062084c1090ad61a52084d241036648b4172874d007608dc0e8858f0b1616c4aeb89e51c3a19942018ada807716e42e5803b245a0b940e8403ba97a172c2e685c5046e00ec4ed822f00a2042404081a9078e0a041f784210e220d4403680cb2a962a440f54281835208dc0848081007652f42e585cd0836062487690ef151e029a0d4c2370212020401d822f297a172c2e683d903520ed46548251831207ae87690ef09d6029a0d4d36f0555042611b89db0b9617141e583d106f600f42f88a708077249c2e2823700760f2c1e8915710fe020e4db90188077249c01d85c5073100ee11b808106aa1c543898353036606c449385cb0b72171420283c70566008c01d907504a20d3c0ff91890afe256c258835920664862040c08107a60f34041922d0e9a01d417290c5036611d410a8a8d07fe0b42041c083032a06a41e983cd05024544aed810905de085414c835103d6157c2164299842a4e240f5428185324ab42de94b70e9e484419a8949097a431419e81b1050256a20f5c6c30859042642c8aa681070f4c1e681a9032a020c17285cb0b7204240f581d10e020bb415f8a99014a41d215fd2b3006d07463a68310821301d410a83d3079a06a40ca80830b8a123421640838212490c00b93331272079410a89db0106157c21c842c835302041e981a90212079410a855f09b506a61e981a90a1e47ac1d041a983520afc0e84081889602040d4839b057f06dc03c818f239a0afa1cdc44b0102074603c818f220906a651f81a88103112c1e983cd01021bc40e885c50b72172c51f83250a2a0e6c91c922d0e9a06bc172869303d646dc356439b8de2112c325839b06a21ff42af848c87374e241ccc48d203107461e980e303a202041e983cd073248b43a690c5217206cc87b809b14e61b0c8f483ff0e5a3a9c3328101297d0e66378844b22e62f3a0e8c0810de20f4c0db80e3140a103c87486c30ff902061e9808103a206dc07182be83a302041e983cd032a4ab442c9151154d020622583d3079a17142e685cb147e249ca5e934306a6020442c81af136e07443fe434f947e173422581151142065c51f85cd022a112ca718a771d0a548453542d1936e136a162c2c5047e1162162c23f160a27640a18077058a1a2456b8ebe858b0b4457a89d9056e10144f094b5160508fe582893f05dd054e0a989f8820753f405f8e4e806f07e4081803714ad040e8cc82ab069e177c11f80371ab2040c1158e6b27222ca2081c2ab069e35642ef8e6b02061b02155c2c52332026c73581031652004c1629199013617fc3a38d5927fa07e42fd804f055600dc1cc8e4f14e605c419b8c32873346646bb434f806e07e44c442c5806e07e452b41fd8ba61cfc8fd403783f2356403b83a5069e07e46ac91c71fa647ac155803728b632ac0fe879f0fc20e641628d7c87330d1c1d28673042a0e64594834f268635649fe81f9238e47ac155945b19563f4c01b81fd0f3a1f041668291045e014492081b321321d34340913b032610044b685d90756112c1cd43aba50e284a1d2c215069e3f4ca2d92ab27f90e6e10a834f25da3f4a1ccc1f91ab201dc16a8102869f0d3c8dc919901350d3e0fc848c85573aac1cd8e9c850f307413fc269177107e66ac8075042a02dc0fc801704fe2ebc0fc89392666356403a806b00da050c9fe940d015e53dc9f083b9017a026c00385cb13b6357cae6802520f64eba0fcc9392666356403a806b00da4ff41f083db050e07cc982808b004a07e418593e118fe478442990cd180d07e61ed808b260a0f8449c8d5900ea01ac9fe927b099e07e4a6084d50afa040c38a8aae850f2a24a2d8d5900ea08540a180b704fe09545b684af0bde4a3c7a841f99ab201d44ed83db00da4ff4982808b099e53045fc81f884ff516c6558f47251e393a11fc0751ab1) (ReplayFast.packedGroup 6 0x30da078ca27144628247998a1e818f01d403680cb019a05ec4c380f103e6490c00a82ab042a02dc06382d320fe194403d8c4702664b9472d8d9719420fcc78840c781aa05eca1b91b701e201d49218015055601ac10a8143016e106c72d8a891e22425c0b2819f018e3eec17982130bca2afc360419f8662148a0bdc2ab00ea112c10a88be825f0f14005808d2b7103c600a825500ea490c1fc4015833e03542b583c700ea001c4ed801700d601b420d80150c9e538c30980f10d0e12e4423857c81e3067c2b580d5002a193c330861300ea01b403583d3078e001c4ed91b72a9a106c1ca8017035204bc92180cb019a11c413781b8802b106c0cf80d5078e01d400389db002e01ac03680cb019a18ec0bd819f00ea490c2b580170896032c066814301aa0f1c00389db07a606a4548812f01e20aac312806b00da08547da848f096e1a1c3408b570372071413783070d3600540de8edd21ca07ec976879f05e2388a0dec14321220a0c4b18b1083730cc41b48fbd1eb64244141899109de13ec16b419f81aa15ac1e38075000e276c00b82ab00d601b406580cd0c960bb4969920307a6185420d81a9072a2a4487684bf108e308a0bdc46901de2b444968a6103724d72097c3c700ea001c4ed801700da199c53684c70c2e084206ac0d500ea001c4ed83bd025e035403a86d3000e05763a2833c828b1b5435586d706860f7a06ac07500da04bc3208c05030a032c0668179152205ec06a81450dae03b6a668e9081ab0334065807500da01ac0bc8a91025e1904602817b083606140a180d50dde53347488d6b1d7205742ec93770eb1035620d807500da04bc3208c050e8a06140bc83df0df203b406a8dc110fa4f642a988a882f732c4124412f82f6067c09789d7037a061416c946106220bec12a8321258a02dc25f8b948623032c06681791522143425f83b2825f05ec0cf80cb019a05e454880750286106c28682fb049209541178c6917a249e4085812f03250bee0c283f882f7067c31e8075000e05ea0cfc179033e09240bc819f00ea01b46028cb0833f032c0668a910982067a178c769002e0f1c24442db8286284215fc41b00ea01ac06580cd072a06e417842b3828629d449d848509f605d475f42ab878649e41e882a3816e2e520dcc41b156615ec0dc82a324f24c7c25842a38af6106c55981b90a9a01d4120805300da056c0cd8547011215fc1ef81e9800e1b020cdc51508de11ec2584093801e49f2021c3d507960f442b6802b03360dec99c844b05560acc03f82bf00620bec2b3804303f61e5c3f288011d663aac75f8607098a10a41d6849907ca0b6c750404380560afc17d819b0ada4ce41bd844b05560acc03f8361007a0f5400394170f3e1dcc3b480432062024c05b82768087505c3cb803103d20a8c06f8753008601c405b801711363d3a17dc19b0ada4ce415582b30ada4ce481a83d5208a066c91d8ec4857f0aac0cd856d26720acc0cd8e7107aa0afc78b42dbabea455a15fc56d267248ec78542b39c2a398470183d51cba0a8c72a42ab8ada4ce40cd83d507963be4155900880570f541e583d11b320acc01582bf05b6159c0fd879f062200ac2b381fb0f3e1da42fb93db018a05cc17d43119baa367422e89d285b70f541e58ded1d8a0b6c6ec42fba80e367a16dc07f05a305cc40b42bf856636641ea83cb1b4a366c6d88dad247636a423383d51b5a366c22e83d1000e24dc2fa823315f90ace2b6906e855f001c11b42aba01a3a8c1519004853317043fd4261883a050c13042839516274415d8a868503371c160425198b623c2107c32515fd07d6515927a83d74c1412a41d1933e309c0e3c26b178106ee32d82c30cf106b603c8c6b1d1102c60598b8b01621eba039c5911b82530ca084007800e171400385c100e606b41678935000d06b6003811182864b6a041d1c5073d001e0888a570222123403982d502da020c26084bf03760b3c0d6811105ca0adca078581000e0d942e685b920de119c1e58377023657ec0f580c503a2071c45e8fb5071e52020f5c9a5132e4e644b3408380e60b5404141bb813a0444039909905aa0b9425f84c1055e1604003837722ae4ce42dc8a66835b0444527940e822304445278156835301ac0368357019616b428989291259044600b807302ae160400385cd04920f541e5894301a601b4836822b00d624e40db81a90abe2ebc0d9959d087e1c540888bac83534ccc0db81a920de40620d4c215016e1f5c833833122f6358a0abc1b707f1044639182b503ea19441418c1e80e706a40ab819505de293c003811100e606b42c0906f06ca0f2c2e6943d14ae407cafd81bb13b2393c23381d0835b06540ab81a905de001c0398a4f1d620e7a0d4c1a9149e0bba0d4c075022206544d0815703520bbc2c080070b9a0d941e5906f035a57ec53f901f13b2119c0dd8a41276a07446fd82a31c91074605f8dd31bb648ec6cf41bb92ca25fc27d8980835b055c51841a982ae065408889a1160a02744ba41958b8a0bba088c2ef080a055c51f85c5079626dc088894682af050c177807518c505166b586ab0f65042635c85a481c71d1496340a7815651ba04ec081014e0b5404e8a3f05dd027604e8081014e0b5403a81b707960f440d68081036e029c16a83d100ea3f244bb40a7810602762e08081036e)) (q (ReplayFast.packedGroup 6 0x2241248307056e101454880e70926222a03dc001079e0f0c03a806d03e601ac7da841b002e005406580cd080a1aec03d8375107a144c04382b7036e275c3e7808904920c1c06a80c7096e0b4c7ec88a91402047c02f8143022d031e06680cb00ea01b420d86bb010e06dc06340d5842e031e4dd82d8811306dc15b8001079e005c00a80cb019a101402f814316da1e9c6a0816b0e7e46ac37d811f0689021e0008017078601ec41e810b079e07cc03a806b00da144c06680cb08361aec202805f0d8207fc04384bf25fe08e487c915b0d7e0d4c18c828a810f1b040008017078601ec41e810b079e07cc03a806b00da144c1ba8fb5083600542028143248612dc0c587cf02a211048968bcd2282046c397944d01e204bc6d9407b80020f0c1e7801700ea1304921801500da032c0668987016e365c1658aec804b255416989ae8037119c241400180023f8400d814316da0334065807500da005420d840500be1aec043801b00ea00940a184c124862d4a012c0cd019601d4036806b002a02241e2841b0d76006c00080c709d2005c5f081f3042a02dcaac850f0a0611f40b58025097e563c0768353068a253c03d80d481db242c7b3402582862db403a840500be490c3d3873f0a4e20a43f483a68003031c00d80cd019601d4036806b002a005c5f081f3016e00cc076815506e61f8c3b58095000201ec0b28025048a166409e88a9060228044a784b9097e490c1054155819a032c03a806d083603b435d801b02862db400a840500be021e22584c109724c240439243096a1e9c6a0811f0e7e391407c8be681db006c0638033019a032c03a806d00d6005404483c5002e2f8410a80b701da055403d80950ed21e7c4288f1082ab07cc012837901de3af2076c03303e6050c05b83730fc61dac04a800100f60594012859901de2e5c2948515030a2d4a043c1f300ea032c06680ef05c6021c32840c79cb6006c0a18b6d018e112c06680cb00ea01b400a841b03e6101402f84c109724c2435d924316561e9c6a08087188e1cfc171811f08aa3912063c075042a055200dc0cd019601d4036806b0112005c063807b010e0924076801a81ab0a7c06a809481db00545f08075042a02dc0b2850f031e03b484b81590e3e3bb20acc015124a0b8c78840ed802a01d410a815506d60b8c72d401b8196006c03d801517c2106c03a8215019a050c05b8a91053e03b40c2850d0a121ba430c8159012a2ffc0604159853e1da43cf81fb124a365a076c0cb019a2a4403d801517c201d410a80b7179a4904076844b09823c4472d83f3208103b614f80ed012a055671f92ed1c2903b614f80d58ed61da43f1879f03b607ec77640c7802e031c5ea8258818f033406581f300ea01b4035802501de106c06a8713018e1aec5ce8ab2818f035406680cb00ea01b40358249060e1c4c0f98b2b0e5e009409e83790836101402f8143018e275ca26821316ba1a64189831914021f3c08f80f11b6604bc8b340c781aa0334065807500da01ac00a808904921ba420d80170ae207cc0128379027a03bc1e28529018e050c4bd86c10ab606dc28c8243092603b40cf40d5819a032c03a806d00d607cc012813d06f2106c202805f028604b456780d50e5a2cac5e8859529ba3bac18d8313060228043e78307023e1b0415b8117983a36cc3a0916701e1035603a806b08362b3c09680cd019601b400a808903e60094077837901aa090c08b8aa30a1e0cc4124412f85760a1a08bc12d019a032c0f9807500da01ac01280ef06f200540a193091d7a0302076c07500da07cc06680cb00d6009407793e7002a0de475e840500be313448d86c1056e250206ac01508360334065807500da01ac04480170ae207cc0128379027a03bc1e28529018e0c6c1268a67023650fc189832118921452063c1f3028615242a788ff033a188c0ac824d02360c4c1908a4b0a29022620d801703e60f7c0aa927b09ae28aa00ac07500d601b406580cd01aa0aac00a80c705da4b4c076811703e204bc20d83df0116022448d415588360f7c045927b004a03bca53412f81aa0aac00a81171512275c063864b05da01d40358215016e12b41098d1d097e2f0a095c25507f1045e07680d5018e192c22592d305da0054155807500d601b410a80cb019a10140a186c1056e06dc16c8117176a2db420d83df0ea205549ae80890b2e34745008ad1097e047c247843101f217b46a08a350f4d045e06380ed01aa192c00a82ab00ea01ac03680cd03e6045c6e895a50f5d045e36081b701da035406580cd1522045c19b82b2822f032c0668a9103e61b040db80c705b20354969801500ea01ac0368249179a0f5c012831b01de04aa076c0d5018e192c23d817a818f01d49218117018e03b40dc84b901aa50dc03a80cb019a46dc34589db0d0201ac15f8b2b003604bc1c2909d042608ba076c01505560f7c076807500da032c06681b9130e031c34589db00d6144c06a91b70d02490c00a8c0b037a0cc44548a010342493c20d927b04a906f603a80cb019a095c0458b2b097103b603a806d019603340dc8987018e1a2c4ed806b0a26490c06a83370f6603b20dcc075018e1a2c4ed86810d0e00541558405096e11ec20d83df0b26252c0dc822f04122ce20dcc2ab018e11ec00a83df083611a403a806b00da07d412a41a9881a) (q (ReplayFast.packedGroup 6 0x9680c8481007e109c77080251f622cec51c4025a03212045b7803f084e3ec47d986c51f5a0f241c8401b8d92136200ccfd3057a006480c8d5d0036121c2408b6f007e109c81384e10bf608dc069901f160a040c4be844f2025006e01f80070c1a0094240940b00f24cf44948a9f003617ec0698069005a0152034c179000e095419683fd238e2622012c60d1aba020a00ccfd300322dbc813401b96e2409a00ccfd3057a006400d940b004a3c02016c3f706160c7c9344025890201e400390251aba404c80f844f0d8a009440a802d01ca364a012c6c5089e00c440a401b9aba001c77e901b090e403c3129017010a392a00ccfd3003229e480c40199fa60af47aa8f7f1aba3c047978e4f20260a4c438401580fa1eac98b400b800e08ba000c0750016490c0008015000e04aa00ac143002a28a403a800b248652e450e4015801601d492183f90016006c00a951f00ea057403a800b2486217400d80250002005434a89db00d601b4066840500be050c037801902b6280408f8089235614bca698829105a1dec043808d17ee2ef45f286a100d2197c14a8beb0f8e12dc423894f15160f14195408d857609fa044cc1115f60232037c143016e238c608874115bd006603a800b2486217400d80250002276c202805f00322804120833106d201bc12b81250b3a2fbc5fa869f17d90066005801b004a000400a869500ea276c921840500be047c0378019060e0224608808da122459a044c07513b6002c00a8695023e0004035806d080a017c72280f90a260f1477988470971021e5fa8837182d01be42e814306620da412b859d085e312c34f91ab17ea0aec60b402580020054a8f807513b622a41828a0120961b0200dc00b00ea490c1fc800b003601d44ed80152a3e0004454830514020aa4360401b8016092403a80152a3e357c4ed80cd019641fc328957100020954065800100ea002c9218c570661002e000807500da032c066840500be106c00d800b010e1afc1a9812d297a0c643978601004a01bc0b680891d1244c405b93b1242e2f8c4878a8717ea048409193ff112e03fc0f6408982da050cab393e3116a55941618ed10baa2f8c16388250cea0a6a012ca270036021c00594bd08360094326808902da274450f895914310096066800b010e006ca5e812d0e5e0d4c18c86bf083610140a18025097e02249f188b5067e17540b68a2d13a2286c50c92210d42196c30140258016021c00d80010049021e00d841b010e0234063874303be034487c808901e1034604380c7001601d400d89db000210147c59393060e095c00c85cd048d031e513808d810e002c03a801b13b6106c02f814303ae57cc7c5864d011202345f788370ef61f540638705053a32b2063c00100ea0c1c12b80190b9a31f2046c41b0036002c04395f30c9a02247c5807513b60004202805f0e864e4c9d8830704ae00642e6821e810f050c609801b0836021c044864d1dc6129c39f85d5011a07646048f33181902365228a3b1bfe28f2044c63100ea01ac8f8909d026622ac1084087943a43e4202805f182201ee39f943280df360c25f802581020952005c14316da106c00594950286002c3d3840516da1cfc6a081d90a5e20a43f4805f074e0db4292837d104a1fe400d8001016e229c1bf859d004a14cc5ac91d7091638b479c845f0f25009613491cf17262e341d4907d07be035c5ba400b82862db403a801b08360054202805f016e1afc096872f02da002c1d483c707862f845b589f3068e085476881d900de20a4412852510ae2d8c1af87f90bd20e048e783e711be2d6c13a81ab0b3e0c0c32a87ac80172dac03a801b13b604b4388807b02862db402f8405019a1c4c35f841b000201b40658025140e27c44fd89f70d422c8c1bf837d13fa211c59584b50016023421189ff099629ca012c0750036276c096871100f6050c5b6841b004a01ba03dc00100ea032c06688a90c3e24b2037c1d9285e229c125402582862db402f8405019a006c096872f02da3b4441487e9074e0db40ec852506fa41f41a98307083600042ce83df09d201bc539802517022dcc1bf80d7170501be00d86bf002a143c1fe84c1207d009605b814b085604a464c949e8037001c000825502ad000600083c300ea07cc06680cb004a03bc3288c470036005c151402580020f0c1e781f3002a01d4035806d019603347da807b004a01bc35f8087297a2a4424984eb206d021e012806f00ea1afc03d8001079e0f0c03681f300d63ed431a903680df01ec00a80250d2a000406580cd00de05e41e78a9101ce124c407810a80df01ec00a80250d2a050c03794cb1f1501be03d8001079e0f0c03a806d03e601ac7da9139206d009606580cd00ea01b403581f300020f3c0438dd10dfa313407c80d1060e28040bc81b7056e01ec1e18fb506da0054202805f00de57442828025026a0df439783a30fda1fac3c0882b027e0b6c9c98527109e291a037c07503e6021c6268a01023e01b403580cd00020f3c6e880f901a20c1c0bc81b700f60f0c7da82390196050c3d482d9211e01bc04d82a680df05e40db82b708360334202805f028647dc271814300de0b6c9c98a3d148a28ec2358a0c80df01bc09f8bdf11fa1ddc39987c522ce45ac6374087836e01d400a807b00020f3c1e1806d03e601ac7da80cb019a) (ReplayFast.packedGroup 6 0x4dbc9f0801d0306029200ec00106da006c8c48499195600740ed92ed0fb63c14734880106c610b42fa8efa803b4dbc1b6800108961ff4ab185f509821c543a281bf05ea145200dc36d006d003e0698001801e1c8c38d802d0002016c0d280f6801f00049b1938d0042254c62781e1004a01a4016801d0036050c287850b001e1c5438e88ff237a4474327803506ce2e6c142861b056a1a3c48f9258806b558c880400f80420094285850f00d200b40a1800f00761d4402c891f004200940f080010a1e4d8c9c68953189e01a4016806f26de28940e791b7050a00d2037c0010036440202cc02100024d8c9c6895326aa006c06d91008077003c010803b003a1cb43dd8021004a00042859363271a254c62780690036438c1ca9100801f008401280010a16143c9b1938d12a6313c01d8069005a050c26084b9001e1cb402c831321c2438c39083950d220a144ce90af056901660108025007600740c78258801f008401280010a1e12e401d935501564d8c9c68953003a1c4402c800f12ba063c049943f0a8e0a3202cc021004a000428784b926c64e3462784c10d1a00ec1898d830d0e00b402c936f0462098202cc01b000200b411480f70571008601283c5004201f40a1938e804301f40108143152e09a4540402180fa0094274840500d2091c8b7802100b23a4401687cf0286238c29688270f0a20a4404806f05c2007401d80b7029a22e40bf8149028e020c28184371b2e108c231846106e20dbc04a87630ed203643cf827d19aa09541758e628107050c0d4407d805a3044012802100b200b43e7840509d201a40a188e30a5a20943fc841b181200b400d8001080a2ef47c3837d2aa101be19883691d21016602d80590836006c0008ab880b300b40a18061005a009423d805902dd01866868c6b04d20bf2010c02500f2003c08990cd004244f4000801b08360e4c8804025803a006c1ef806f003a00ec0008025014e4d52012c061004a007400d8570804b01bc034803b005a0074000814304920954012833117aa058402d82370462110c04290b680c3020c03e808b02c2018402d854900d219240378001049a1ad411b82310af22afa03ec07d0075021e16984ba810701bc00e803b28b200049b18069005a156c0418615099a05845428256810701bc00e803b28b2156c000936300d200b400d8083217e058412b83310d6623ec0c18494810701bc000938d00d200ec016801d0036050c03c824904aa0f5c0128bd501060a1430d8367056a021c08a8aa8810f1464557808587da2eda041c001271a00b400d82b10106363c02c82b8810700b46cb407d803a0952037c01d0076006c579825480d301a4030806f0d16006c0009101007600740a1807d07e2072c5aa83df0dde095a03ec03b00d20184037801b003a051455f406f80c200b403482df0076007400080bd0692064c12c406980d2016a030c05900b700b40b74059800203da01fc6dd184900ee1fc802d861206dc01d8319005a0074a2c93890e26079400080cf271a13cc00d8dcc805b0794000938d26c6255c067802d068e050c05b837d26de18c496a8235192a2c0c2a38573160a27840ec88830a4a018479c82031e3d00ee0db8001271a07949b1895705de08d49b7801d00363fec0f28001271a4d8c4ab81b705de08d49b7890127121c4c06784f30036101405b82291162440414084bf1cda0ac46c1863318524bcc170802709a236ea016c1b70891007600e816f005a007401f8007028648b418486bf192a0c6401d886f097d00b600e803f000e006c0008229033200b202ac007115900fe00080070b1900b6003801b0002049c114401d800e01a200dc01d003600fc0748001271a00741e883c3003620f425c930920de14f420d925911260e549aa89ec8037006c01682ee803722bc02a801d00360f3c00080b7089216bc53f925d0d5e1d9c02c405580020f3c38782390786101402a805b005a31cc8bd8b0080b700049b183c3121200b4580405580020f3c387802d079e0f0c1e880b714be2c0c2778aec805b0074000823714fe03da00ec3d107860a8a00dc02d0036007402d8055056e106c0008143097e13042338633271a43e41f7871311e64dbc11a8b0515ce212c34181d3285d006e00e83cf07860f44000802d00361c3a00ec001003a0f4402a82b70d2a2dbc09c8a8d21ee48b41e783c326c61394833903913aa298cab881a50571007602a82b7079e0f0c1e8841b000201f4037856f06ea547c25c832f26c608dc272801d13ce081c4f784f7208501f602a82b7079e0f0c1e8841b0002062c23f84b9056e4d8c916823712120ae400ec631003901be8378055000252341e7800126c6419c02d83d114be397c82181731d8501a6000823680ab0f4478d805b00aa0f0c1e880b7208e397c80585671fed016e1e88001247901561e88f9714fe00b61e8903c804b02ac8598bcc803720f4260401980323f4c01f82bd16de40642408427004a00b400d83c9204a006c3638f051ca20ec4800402d9e023f4c15e8019203200b402a83c920de157402d879b107616ac2c28ffe80ab00fc2408427204900b6012901909022dbc01f842707ba393c016902920423c0c47b81770f3a205c3e5807d062a3d241708259221100b680c80251e02393c7a6879d0f9628e4837855d203e05dc84b8273062d)))) (q (q (ReplayFast.packedGroup 6 0x4d446b5403b860e000400985fd1f821eca015c621235645bc41486b1052e28ba00dc0010035003e34585a6801b00042fd400b9616000601f80010016003401a8036801b001c0a18001001601349fe400b8b8a002c1e980071f160f1c2e0809d1cb6004c81b8a7304da05dc8bd83331f75002e01f85c500160f440a1804f000e01d41e983c70b8254247f3800d1d263d740078e36801b00347058e231bf2387c009822304da1e5c2619114801b003476e8e67001f004c4ee400d801a05cc74e400d842a29cc2fb801321c9002e0a183d3078e01d402783d12a12002c10a80070b8200340098edd0f2a3a22006ca7314f64bb45c8400b853e001c000835d042a40247c8801314e6002c72e8ebf1e2e3d3c976856903f6226c08080fd0f2e04143f283831669002e0008ff8801331d46f54001805601d4005800f000e4dbc318821d084e1484004800d267e0002005c00b00ea003c2e08143000e00ec1ea848126de18c41e880010432139c205805b203d00ee9b7821c8057003c0038ce2801f170400580070bbe00ac2bf9189083246e473592110b8a0e5c8528bf3001e185c23d909d21f218d47c8400f801600fc03a8143005617042ef8419242217142bf90a5044242645f985b10b7a462425280350bea014c2ce8623001e04c4560403580ea085402f8058805707a401f400b8b8a050c00389cd000e00ac318800b083200d2005d189001500d6003802b0c62171401a80070bbe17fc3a3807324224ab41949213245d00d601d9199006a001c25e40358016462401a908f005500ee0ca8b1b001500d6255857f00764dbc2ef84a9169a10648dc8007006a0cda01dc0070b7e00ac2d983588057001c95d822e801f143c0a182e5071602c415087af08021fc40208497256a1252000c3d10002003c003803b028600ac4d482bd0086017c11b851c8057003c1e585b10286001c01d856d175250440e093a12576455c003823304321474021400f879617142d88143000e15b480c89a90bbe2ea4a08838d045a015c05993a1055a455c11989cc80030f4400080070076112413b823712ee147458289e100560472000c0690796001c000800f10ca53dc06980a503d101a600b940e80b72c2458184ed160101564d589a509da268a01dc03b0286001c026c277007f001c2e2858c8077001c01d847f010200f600b8a56807700ec00b856d06f60abc37683cb07a20b941ea800729c246dca40923712ee2c2457e8b0109e2031201dc017000e00ec2e6864b2686295a01dc3d1002e0f5424682f6806b004c7c54025a68e0cc2010c567030d007629688270f0a20a43bd8065026e007409d80b902cd005e01a82490076009401a800f0002034c9998939002e00f412a8baf230602bc010844b007e0134a0688991c3a0ee49e28b4f0d1a01541e488be80ab00040a194eb0ebe40da026c25528b21c542f085e3009a13244b8887b077200dc8f083c904f100fe49e889d0e5621ea010c035001e008400b94590002034c0878baf015e460c999803f127a227460a887b179a145c21e8650807f000401a800f002e00f40108baf230601e401f82b7060e01549e283dd09d2016a01fc001082200fc9e1405b82864f4a02ac001006a460c010800f01a6017c0a1851509d6541c61d8c6b11c642f48a78a42807b00d4007814310ca005c01d8035000224e408780d3007a015444c83b9076e08bc8f090792575015670e8715184256c41ed403d800250345c28036802f00d4000810f01a601ac0369333000e005c0f4805b13b6460402a80f4807700d4000810f01a601b401e89db00d200ec0f483cb00b607e41dc8055257500ee034803d0076000408780bd006a008400780d300de07e45d783b9076e0be4959822f23c24a02037c001021e003c49c8143045e0954962859b063e0bac9b381ad06ea4e8495d82a480d3000408780bd006a15d4007405b828600d4432800e80b349e4021403d8002043c05e80350042034c49c800713ae09540078001028600f4962950e807b00f4007403b8002043c05e8025006a0084007893901a617bc204803b000e275c2578255274e14c480592c5007b0bac16c867f054900ee01a800f0812000401280b70076416471680171e723b749478ac921ca0f2c7ba403b806a003c20880211dc500d600080d300be0fe40db81e5245a3214644855f0f22406425f87bd0c66456a016c12102461d72012c001042a043a010c1e50abe003a00ec8b303462ab200dd0c10679004692081b105aa0b74925874f05ca42041ad86672542021c86786170022006c18c89e32092430467784190c8615f200dc09b2aee17aa00cc0010c59003e00080d30002003c15e80191fa602dc01e801b07aa005c2b6842707963aac225801d1c9e226c7a3401d9c1e3bfc77b876f1df64ce477e401b80024094000800f1fa60af405b801b0792393c7808d6d1ffd006e000800f057a006400080b71c9e3c0480f92e91d55003e0078bfb001e000403a806d285a0db40a182490036007400381b704562ed41ed83e103d6022c61091e117aa19fc16c8aaf157e3bf4976844b0f921ff200ec0010036092403a806d285a0db436089db003a4dbc8c4857f27c2008412a89e90149008665480010286005c98283db07c20ed437795b914aa066c3a8844b1e6e1e3464b401b8002006a00ec0010036) (q (ReplayFast.packedGroup 6 0x18637786d5157e01843a2835480c31b543a286ef00c218fc05e80d680c3030436a87450e5a176432081791ad602cc0308eb8818305e43208078817b47a439682ff048602aa05cc64101720304028c6390c7e014205cc03901d101460008050816318fc07740ad8896042204ec023171d025e2ce8c7a80eb00044d6405d8002519a027c0012181012e00089ca806b02f40244023804600040344023813a00d42b58007004602b48f987012a72192430882ed1e76012411b822f097e3a6c1094035800e012c01a83d107a6101400380ad23e652f4011809d00be013c03a805d02d901d6011809d00ea02b40008035010e0f4c1e8804f017a0f1c003831906a60d540d781b309821c441808a7d01d90176000859d019e2b14a3488290fd2025c02e8d6527f5025e621892b125e2a5c5bb8c0280bb09ac5c88a80806b00040688023000e0274260844b08923c049768fd3006a012e11b8048804700ec2e58007045e027400080231abe0174106803d013a001c91c81b10095008e2e585b9000e08bc04e8001015a48e405c81b300ba008c04b40ad800200f204ec001013a00f204bc007045e0d2c02e803680cf02dc686826705f9012606580010a3e012457080ad012e0124177806704c20c9c58440ad80920bbc46c832514bd025e02482ef04c20c6457b406780ce0124135803b02da231446389e10bae2c0a033c06d00930c1c01d82ef04c20c941938319019605b42f380ad04c6020403e805701120234037945715be1cc427d80e11052209494b93f5012e1f1403386270c5203ec86c92490cae09ec11d8048815b0bbc13080cb0bce0c64193832515022eec481890717962ddc5e240678d420cfc3e281c304ba436201dc0cb0e9600042fc80ad0a0a494c34885df00ce098401d92a1096e0502056c00113961d2c2fc85db016202b403386f729e20bbc2f38af9127e00ec1aa8319113d019e0338260818f000406340a1867e028411e4055a4e20f7a028c051061d012e028804a802f005c02a40ef80a20942076c01704bd03a600b81d081cf005c0c440e5802e572a06fc0172729013e00b804e81b7005c28e4023802e008a05ac0170169035e00b92da81ab005c2e840d3802e0882068c0170919030e00b80c2819f005c94840cd802e32fa065c0172bc5031e0288b88818b005c7ca40b980a2247205bc01729b502ce02890c8816301446a640af80a21322056c051129502ae02885c88153005c4b440a7802e3772052c051183d025600b90988127014461e408d802e2222044c0171109021e00b8420810b005c0f34083802e267a040c017133101f600b89aa80ef005c4cd4073802e265a038c017134901be00b896080db005c4bb406b802e261202dc0171325016600b89a680af005c4b34053802e268a028c01705c90136283888c8097307c05e86150c764962020c00124b500ee2f38039047e01e4162403980021dfc0008fc08057143405640278002494a008c011046d009634a818b0a1a395a00cce3500563d6c0038fbf1dca00947de80391f3e009c12c82ef078a08547d38f4d0f420062012c0411d2213a401c8f9f1dca00946e582250075009677280411d2213a401c8f9f00563d6c3068341004a4bb493f905e808300ac7ad80071c6a09641c44039804e0f0c7d38e35051e372c0158f5b000e3efc6a48ee4803315843fb8841003100ae71a804100723e7c0158e91004e3b943ca92f71f7a112c1e283b11f4d01067dd8fbf00563a4401383d302ea065c0208027002e0004210802b1d2200e47cf83d31f7a116c71a83c71f4e0adc9a1835506a61dbc25f871503663edc24f825e80833efc00081f68073009c01c8027079e3ef4013828f056e38d41e18fa71dca089c0c0403f80fe037c3be8d6080730f447df402b807200aca46403b86da3b947de92ed1856417c01d8fba807300e428f403b900a02a201cc02b056e089c772802707a23e7c2b48dcb1c6a4d3c3cf8769078e3e9c03f92ee80570adc03a801709e9009e00b800d091a3eba012c36d1856001c3068fbf1dca3c8401c87e30f42248a00dc0012a4d00460a180770002430400d874b004a004419e40258002050c03b925300364c7417295271396496c2ed894b09721d2c86082210056137200dc01b028601dc00087368037050c03b822f001a2c6c013802500362aea013c14300ee085413b822f00a201c401391fd0002494c02f803b002643e4771939104aa096463486df07ae0b24a4c803f18d900ee5448e891f163b7426081fb08961e7c53492ed13a6388a00dc04b028601dc25f803b01ae006c87c874700820cdc7ad404b828601dc117804396360032012c001028601dc92990c1044200943a5931d2a4e11ec25c802b867a043484e4025828601dc006802516361112012c14300ee0004929822f00a247f412c81ff04aa09dc01d84e9001a101410a90990bce017c0258025023e010c3268e8901ae006c5ae82130e5e3e2c76e831f05da2b7410d802b100d010e021958f21f1010e00080bd0bf21cbc01fce5b0026047c006840502863ae408c8ee31bba129c31080b9067e059a012c14321320004929804b04b200349f68f8b0026079c20c80b5039250ac012403b80020c1c12c80010286137401d803f0083143c0c8403f8c9a1ecc183800124a64304006840702f2566c35395d30cd2) (ReplayFast.packedGroup 6 0xc94010910f004d0066015802304b1000601980070016007c0ee802b23e600c40bc82b702da0074013873b275220a441588310ef61db400c8001235604fc0d3817103a9000600f80bb00c600041678025039a05a417340198066001c0158327003100ce1a3800c80630c9c028402d889601e433980ad016e09ac17e400180022c12015c00116d900a600080c2804f000454b402580022fc2010c0011805007e0008058803b0004514401b8002310a009c00112550046000892e801f0004034400980020022006c0010079002e00080de80132f2c03e826b18850016068800180020122001c07d00e2015c39480808003004400280010bce0854004800b001a4f54821807f0006003c0108b6f05a23b0a007c0050002179c10a8009001600349ea90431fee17dc0bb817300323b0c073801a801b00240058031000a000c10a80010bce00341e190092016219c7a6900d0f3620ec2d486b90dca401a005c0030002002c72383c30bf5002e004800b1b32000472f82150bce1614687400b80120004a6a8e5f000608542f3800d0786009472382592142039c420851b1c05002670a80011e36001400080090016000c2f385851e2e36bc012825901ce2e44738802f255e2b643b1855d012e1f941bd84731ac23c2a005c0031df20f0c0064009800a000c00085e71e363c5c006841907863be403f8585001600245998f1d0d8a168c41f876925dd002e02380451dea4dbc763400980062dbc73880051722000478d800d07863be42c283610bce3c5c0148ad90a6a00fc788800f1e15001600183cf0019000e10a80010bce000c0028feb1c7e3f342c28d751dd90016012800100060f6c1ef841904b2002407380050896002c5e786ef110250dc14480951d7251bc0334005842a4bb40028e1480170254000825921ce039c12a804f08962f9c49884c10972537414484a3016a50ac06281c88013009400082590bce000c1ef82150462010c7fd88b122024df46ba940b21ce1614009839d1fe1001610a80010bce00149768f1a800b00cc97693211df1000e00582150002179c00683c5003e0094013927b0b36022c261800904562a2412c80e7053e001471f8fe71dda3c9c74e8f4d1aea05cc3cf8537212e1da404c8003138e099ca1a8006800b08540028f1700564bb2002c215003a0a7c115805f080a0adc01592ed1b6e3cac8798ec7172239c429b87db0fc61f7c38f87a30eea20740018005040a1404a5481068057112c89393771ac9007672e8e15103e380a004c01f001a0f14004801d1161002601580330bce0854118804322024df400484fd25da219c22d8df116e25542015c5e7042a00046e78e3f1fce00a405f8a8904623bb40218867212e44045bf817316e23a72013d1e30049007e00f8025813601d4088401f800200341e290431fd6085400f82591e36039c976845b1d85007e000800d1ff60076a2e8230803702fc6f740139b9e36bc6f891e51b41001e01e801b143a01dc032803d00ee001c00e8a8b00262872003c765000e00d200ec077019a304400f80d50a5e20ac3b680a30192023c0488165143a01dc608801f019a035448a8919003a19cc3a5804b007608540208bbd0bb63ccc60680af1a1a49347228125005a1f0c166401380ee0334608801f01aa14bc415876d014603241f188250ff2245448c816502f2305c012801323ae528c89b802f024604840da4025819a304400f80d50a5e01dc415876d014603240b283e30046304c043827103fa01fc40b93a6803f01dc39d873502da001c60b401d819a287460b807702c601940b680f317ca20943fc800d00462ef420c8c091b7e009c21d8f87075230341be81332915006e0058c08802b13ec86b8827109a1e1441287c51062105c39a833b20ba49240a5817d0d421ca404786cf0c1207bc0508015049d001e0bc801d00f2007c0128007003600dc3a29065005600dc3a28aa50a0a2ec46ca402b8e8a0094003803720ca05e400e8079003e006c65a8aa50a0a28dc5d883cf04b62f5c072401d803e007200ac09f00290076011957480371d1401d801b018e00ac02e401b989605e40548051060e00dc209802300720ce43a1827327260adc00d818b09d2007454b40398076104c0328037003e031c01c82b70d2900e67c582d300f6304a012c023006e009200fc03b007200ac00f803c80570144190801f02f2008c01b87450b86107c0068cc705a600ac1e78085097215c40a98093094621da01cc17900462dac03584130072508c04d8040807329cc0288307006e00e418e82d516da2d7c0c5873f029613a445c815f2999014601b829900a200ec16a803c80a300dc01180e2806f014402a803700c2029487b90df0b19029602882d500750156028805512f21a2c9a1405581660146028803c806f015493c80370bb2029461c8419012a0fd2052c055006e25e4345874506aa00f201bc6390c7e02941c380870e3a015493c80b1006d015602a8a8d00aa18e431f8387051200f202ac63f0c820dec0bc864100aa01e405c8061157e034c578818c80ab014431f864121ee02c41bd80370c7e18e43208caf0156008c0308087076e0152058c74514164d7470e80b080c300ec03086ef0c8205e403c8e9102f21904033801f299902ce059803a817b09ac02b40618c7e18e40308387007600f4059c01f0135))) (q (ReplayFast.packedGroup 5 0x128200ac0090022020c00786ab235d000e009800f004621d4008807d000200140058057236620943e284fb000e0234044873f0102000c0a5830d11d2161c45c85a10bd20a6c01792490c164b2c06e876301b2467c29d4013813a003a003c033000e0044009807d237e003a009c00b0022004c02b800f000a008c44b88750101004e009800d001e0044004894d0105004e008801300b6003c9048009010600cc00381e3064a1d3445d924106460134039806d002e08042878e1a802705b400480110106003c000800b00b60cfc2ea806f03b20994036800d03c652f4192941f059e013403e807300a6196c1f4401180360064008800f000200140058023179600c4193816d141209c49d48ae110521c9c42b8bb9002606ec27487b880230124007800b00021cfc002801102da5794447830706320064481890714122a045dd84fb0296005407d88b88023003c00581dd0002001400e94bd00524ea441288270f8a1e141358903120e2a0427d801f17760c34008401f801e008c43a401d859e00a40048001038e002c15b800f00021cfc00f801d0f7e4a8a00fc001001613ec13580138002002c0098bb8803b00041358a80803729640004015a1ae209c3c281dd002a03fc89a4013a1ae20a442b873f28610046924913501ba05f40178014801300445a4801100020024003827300b50026004809d15020046006800f0002002405e8001002205b4005826504d6078c036806f297a507c0ec82b7059e01f49e8807280230004004800b0e7e001400c806b00ae0c94107806f111e22ec15b807301b64ec2004c00902da00340088031001d0046008800104d6006c00584f903a6000400293b9104e1e140b2844b002601f200dc00902da00440068001003601ac18c888f04ca01b200dc011003309ac0004013810202dc89a4011801205b45a4801100620032008cbcb0002001400581d309f24ee402d800902da112c4138785169209cc003803b02ca223c18c82fd226a2eea004c00f00220adc33981650012029c00091f3005a01f2004c00f00220adc000816504e6001c8f9802d00110046007800b03a60044009862b00f9004e0058001000a059400c8013000100460068001000a002c8f980110052006639f948301d50046008800b00021cfc039806f059e036c5e440118016074c000800509f24ee4414885702ca1cfc006801100364dcc15b80188037000400581d3000a13e49dc882910ae196c1488673058219f200cc001000a002c8f988f9002700b451640118016074c000800509f24ee441488570016000439f943113e500060028033000e00ac00580010036006400980110632) (q (ReplayFast.packedGroup 1 0x439f8005004600340098057000600c4193854b02da094c029806f047213bc4118829104a1dec3e28811002a0204351916b05d2053c0b881cd21a2) (ReplayFast.packedGroup 0 0x1a000415b800f23e6000a000c00700120044041800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36751 : (runProg 6 (evenMask 217) (s36751,get4 s36751 0) p36751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h44 h52 h70 h76 h82 h87 h88 h90 h100 h102 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,Z7802,(R u1 Z4 1)⟩,⟨Z922,(R (R (R Z4948 u22 22) u76 76) u112 112),Z922,Z922⟩,⟨Z2028,(R (R (R Z5528 u26 26) u90 90) u112 112),Z2028,Z2028⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6897 u70 70),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3988 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1274,(R (R (R Z5088 u26 26) u87 87) u90 90),Z1274,Z1274⟩,⟨Z2177,(R Z5819 u112 112),Z2177,Z2177⟩,⟨Z3100,Z7111,Z3100,Z3100⟩⟩,⟨⟨Z472,(R Z4312 u22 22),Z472,Z472⟩,⟨Z1496,(R (R Z5230 u26 26) u90 90),Z1496,Z1496⟩,⟨(R Z2370 u38 38),(R Z6203 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3234 63),(R (R (R Z7275 u52 52) u82 82) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,Z4783,Z697,Z697⟩,⟨(R u36 Z1771 36),(R Z5355 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2645 u116 116),(R (R Z6703 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3439,Z7671,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,Z7828,(R u65 Z31 65)⟩,⟨Z978,(R (R (R Z4972 u26 26) u76 76) u90 90),Z978,Z978⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5565 u26 26) u90 90),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2958 113),(R Z6971 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4072 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,Z5143,Z1371,Z1371⟩,⟨Z2218,(R Z5859 u112 112),Z2218,Z2218⟩,⟨(R u63 Z3128 63),(R (R Z7142 u52 52) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4392 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1535,Z5261,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6463,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7350 u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4820 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1831 36),(R (R Z5399 u22 22) u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2764,(R (R Z6745 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3496,(R (R Z7702 u52 52) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3817,(R Z7848 u44 44),(R (R Z87 u70 70) u82 82)⟩,⟨Z1057,(R (R Z5008 u76 76) u112 112),Z1057,Z1057⟩,⟨Z2130,(R (R Z5584 u26 26) u90 90),Z2130,Z2130⟩,⟨Z3003,(R Z7000 u70 70),Z3003,Z3003⟩⟩,⟨⟨Z366,(R Z4194 u87 87),Z366,Z366⟩,⟨Z1403,(R Z5188 u112 112),Z1403,Z1403⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6015,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3189,Z7169,Z3189,Z3189⟩⟩,⟨⟨(R Z590 u44 44),Z4542,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5308 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6560 u52 52) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R (R Z7458 u52 52) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4890 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R (R Z5424 u26 26) u87 87) u90 90),Z1923,Z1923⟩,⟨(R u102 Z2793 102),Z6820,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3585,(R (R Z7731 u52 52) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3868,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u24 Z1187 24),Z5060,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2158 u44 44),(R Z5698 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3045 127),(R (R (R Z7035 u52 52) u70 70) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4254 u22 22) u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R (R (R Z5208 u26 26) u87 87) u90 90),Z1447,Z1447⟩,⟨Z2343,(R (R (R Z6091 u52 52) u70 70) u116 116),Z2343,Z2343⟩,⟨Z3215,(R Z7241 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5329 u22 22) u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z6642 u52 52) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7646,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z5507 u87 87),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R u127 Z2846 127),(R (R Z6866 u52 52) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R (R (R Z7760 u44 44) u52 52) u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7812 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z952,(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),Z952,Z952⟩,⟨(R u36 Z2036 36),(R (R Z5534 u26 26) u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3995 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R (R Z5103 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,Z5831,Z2181,Z2181⟩,⟨Z3110,(R (R Z7115 u52 52) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4316 u26 26) u87 87) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1503,(R (R Z5234 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u102 Z2382 102),(R (R (R Z6222 u52 52) u82 82) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R Z7279 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,(R Z4788 u22 22),Z709,Z709⟩,⟨Z1808,(R Z5365 u22 22),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z6708 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R Z7678 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7832,(R u1 Z36 1)⟩,⟨(R u24 Z987 24),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2104,(R (R Z5570 u26 26) u90 90),Z2104,Z2104⟩,⟨Z2976,(R (R Z6977 u44 44) u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),(R Z4100 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,Z5167,Z1381,Z1381⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z7154,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1542,Z5266,Z1542,Z1542⟩,⟨(R Z2476 u44 44),Z6503,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7367 u52 52) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4824 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z5405 u22 22),Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6758 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3517,Z7712,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1072 u87 87),(R (R Z5032 u76 76) u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2135,(R Z5604 u112 112),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z7016 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z375,(R (R Z4200 u26 26) u90 90),Z375,Z375⟩,⟨Z1413,(R (R Z5193 u22 22) u87 87),Z1413,Z1413⟩,⟨Z2316,(R Z6031 u70 70),Z2316,Z2316⟩,⟨Z3196,(R Z7194 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z620 15),(R Z4658 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u24 Z1617 24),(R (R (R (R Z5313 u22 22) u26 26) u87 87) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),(R (R Z6591 u52 52) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z7472,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4903,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1955 102),(R (R (R Z5429 u26 26) u87 87) u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2797,Z6827,Z2797,Z2797⟩,⟨Z3596,(R (R Z7738 u52 52) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3876,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u24 Z1191 24),(R Z5069 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2165,Z5729,Z2165,Z2165⟩,⟨(R u127 Z3056 127),(R Z7046 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1473,(R Z5215 u87 87),Z1473,Z1473⟩,⟨Z2348,Z6127,Z2348,Z2348⟩,⟨Z3219,(R (R Z7252 u44 44) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z677,Z4757,Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5335 u22 22) u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6659,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7650,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4933 u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,(R (R Z5514 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u24 Z2863 24),(R Z6876 u44 44),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3654,Z7765,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7819,(R u65 Z23 65)⟩,⟨Z967,(R (R (R Z4962 u76 76) u87 87) u112 112),Z967,Z967⟩,⟨(R u36 Z2047 36),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2940 113),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,(R Z4034 u112 112),Z258,Z258⟩,⟨Z1341,(R (R Z5109 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2185,(R Z5839 u112 112),Z2185,Z2185⟩,⟨(R Z3119 u116 116),(R (R Z7125 u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z503,(R (R Z4372 u26 26) u90 90),Z503,Z503⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5243 u112 112),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2393,Z6335,Z2393,Z2393⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7284 u44 44) u52 52) u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4797 u22 22),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1812 u100 100),(R Z5370 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),(R Z6721 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R (R Z7682 u52 52) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R (R Z7837 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4984 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R (R Z5575 u26 26) u90 90),Z2110,Z2110⟩,⟨(R Z2988 u26 26),(R Z6985 u70 70),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4116 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,Z5175,Z1390,Z1390⟩,⟨Z2238,(R Z5871 u112 112),Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z7159,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4412 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u90 90),Z5293,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2510 49),Z6535,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7389 u44 44) u52 52) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4876,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R (R Z5413 u22 22) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6763 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3553,Z7716,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5050 u76 76),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2143,Z5640,Z2143,Z2143⟩,⟨(R Z3017 u90 90),(R Z7021 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z401 u70 70),Z4228,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1427,(R Z5200 u22 22),Z1427,Z1427⟩,⟨Z2327,(R Z6067 u70 70),Z2327,Z2327⟩,⟨Z3201,(R Z7229 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R Z4694 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1648,(R (R Z5319 u22 22) u87 87),Z1648,Z1648⟩,⟨(R u113 Z2535 113),(R Z6611 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u112 112),(R (R Z7486 u52 52) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1962 102),(R (R Z5460 u87 87) u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,(R (R Z6853 u52 52) u116 116),Z2806,Z2806⟩,⟨Z3614,(R Z7749 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3880,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1201 24),(R (R Z5073 u22 22) u87 87),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2169,Z5746,Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R (R (R Z7050 u52 52) u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4288 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z5220 u87 87),Z1481,Z1481⟩,⟨Z2354,Z6147,Z2354,Z2354⟩,⟨Z3223,(R Z7256 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z688,Z4766,Z688,Z688⟩,⟨(R u36 Z1727 36),(R (R (R Z5339 u22 22) u26 26) u90 90),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6675 u44 44),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3417,Z7660,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4937 u22 22) u76 76) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2009,(R (R Z5518 u26 26) u90 90),Z2009,Z2009⟩,⟨(R Z2880 u52 52),(R (R Z6882 u52 52) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3665,(R (R Z7773 u52 52) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R (R (R Z7824 u44 44) u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z972,(R (R (R Z4966 u26 26) u76 76) u90 90),Z972,Z972⟩,⟨(R u102 Z2059 102),(R (R Z5559 u26 26) u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2952 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4060 u22 22) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,(R (R Z5113 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2189,(R Z5849 u112 112),Z2189,Z2189⟩,⟨(R Z3123 u116 116),(R Z7132 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4379 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1528,Z5247,Z1528,Z1528⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6438 u52 52) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7289 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4814 u26 26) u90 90),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1817,(R (R Z5393 u22 22) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R (R (R Z6728 u52 52) u70 70) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,(R (R Z7686 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R Z7844 u44 44),(R u1 Z45 1)⟩,⟨Z1023,(R Z4990 u76 76),Z1023,Z1023⟩,⟨Z2119,(R (R Z5579 u26 26) u90 90),Z2119,Z2119⟩,⟨Z2992,(R Z6994 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z356 24),Z4172,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1399,Z5184,Z1399,Z1399⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5991,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3177,(R (R (R Z7164 u44 44) u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z579,Z4428,Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5299 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6551 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R Z7431 u52 52) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4881,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2789 102),Z6780,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3572,(R Z7723 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5055 u76 76),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2153,(R Z5649 u112 112),Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R (R Z7027 u44 44) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4242,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5204 u22 22) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,(R Z6079 u70 70),Z2339,Z2339⟩,⟨Z3211,(R (R Z7233 u44 44) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),Z4722,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1656 u88 88),(R (R Z5325 u22 22) u87 87),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2539 113),(R (R Z6620 u52 52) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,Z7639,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z765 15),(R Z4918 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5491 u87 87),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u63 Z2826 63),Z6862,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,Z7755,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3885,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1235,(R Z5083 u22 22),Z1235,Z1235⟩,⟨Z2173,Z5750,Z2173,Z2173⟩,⟨(R Z3094 u44 44),Z7070,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R (R Z4298 u22 22) u112 112),Z459,Z459⟩,⟨Z1491,(R (R Z5224 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2361,(R (R Z6160 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3227,(R (R (R Z7269 u52 52) u82 82) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z693,Z4773,Z693,Z693⟩,⟨(R u102 Z1757 102),(R Z5346 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2633 113),(R (R Z6690 u52 52) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3433,Z7667,Z3433,Z3433⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z4941 u22 22) u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2022,(R (R Z5524 u26 26) u90 90),Z2022,Z2022⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6891 u70 70),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3680,(R (R Z7791 u52 52) u116 116),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R Z7803 u44 44),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4949 u22 22) u76 76),Z940,Z940⟩,⟨Z2029,(R (R Z5529 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2912,(R (R (R Z6898 u52 52) u70 70) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z3992 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,(R Z5091 u87 87),Z1277,Z1277⟩,⟨Z2178,(R Z5824 u112 112),Z2178,Z2178⟩,⟨Z3101,Z7112,Z3101,Z3101⟩⟩,⟨⟨Z477,(R (R (R Z4313 u26 26) u87 87) u90 90),Z477,Z477⟩,⟨Z1497,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1497,Z1497⟩,⟨(R u102 Z2379 102),(R Z6207 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3235 63),(R Z7276 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R (R Z4784 u22 22) u87 87),Z703,Z703⟩,⟨(R u36 Z1772 36),(R Z5357 u22 22),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2700,(R (R Z6704 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3451,(R Z7673 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7829,(R u65 Z32 65)⟩,⟨(R u24 Z981 24),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2083,(R (R Z5566 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2961,(R Z6972 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z4080 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R Z5144 u112 112),Z1375,Z1375⟩,⟨Z2219,(R Z5863 u112 112),Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R (R Z7149 u52 52) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4400 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1536,Z5262,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6482 u52 52) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7355,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4821 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5400 u22 22),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R Z2774 u38 38),(R Z6752 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3498,Z7705,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7849 u52 52) u116 116),Z88⟩,⟨Z1058,(R Z5009 u76 76),Z1058,Z1058⟩,⟨Z2131,(R (R Z5585 u26 26) u90 90),Z2131,Z2131⟩,⟨Z3005,(R (R Z7004 u44 44) u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u24 Z367 24),(R Z4196 u87 87),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1404,(R Z5189 u112 112),Z1404,Z1404⟩,⟨Z2295,(R (R Z6018 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3190,(R (R Z7170 u52 52) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z591 u44 44),Z4548,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5309 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6571,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R Z7465 u52 52) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4894 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1951 102),(R (R (R Z5426 u26 26) u87 87) u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2794,Z6821,Z2794,Z2794⟩,⟨Z3586,Z7733,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨(R u24 Z1188 24),Z5062,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2159 u44 44),(R Z5702 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3049 127),(R Z7040 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4256 u22 22) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1468,(R Z5209 u87 87),Z1468,Z1468⟩,⟨Z2344,(R (R (R Z6092 u52 52) u70 70) u116 116),Z2344,Z2344⟩,⟨Z3216,(R (R Z7243 u44 44) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z669,(R (R Z4747 u76 76) u112 112),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5332 u22 22) u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z6643 u52 52) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R Z7647 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z787 79),(R Z4924 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R (R Z5509 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6868,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R Z7761 u44 44),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7815 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z964 u87 87),(R (R Z4953 u76 76) u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u36 Z2037 36),(R (R Z5535 u26 26) u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2927 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3996 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R (R Z5104 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R Z5832 u112 112),Z2182,Z2182⟩,⟨Z3113,Z7117,Z3113,Z3113⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4369 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1504,Z5236,Z1504,Z1504⟩,⟨(R u102 Z2383 102),(R (R (R Z6223 u52 52) u82 82) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R (R (R Z7280 u52 52) u82 82) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,(R Z4791 u22 22),Z710,Z710⟩,⟨Z1809,(R Z5366 u22 22),Z1809,Z1809⟩,⟨(R u113 Z2727 113),(R Z6713 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R (R (R Z7679 u44 44) u52 52) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7833 u44 44),(R u1 Z37 1)⟩,⟨Z1004,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1004,Z1004⟩,⟨Z2107,(R (R Z5571 u26 26) u90 90),Z2107,Z2107⟩,⟨Z2977,(R Z6978 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),(R Z4104 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,(R Z5168 u112 112),Z1382,Z1382⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R (R Z7155 u52 52) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4409 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1546,Z5267,Z1546,Z1546⟩,⟨(R Z2477 u44 44),Z6519,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z7374 u52 52) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4825 u26 26) u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1892 u38 38),(R (R Z5408 u22 22) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6759 u44 44) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3524,(R Z7713 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1074,(R Z5033 u76 76),Z1074,Z1074⟩,⟨Z2136,Z5605,Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R (R Z7017 u44 44) u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z386,Z4204,Z386,Z386⟩,⟨Z1414,(R (R (R Z5194 u22 22) u26 26) u90 90),Z1414,Z1414⟩,⟨Z2318,(R (R Z6034 u70 70) u82 82),Z2318,Z2318⟩,⟨Z3197,(R (R (R Z7199 u52 52) u82 82) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),(R Z4660 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z5314 u22 22) u87 87),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R (R Z6592 u52 52) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7480 u44 44) u52 52) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z758,(R Z4904 u76 76),Z758,Z758⟩,⟨(R u102 Z1956 102),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2798 102),(R (R Z6836 u52 52) u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3602,Z7741,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z173,Z3877,Z173,Z173⟩,⟨(R u24 Z1192 24),Z5070,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2166,Z5735,Z2166,Z2166⟩,⟨(R u127 Z3057 127),(R Z7047 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4282 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z5216 u87 87),Z1478,Z1478⟩,⟨Z2349,Z6131,Z2349,Z2349⟩,⟨Z3220,(R Z7253 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z678,Z4760,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5336 u22 22) u26 26) u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6662 u52 52) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7651,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2004,(R (R Z5515 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u24 Z2869 24),(R (R Z6878 u52 52) u116 116),(R u24 Z2869 24),(R u24 Z2869 24)⟩,⟨Z3656,(R (R Z7766 u52 52) u116 116),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7820 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R (R Z4963 u76 76) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u36 Z2048 36),(R (R Z5539 u26 26) u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2943 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4052 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1343,(R (R Z5110 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2186,(R Z5843 u112 112),Z2186,Z2186⟩,⟨Z3120,Z7129,Z3120,Z3120⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4376 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1524 u22 22),Z5244,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u102 Z2394 102),(R (R Z6338 u52 52) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4799 u26 26) u87 87) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1813 u100 100),(R Z5371 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6724 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,Z7683,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7839,(R u1 Z42 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z4987 u76 76) u112 112),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2112,(R (R Z5576 u26 26) u90 90),Z2112,Z2112⟩,⟨(R Z2989 u26 26),(R (R Z6987 u44 44) u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,Z5177,Z1392,Z1392⟩,⟨Z2240,Z5872,Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R (R Z7160 u52 52) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4413 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1550,(R Z5294 u112 112),Z1550,Z1550⟩,⟨(R u49 Z2511 49),Z6539,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z7391 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4878,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R (R Z5414 u22 22) u112 112),Z1897,Z1897⟩,⟨Z2783,Z6764,Z2783,Z2783⟩,⟨Z3559,Z7717,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5051 u76 76) u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2144,(R Z5643 u112 112),Z2144,Z2144⟩,⟨Z3018,(R (R Z7022 u44 44) u70 70),Z3018,Z3018⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4232,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1429,(R Z5201 u22 22),Z1429,Z1429⟩,⟨Z2328,(R Z6071 u70 70),Z2328,Z2328⟩,⟨Z3208,(R Z7230 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R Z4696 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1653 u88 88),(R (R Z5320 u22 22) u87 87),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2536 113),Z6615,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R Z7594 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),(R Z4910 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1964 102),(R (R Z5484 u87 87) u112 112),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2814 63),Z6856,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R (R Z7751 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1202 24),(R (R (R Z5074 u22 22) u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2170,(R Z5747 u112 112),Z2170,Z2170⟩,⟨Z3071,(R Z7051 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R Z4290 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z5221 u87 87),Z1482,Z1482⟩,⟨Z2355,Z6155,Z2355,Z2355⟩,⟨Z3224,(R (R Z7260 u44 44) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z689,(R Z4768 u22 22),Z689,Z689⟩,⟨(R Z1737 u38 38),(R Z5340 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R (R (R Z6678 u44 44) u52 52) u116 116),Z2594,Z2594⟩,⟨Z3418,(R Z7662 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2010,(R (R Z5519 u26 26) u90 90),Z2010,Z2010⟩,⟨Z2888,(R (R Z6884 u70 70) u82 82),Z2888,Z2888⟩,⟨Z3666,(R (R Z7779 u52 52) u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R Z7825 u44 44),(R u65 Z28 65)⟩,⟨Z973,(R (R (R Z4967 u26 26) u76 76) u90 90),Z973,Z973⟩,⟨(R u102 Z2060 102),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2953 113),(R Z6928 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R (R Z5114 u26 26) u90 90),Z1366,Z1366⟩,⟨(R Z2212 u44 44),Z5851,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,Z7133,Z3124,Z3124⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4380 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1529,(R Z5254 u112 112),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6439 u52 52) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z7290 u52 52) u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4815 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1819 36),(R Z5394 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2745 113),(R Z6731 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,Z7690,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R Z7845 u44 44),(R u65 Z63 65)⟩,⟨Z1038,(R Z5004 u76 76),Z1038,Z1038⟩,⟨Z2121,(R (R (R Z5581 u26 26) u90 90) u112 112),Z2121,Z2121⟩,⟨Z2994,(R Z6995 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u24 Z359 24),(R Z4174 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1400,Z5185,Z1400,Z1400⟩,⟨(R (R Z2291 u76 76) u112 112),Z5999,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3182,(R Z7165 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R Z587 u44 44),Z4452,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5300,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6555,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z7446,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4882,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,(R (R Z6790 u52 52) u116 116),Z2790,Z2790⟩,⟨Z3575,(R (R (R Z7724 u44 44) u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1130 24),(R Z5057 u22 22),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2154,Z5651,Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7028 u44 44) u52 52) u70 70) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4244,Z406,Z406⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5205 u22 22),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2340,(R (R Z6083 u44 44) u70 70),Z2340,Z2340⟩,⟨Z3212,(R Z7234 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z657 79),Z4724,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1657 u88 88),(R (R Z5326 u22 22) u87 87),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2540 113),Z6631,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7640 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z4920 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z5503 u87 87) u112 112),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2834 127),Z6863,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,(R (R Z7756 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,(R Z3976 u76 76),Z194,Z194⟩,⟨(R Z1259 u26 26),(R (R Z5084 u22 22) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2174,Z5751,Z2174,Z2174⟩,⟨(R (R Z3095 u44 44) u52 52),Z7107,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z460,(R (R Z4300 u22 22) u112 112),Z460,Z460⟩,⟨Z1493,(R (R Z5227 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2364,Z6163,Z2364,Z2364⟩,⟨Z3228,(R Z7272 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z694,Z4776,Z694,Z694⟩,⟨(R Z1762 u100 100),(R (R Z5348 u22 22) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z6691 u52 52) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R Z7668 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4944 u22 22) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2024,(R (R Z5525 u26 26) u90 90),Z2024,Z2024⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6894 u70 70),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3683,(R (R Z7794 u52 52) u116 116),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R (R Z7805 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z941,(R (R Z4950 u22 22) u76 76),Z941,Z941⟩,⟨Z2030,(R (R Z5530 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u49 Z2914 49),(R Z6899 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3993 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,(R Z5099 u87 87),Z1280,Z1280⟩,⟨Z2179,Z5827,Z2179,Z2179⟩,⟨Z3107,(R Z7113 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4314 u26 26) u87 87) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1499,(R (R Z5232 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2380,(R (R Z6215 u44 44) u82 82),Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R Z7277 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R (R Z4785 u22 22) u26 26) u90 90),Z704,Z704⟩,⟨(R u36 Z1773 36),(R (R Z5359 u22 22) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2706 49),(R (R Z6706 u52 52) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7676,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R Z7830 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u24 Z982 24),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2084,(R (R (R Z5568 u26 26) u90 90) u112 112),Z2084,Z2084⟩,⟨Z2965,(R Z6974 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R Z4092 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1376,Z5145,Z1376,Z1376⟩,⟨Z2223,(R Z5864 u112 112),Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z7152,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4404 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1540,(R Z5264 u112 112),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6484 u52 52) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7357 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5402 u22 22),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R Z2775 u22 22),(R Z6756 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3500,(R Z7707 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R (R Z7850 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R Z1070 u87 87),(R Z5010 u76 76),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2133,(R (R Z5586 u26 26) u90 90),Z2133,Z2133⟩,⟨Z3008,(R (R (R Z7006 u52 52) u70 70) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4197 u26 26) u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1411,Z5191,Z1411,Z1411⟩,⟨Z2300,(R (R Z6019 u52 52) u116 116),Z2300,Z2300⟩,⟨Z3194,(R (R Z7171 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5310,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6587,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z7470,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4898 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1952 102),(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2795 102),Z6822,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3589,Z7734,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3874,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 Z1189 24),Z5066,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2163,(R Z5704 u112 112),Z2163,Z2163⟩,⟨(R u127 Z3050 127),(R Z7041 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4258 u22 22) u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R Z5211 u87 87),Z1470,Z1470⟩,⟨Z2345,(R Z6098 u70 70),Z2345,Z2345⟩,⟨Z3217,(R (R (R Z7245 u52 52) u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5333 u22 22) u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6644 u52 52) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,Z7648,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z792 79),(R Z4926 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,(R (R Z5510 u26 26) u90 90),Z1978,Z1978⟩,⟨(R Z2855 u87 87),(R (R Z6871 u52 52) u116 116),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3642,(R Z7762 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z7816 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z965 u87 87),(R (R Z4955 u76 76) u87 87),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2038,(R (R Z5536 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u49 Z2930 49),(R (R Z6909 u70 70) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4020,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1286 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2183,(R Z5834 u112 112),Z2183,Z2183⟩,⟨Z3116,Z7121,Z3116,Z3116⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4370 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1510,Z5240,Z1510,Z1510⟩,⟨(R u102 Z2391 102),(R (R (R Z6224 u52 52) u82 82) u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3244 63),(R Z7282 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z713,(R (R Z4795 u22 22) u112 112),Z713,Z713⟩,⟨Z1810,(R Z5367 u22 22),Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z7680 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7835 u44 44),(R u1 Z38 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R (R (R Z5573 u26 26) u90 90) u112 112),Z2108,Z2108⟩,⟨Z2986,(R (R (R Z6979 u52 52) u70 70) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4106 u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z5173,Z1388,Z1388⟩,⟨Z2236,(R Z5869 u112 112),Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z7157,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4410 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1547 u90 90),(R Z5288 u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2478,(R (R Z6522 u52 52) u116 116),Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z7379,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4845 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R Z5411 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6760 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3545,Z7714,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1075 u87 87),(R (R Z5047 u76 76) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2141,Z5606,Z2141,Z2141⟩,⟨(R Z3015 u90 90),(R Z7018 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z397,Z4210,Z397,Z397⟩,⟨(R Z1416 u26 26),(R Z5195 u22 22),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2319,(R (R Z6035 u70 70) u82 82),Z2319,Z2319⟩,⟨Z3198,(R (R (R Z7224 u52 52) u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),(R Z4678 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1644,(R (R Z5315 u22 22) u87 87),Z1644,Z1644⟩,⟨(R u113 Z2533 113),Z6603,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R Z7482 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4905 u22 22) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1958 102),(R (R Z5450 u87 87) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2799 102),Z6840,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3603,(R (R Z7745 u52 52) u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,⟨(R u24 Z1199 24),Z5071,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2167,(R Z5739 u112 112),Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4284 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R (R Z5218 u87 87) u112 112),Z1479,Z1479⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨Z3221,(R (R (R Z7254 u52 52) u82 82) u116 116),Z3221,Z3221⟩⟩,⟨⟨Z680,Z4761,Z680,Z680⟩,⟨Z1712,(R (R (R Z5337 u22 22) u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R (R Z6663 u52 52) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R (R Z7657 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4935 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2006,(R (R Z5516 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u24 Z2874 24),Z6880,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3660,(R (R Z7767 u52 52) u116 116),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,Z7822,(R u65 Z25 65)⟩,⟨Z970,(R (R Z4964 u76 76) u87 87),Z970,Z970⟩,⟨(R u36 Z2049 36),(R (R Z5540 u26 26) u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2946 113),(R (R (R (R Z6914 u52 52) u70 70) u82 82) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4056 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1345,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1345,Z1345⟩,⟨Z2187,Z5846,Z2187,Z2187⟩,⟨(R Z3121 u116 116),Z7130,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4377 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5245,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2397 u112 112),(R (R Z6340 u52 52) u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4809 u87 87) u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1814 u100 100),(R Z5372 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z6726 u44 44) u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z7684,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R (R Z7841 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4988 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2113,(R (R (R Z5577 u26 26) u90 90) u112 112),Z2113,Z2113⟩,⟨(R Z2990 u26 26),(R (R (R Z6989 u52 52) u70 70) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4128 u22 22),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2241,(R (R Z5942 u52 52) u116 116),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7162,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4415 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1551 u90 90),Z5295,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2513 49),Z6543,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3267 63),(R (R Z7395 u52 52) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4879 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),(R Z5415 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),Z6767,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3560,(R Z7718 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5053 u76 76) u112 112),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2145,Z5646,Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R (R (R Z7024 u52 52) u70 70) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4236,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1438,(R Z5202 u22 22),Z1438,Z1438⟩,⟨Z2329,(R Z6075 u70 70),Z2329,Z2329⟩,⟨Z3209,(R Z7231 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),(R Z4710 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5323 u22 22) u87 87) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2537 113),(R (R Z6618 u52 52) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7615 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z763 15),(R Z4916 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1967 102),(R Z5485 u87 87),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2815 63),Z6859,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,Z7753,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3883,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5077 u22 22),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2171,(R Z5748 u112 112),Z2171,Z2171⟩,⟨Z3075,(R Z7052 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z452 65),(R Z4292 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,(R (R Z5222 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2358,(R (R Z6158 u52 52) u116 116),Z2358,Z2358⟩,⟨Z3225,(R (R (R Z7262 u52 52) u82 82) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z690,(R Z4769 u87 87),Z690,Z690⟩,⟨(R u102 Z1755 102),(R Z5341 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2610 49),(R (R (R Z6679 u44 44) u52 52) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R (R Z7664 u52 52) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4939 u22 22) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R Z5520 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2899,(R Z6888 u70 70),Z2899,Z2899⟩,⟨Z3668,(R (R (R Z7788 u44 44) u52 52) u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3746,(R Z7826 u44 44),(R u65 Z29 65)⟩,⟨(R u24 Z975 24),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2066,(R (R Z5563 u26 26) u90 90),Z2066,Z2066⟩,⟨(R u113 Z2955 113),(R (R (R Z6929 u52 52) u70 70) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R (R (R Z4067 u26 26) u76 76) u90 90),Z300,Z300⟩,⟨Z1369,(R Z5123 u112 112),Z1369,Z1369⟩,⟨(R Z2214 u44 44),(R Z5853 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z7134 u52 52) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4389 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1530,Z5255,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6440 u52 52) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7291 u52 52) u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4818 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1822 36),(R Z5396 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,Z6740,Z2753,Z2753⟩,⟨Z3493,(R Z7692 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R (R (R Z7846 u44 44) u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R Z1046 u22 22),(R Z5006 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R (R (R Z5582 u26 26) u90 90) u112 112),Z2122,Z2122⟩,⟨Z2997,(R (R Z6996 u44 44) u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u24 Z363 24),(R Z4176 u112 112),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1401,Z5186,Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u100 100),Z6003,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3183,(R Z7166 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R Z588 u44 44),Z4464,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5303 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6558 u52 52) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7448 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4885 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5420 u26 26) u87 87) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),Z6818,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3578,(R (R Z7727 u52 52) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1133 24),(R Z5058 u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2155,(R Z5659 u112 112),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R (R (R Z7031 u52 52) u70 70) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1445 u76 76),(R Z5206 u22 22),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2341,(R Z6087 u70 70),Z2341,Z2341⟩,⟨Z3213,(R (R (R Z7235 u52 52) u82 82) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),(R Z4733 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5327 u22 22) u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6635 u44 44),Z2541,Z2541⟩,⟨Z3325,Z7644,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4921 u22 22) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 (R Z1974 u70 70) 102),(R (R Z5504 u87 87) u112 112),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u127 Z2837 127),(R Z6864 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,Z7758,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3984,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R Z5085 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2175,Z5752,Z2175,Z2175⟩,⟨(R (R Z3096 u44 44) u52 52),Z7108,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z466,(R Z4302 u22 22),Z466,Z466⟩,⟨Z1494,(R (R Z5228 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2367,(R Z6190 u82 82),Z2367,Z2367⟩,⟨Z3229,(R (R Z7273 u44 44) u82 82),Z3229,Z3229⟩⟩,⟨⟨Z695,Z4777,Z695,Z695⟩,⟨Z1765,(R Z5349 u22 22),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z6692 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,Z7669,Z3436,Z3436⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4946 u22 22) u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2025,(R (R Z5526 u26 26) u90 90),Z2025,Z2025⟩,⟨(R Z2909 u88 88),(R Z6895 u70 70),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3684,(R (R Z7795 u52 52) u116 116),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R (R (R Z7809 u44 44) u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z951,(R (R Z4951 u22 22) u76 76),Z951,Z951⟩,⟨(R u36 Z2035 36),(R (R Z5531 u26 26) u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),(R Z6900 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3994 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R (R Z5102 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,(R Z5828 u112 112),Z2180,Z2180⟩,⟨Z3109,Z7114,Z3109,Z3109⟩⟩,⟨⟨Z481,(R (R (R Z4315 u26 26) u87 87) u90 90),Z481,Z481⟩,⟨Z1500,(R (R Z5233 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2381,(R Z6219 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3239 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,(R Z4786 u22 22),Z707,Z707⟩,⟨Z1791,(R Z5360 u22 22),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R (R Z6707 u52 52) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,Z7677,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z7831 u52 52) u116 116),Z35⟩,⟨Z984,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z984,Z984⟩,⟨Z2095,(R (R Z5569 u26 26) u90 90),Z2095,Z2095⟩,⟨Z2966,(R Z6975 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z318 15),(R Z4098 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1377,Z5147,Z1377,Z1377⟩,⟨Z2224,(R Z5865 u112 112),Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z7153 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1541,Z5265,Z1541,Z1541⟩,⟨(R Z2475 u44 44),Z6495,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3259 127),(R (R Z7359 u52 52) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4823 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z5404 u22 22) u112 112),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6757 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3501,(R (R Z7709 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R (R Z7852 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R Z1071 u87 87),(R Z5011 u76 76),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2134,Z5601,Z2134,Z2134⟩,⟨Z3012,(R (R (R Z7013 u52 52) u70 70) u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4199 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1412,Z5192,Z1412,Z1412⟩,⟨Z2312,(R (R Z6020 u52 52) u116 116),Z2312,Z2312⟩,⟨Z3195,(R (R (R Z7185 u52 52) u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),Z4645,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1606,Z5311,Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R (R Z6590 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R (R Z7471 u52 52) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4900 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1953 102),(R (R (R Z5428 u26 26) u87 87) u90 90),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2796 102),(R (R Z6826 u52 52) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3595,(R Z7736 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3875,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1190 24),Z5068,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2164,(R Z5728 u112 112),Z2164,Z2164⟩,⟨(R u127 Z3051 127),(R Z7043 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4260 u22 22) u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,(R Z5214 u87 87),Z1471,Z1471⟩,⟨Z2347,(R Z6103 u82 82),Z2347,Z2347⟩,⟨Z3218,(R Z7251 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z676,(R (R Z4754 u26 26) u90 90),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5334 u22 22) u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6655 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3376,(R (R Z7649 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4930 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2001,(R (R Z5513 u26 26) u90 90),Z2001,Z2001⟩,⟨Z2859,(R (R (R Z6875 u44 44) u52 52) u116 116),Z2859,Z2859⟩,⟨Z3649,(R (R Z7763 u52 52) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R Z7818 u44 44),(R u65 Z22 65)⟩,⟨(R Z966 u87 87),(R (R Z4958 u76 76) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2039,(R (R Z5537 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u49 Z2932 49),(R (R Z6910 u70 70) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4028,Z249,Z249⟩,⟨Z1287,(R (R Z5108 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2184,Z5835,Z2184,Z2184⟩,⟨(R Z3118 u116 116),(R Z7123 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z492,(R (R Z4371 u26 26) u90 90),Z492,Z492⟩,⟨Z1516,Z5241,Z1516,Z1516⟩,⟨(R u102 Z2392 102),(R (R Z6282 u52 52) u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3247 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z716,(R Z4796 u22 22),Z716,Z716⟩,⟨Z1811,(R (R Z5369 u22 22) u112 112),Z1811,Z1811⟩,⟨(R u113 Z2732 113),(R Z6719 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R Z7681 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7836 u44 44),(R u1 Z40 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4980 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2109,(R (R Z5574 u26 26) u90 90),Z2109,Z2109⟩,⟨(R Z2987 u26 26),(R Z6980 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4112 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5174 u112 112),Z1389,Z1389⟩,⟨Z2237,(R Z5870 u112 112),Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7158 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4411 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1548 u90 90),Z5289,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2479 u44 44),Z6527,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3264,(R (R Z7380 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R Z4855 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),(R (R Z5412 u22 22) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R (R (R Z6761 u52 52) u82 82) u116 116),Z2781,Z2781⟩,⟨Z3547,(R (R Z7715 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R Z5048 u76 76),Z1111,Z1111⟩,⟨Z2142,Z5607,Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R (R (R Z7019 u52 52) u70 70) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4224,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1425,(R Z5197 u22 22),Z1425,Z1425⟩,⟨Z2326,(R Z6063 u70 70),Z2326,Z2326⟩,⟨Z3200,(R Z7228 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R Z4680 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1645,(R (R Z5316 u22 22) u87 87),Z1645,Z1645⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R (R Z7483 u52 52) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4906 u76 76) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1961 102),(R Z5457 u87 87),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2801,(R (R Z6845 u52 52) u116 116),Z2801,Z2801⟩,⟨Z3613,Z7748,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3879,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1200 24),Z5072,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2168,(R Z5743 u112 112),Z2168,Z2168⟩,⟨(R u127 Z3062 127),(R Z7049 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4286 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z5219 u87 87),Z1480,Z1480⟩,⟨Z2352,Z6143,Z2352,Z2352⟩,⟨Z3222,(R Z7255 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z681,(R Z4764 u112 112),Z681,Z681⟩,⟨(R u36 Z1726 36),(R (R (R Z5338 u22 22) u26 26) u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2575 113),(R (R Z6664 u52 52) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,Z7658,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2007,(R (R (R Z5517 u26 26) u90 90) u112 112),Z2007,Z2007⟩,⟨(R u24 Z2875 24),(R (R Z6881 u52 52) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3661,Z7768,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7823 u44 44),(R u65 Z26 65)⟩,⟨(R u24 Z971 24),(R (R Z4965 u76 76) u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2050,(R (R Z5541 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u113 Z2947 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4058 u22 22) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1362,(R (R Z5112 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2188,(R Z5847 u112 112),Z2188,Z2188⟩,⟨(R Z3122 u116 116),Z7131,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4378 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5246,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2401,(R Z6431 u44 44),Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R (R Z7287 u52 52) u82 82) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4813 u26 26) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1815 u100 100),(R Z5390 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6727 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,(R (R Z7685 u52 52) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R (R (R Z7843 u44 44) u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4989 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2115,(R (R Z5578 u26 26) u90 90),Z2115,Z2115⟩,⟨(R Z2991 u26 26),(R Z6993 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z353,Z4169,Z353,Z353⟩,⟨Z1394,(R Z5183 u112 112),Z1394,Z1394⟩,⟨Z2271,(R Z5962 u82 82),Z2271,Z2271⟩,⟨Z3175,(R Z7163 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z568,(R (R Z4420 u26 26) u90 90),Z568,Z568⟩,⟨(R Z1552 u90 90),Z5297,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R Z7396 u52 52) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4880,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),(R Z5416 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2788,(R (R Z6776 u52 52) u116 116),Z2788,Z2788⟩,⟨Z3561,(R (R Z7720 u52 52) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z5054 u76 76),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2146,(R Z5647 u112 112),Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R Z7026 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4240 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5203 u22 22),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2338,(R Z6078 u70 70),Z2338,Z2338⟩,⟨Z3210,(R Z7232 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),(R Z4718 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1655,(R (R Z5324 u22 22) u87 87),Z1655,Z1655⟩,⟨(R u113 Z2538 113),(R (R Z6619 u52 52) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7621,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4917 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1971 102),(R (R Z5490 u87 87) u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u63 Z2824 63),(R (R Z6860 u52 52) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3618,(R Z7754 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3884,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5080 u22 22),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2172,(R Z5749 u112 112),Z2172,Z2172⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7065 u52 52) u116 116),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z455,(R Z4296 u22 22),Z455,Z455⟩,⟨Z1490,(R (R Z5223 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2360,(R (R Z6159 u52 52) u116 116),Z2360,Z2360⟩,⟨Z3226,(R Z7265 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z691,(R (R Z4770 u26 26) u90 90),Z691,Z691⟩,⟨(R u102 Z1756 102),(R Z5344 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2632 113),(R (R (R Z6680 u44 44) u52 52) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,Z7665,Z3432,Z3432⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z4940 u22 22) u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2016,(R (R Z5521 u26 26) u90 90),Z2016,Z2016⟩,⟨(R Z2906 u116 116),(R Z6889 u70 70),(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3670,(R Z7789 u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3747,(R (R Z7827 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u24 Z976 24),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z2072 102),(R (R Z5564 u26 26) u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2956 113),(R Z6936 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1370,Z5124,Z1370,Z1370⟩,⟨Z2217,(R Z5857 u112 112),Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z7136,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R (R Z4391 u26 26) u90 90),Z512,Z512⟩,⟨Z1534,Z5260,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7340 u52 52) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4819 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1825 36),(R Z5398 u22 22),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2755,Z6741,Z2755,Z2755⟩,⟨Z3495,(R (R Z7694 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R (R (R Z7847 u44 44) u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),(R Z5007 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R (R (R Z5583 u26 26) u90 90) u112 112),Z2125,Z2125⟩,⟨Z3002,(R (R (R Z6998 u52 52) u70 70) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u24 Z365 24),(R Z4190 u22 22),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1402,(R Z5187 u112 112),Z1402,Z1402⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6007,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3187,(R (R Z7167 u52 52) u116 116),Z3187,Z3187⟩⟩,⟨⟨(R Z589 u44 44),(R Z4498 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5307 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6559 u52 52) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R Z7450 u52 52) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4886,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1911,Z1911⟩,⟨Z2792,Z6819,Z2792,Z2792⟩,⟨Z3579,(R (R Z7730 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u24 Z1135 24),(R (R Z5059 u26 26) u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2156,(R Z5689 u112 112),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R (R Z7034 u52 52) u70 70) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4253 u22 22) u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5207 u22 22),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2342,(R (R (R Z6090 u52 52) u70 70) u116 116),Z2342,Z2342⟩,⟨Z3214,(R Z7236 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4735 u22 22) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5328 u22 22) u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6639,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7645,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4922 u76 76) u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R Z5505 u87 87) u112 112),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u127 Z2840 127),Z6865,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R Z7759 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3986 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z5087 u22 22),Z1273,Z1273⟩,⟨Z2176,Z5818,Z2176,Z2176⟩,⟨(R (R Z3097 u44 44) u52 52),Z7110,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z470,(R Z4310 u22 22),Z470,Z470⟩,⟨Z1495,(R (R Z5229 u26 26) u90 90),Z1495,Z1495⟩,⟨(R Z2369 u38 38),(R Z6195 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3233 63),(R Z7274 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,(R Z4780 u112 112),Z696,Z696⟩,⟨(R u36 Z1770 36),(R Z5350 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),(R (R Z6702 u52 52) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R (R Z7670 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z917,(R (R Z4947 u22 22) u76 76),Z917,Z917⟩,⟨Z2027,(R (R Z5527 u26 26) u90 90),Z2027,Z2027⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6896 u44 44) u70 70),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3686,(R (R Z7800 u52 52) u116 116),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36751 ok36751)
