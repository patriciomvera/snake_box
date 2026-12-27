import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007735) (lf 1098989367538212938) (lf 57349)) (node (lf 1269903) (lf 1116992774085738550) (lf 8707610890496253411364) (lf 1269903)) (node (lf 138551150198940) (lf 7896161319033439420456) (lf 138551150198940) (lf 138551150198940)) (node (lf 51133398229021) (lf 860268902083624972) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 92918464454789) (lf 3473693) (lf 7231871349203642138632) (lf 92918464454789)) (node (lf 1384489) (lf 79172353818640) (lf 6789203551122010554406) (lf 1384489)) (node (lf 565257) (lf 119861129461846) (lf 565257) (lf 565257)) (node (lf 1941733) (lf 1004418175557320724) (lf 1941733) (lf 1941733))) (node (node (lf 82209907429036952849055752) (lf 3408207) (lf 7305649320498383061004) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 117653515960344) (lf 936859778536783920) (lf 32439284441139)) (node (lf 62127843434513) (lf 6443073588) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 860290894329774122) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410057) (lf 3383707) (lf 6936723450620822208532) (lf 3825410057)) (node (lf 31339772715033) (lf 9297996768450533867548) (lf 8117450201319434911804) (lf 31339772715033)) (node (lf 121510330671253) (lf 119854284357708) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 936853738202202168) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 2023647) (lf 1062970471157170268) (lf 1335435)) (node (lf 6509830169) (lf 117660831187030) (lf 1098968476816900132) (lf 6509830169)) (node (lf 96718788228421268288176160) (lf 12482723892) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 121510733455517) (lf 860290892316508172) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 11476770955) (lf 3260711) (lf 1062924286098276360) (lf 11476770955)) (node (lf 101716168319113) (lf 79172354179088) (lf 846770192460939306) (lf 101716168319113)) (node (lf 8634058124478159274122) (lf 864786790262145070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 860288694903832612) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570207763) (lf 3244381) (lf 990868890009862156) (lf 5570207763)) (node (lf 64325255864371) (lf 963875879145439256) (lf 9002839868166017318962) (lf 64325255864371)) (node (lf 1712272) (lf 864791189114060854) (lf 1712272) (lf 1712272)) (node (lf 8255332403) (lf 103360468844592) (lf 8255332403) (lf 8255332403))) (node (node (lf 8043618171440365453450) (lf 1335320) (lf 6789203541226405904404) (lf 8043618171440365453450)) (node (lf 136901614297257) (lf 963856088607408156) (lf 7748569367438147846212) (lf 136901614297257)) (node (lf 1108007568553951382) (lf 117655261151318) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 936852082962071612) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000343173) (lf 17249050817) (lf 7674476113383164837896) (lf 10000343173)) (node (lf 55528894308389) (lf 79172353589264) (lf 8707691955289546227748) (lf 55528894308389)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 1062926485121916940) (lf 1827023) (lf 1827023))) (node (node (lf 86321394720907) (lf 3424567) (lf 9002839845076273135624) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 92362466721816) (lf 846774590507466800) (lf 1053944578863022218)) (node (lf 59928820162573) (lf 927837188266770478) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891))) (node (node (lf 46731190542357) (lf 3309923) (lf 7453331359479384997900) (lf 46731190542357)) (node (lf 64324987297813) (lf 117655261069336) (lf 7674755359649806499890) (lf 64324987297813)) (node (lf 8043744303020015894674) (lf 9298276008120105762874) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 134148203995184) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386186389) (lf 89620667432988) (lf 7305757411287486660628) (lf 103914386186389)) (node (lf 103916399648923) (lf 11275075624) (lf 9002956978249003581520) (lf 103916399648923)) (node (lf 991317) (lf 860277697908342792) (lf 991317) (lf 991317)) (node (lf 68727329366077) (lf 1004417079266902084) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 6125057697579801018376) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 117657408552976) (lf 8707755005684329529380) (lf 88859811120685952419553314)) (node (lf 56630687883271) (lf 13825065036) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990887) (lf 1004403881905946644) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3178821) (lf 8707854069482969071624) (lf 11745239183)) (node (lf 1071961176664227982) (lf 14362001432) (lf 936852081955274800) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 1135007169977434164) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371817700) (lf 1004406082137194534) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1237015) (lf 3277173) (lf 9002947933666353479692) (lf 1237015)) (node (lf 135802102669463) (lf 119857237147676) (lf 7674728341350577111096) (lf 135802102669463)) (node (lf 7852499029) (lf 1135012667535917120) (lf 7852499029) (lf 7852499029)) (node (lf 1117027414004498644) (lf 990889780932476978) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117288054694580748428) (lf 14631067738) (lf 9002920916466635718676) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 819747496258879528) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733373595) (lf 1004410478170505224) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 990900776048754758) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155655) (lf 909407) (lf 1004423677142073424) (lf 155655)) (node (lf 1564823) (lf 1116994973108994106) (lf 6936741473815424745508) (lf 1564823)) (node (lf 516155) (lf 92366493712424) (lf 516155) (lf 516155)) (node (lf 53332555767837) (lf 738667311078342668) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 92368171745412) (lf 3408159) (lf 9002758780282980319240) (lf 92368171745412)) (node (lf 31339370061863) (lf 864770298393133072) (lf 9002812839971183280166) (lf 31339370061863)) (node (lf 99740291233317385855918146) (lf 138552827412566) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443613413) (lf 1062954525352886292) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417976457) (lf 3227987) (lf 9002749775282748817420) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 136347495333912) (lf 990906273405468720) (lf 92487031301390908245950482)) (node (lf 62128917192781) (lf 113257214492724) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323242064) (lf 990896932791222314) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3959660571) (lf 3539327) (lf 9002776801278559600660) (lf 3959660571)) (node (lf 66524816023605) (lf 9298023790048298139676) (lf 8707773033276978577468) (lf 66524816023605)) (node (lf 990909030104334484) (lf 138546787385420) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131065) (lf 1062950674377728056) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1089541) (lf 1827007) (lf 1098999263142862940) (lf 1089541)) (node (lf 10805813393) (lf 10939662432) (lf 7305712384087305895972) (lf 10805813393)) (node (lf 869299194305118368) (lf 14227767348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 121510666338460) (lf 891789698409218060) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 11476885643) (lf 3309867) (lf 7674647250169005228040) (lf 11476885643)) (node (lf 828755251310133384) (lf 783712100156669976) (lf 6936777505910978658346) (lf 828755251310133384)) (node (lf 44535388921869) (lf 1135002771930906670) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 1004406082002976804) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 3318163) (lf 7231925394598193938444) (lf 10403094675)) (node (lf 29140480991253) (lf 116553870311448) (lf 9002857882564526833714) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 9150449851752004452406) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 122608700391472) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237069837) (lf 102265520603160) (lf 7453286327881157722132) (lf 51129237069837)) (node (lf 136352328261814) (lf 1134992876326617116) (lf 8117513256112264724548) (lf 136352328261814)) (node (lf 712789) (lf 119854284406874) (lf 712789) (lf 712789)) (node (lf 16980598971) (lf 990895278490615868) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 6124985639985762959368) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 756683905725431824) (lf 7674692301558441803812) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 12483035194) (lf 125908377182341) (lf 125908377182341)) (node (lf 876645) (lf 1099000914021089292) (lf 876645) (lf 876645))) (node (node (lf 79174300680324) (lf 3359035) (lf 9002857859474782650376) (lf 79174300680324)) (node (lf 26941189316623) (lf 954855485616750616) (lf 846777889042399280) (lf 26941189316623)) (node (lf 59929625468941) (lf 95665028595758) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 1062954526426628132) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237074) (lf 3260781) (lf 7674728317161321299980) (lf 83418980840616371656237074)) (node (lf 65424767508531) (lf 7516979224) (lf 7748569357542543196210) (lf 65424767508531)) (node (lf 1744981) (lf 105560633081920) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 1004406082942500914) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730843) (lf 92369915904040) (lf 8707709960891962720276) (lf 121508719730843)) (node (lf 138001394393243) (lf 783718697629237288) (lf 9003002015344788996178) (lf 138001394393243)) (node (lf 794649) (lf 105012487651336) (lf 794649) (lf 794649)) (node (lf 114852675792889672658288700) (lf 990899682979577924) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 6789140484234552836104) (lf 13355835527)) (node (lf 96218610196615) (lf 136349106503696) (lf 8117504231320823922724) (lf 96218610196615)) (node (lf 1035945575865442498) (lf 786508) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3342661) (lf 666609713886167052) (lf 11745222791)) (node (lf 62125695688745) (lf 16643981336) (lf 1098981670956531760) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 963872580610506804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817700) (lf 891803992060379174) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12282159251) (lf 3375481) (lf 6125057704176870785044) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 783712100559470620) (lf 9002893914660080746552) (lf 9076653869361651925158)) (node (lf 7852433429) (lf 113256140750924) (lf 7852433429) (lf 7852433429)) (node (lf 8121147495) (lf 1098983324385181746) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117414157133615890572) (lf 16644333688) (lf 8117513229723985657876) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 819747498674798632) (lf 68723839311901) (lf 68723839311901)) (node (lf 8191345281055680184474) (lf 909801897895477256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 1099000917913403462) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 2105583) (lf 1098992666073096272) (lf 1106053)) (node (lf 8191210140627507527822) (lf 117653516156963) (lf 801730896981262372) (lf 8191210140627507527822)) (node (lf 1564859) (lf 105564793733166) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 860280996711710732) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 1812045835) (lf 3178789) (lf 801715503818473480) (lf 1812045835)) (node (lf 26940786647049) (lf 9150449830861283524624) (lf 8117396146029278461990) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 917600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443547813) (lf 1099000914557960212) (lf 16443547813) (lf 16443547813))) (node (node (lf 720655664502898824) (lf 3211609) (lf 8707610877302113878028) (lf 720655664502898824)) (node (lf 837769598262853778) (lf 100060658843672) (lf 1098993765584617520) (lf 837769598262853778)) (node (lf 6510223377) (lf 116555749425204) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132323012656) (lf 1098971775352168490) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537361547) (lf 819744752043212816) (lf 882786895388868628) (lf 10537361547)) (node (lf 35737953443865) (lf 981870486714155036) (lf 9003002003250161090620) (lf 35737953443865)) (node (lf 1098999269653250196) (lf 981897974907617358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130745) (lf 882810542942093372) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4630585349) (lf 8658067569) (lf 1099008066416705644) (lf 4630585349)) (node (lf 319523) (lf 136350381572208) (lf 8707664933691781955620) (lf 319523)) (node (lf 1153027620231119008) (lf 917556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138553297895580) (lf 936825694683004940) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 1155085) (lf 3244337) (lf 9002812823478508863496) (lf 1155085)) (node (lf 10994736874783047434250) (lf 85767007469592) (lf 6936804527508742930474) (lf 10994736874783047434250)) (node (lf 59929625469003) (lf 9297996778346138517550) (lf 59929625469003) (lf 59929625469003)) (node (lf 136354878750888) (lf 891802892548751396) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 14161207443) (lf 3473761) (lf 7231952416195958210572) (lf 14161207443)) (node (lf 33538930286613) (lf 136347495530520) (lf 7748515314347014651954) (lf 33538930286613)) (node (lf 133605092925651) (lf 9150539923744552026166) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 111057050353712) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237020685) (lf 10939531288) (lf 7231952420594004721684) (lf 51129237020685)) (node (lf 1531963) (lf 100066832859176) (lf 9003002007648207601732) (lf 1531963)) (node (lf 8120967255) (lf 107764958093380) (lf 8120967255) (lf 8120967255)) (node (lf 16846250171) (lf 1099000917242314812) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 6789068426640514777096) (lf 13221798021)) (node (lf 125355399856260) (lf 95667175669776) (lf 7305793448880598712356) (lf 125355399856260)) (node (lf 1026937276495052932) (lf 113262583201856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 860278798225293332) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3277117) (lf 9002893888271801679880) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 11677319192) (lf 936849882931986480) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 864791188308672564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1098968476817285156) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108525670547) (lf 3375473) (lf 7674737324360576057356) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 92369446043676) (lf 9003001997752602951730) (lf 93694038668630720082395158)) (node (lf 5704933397) (lf 954868680561950784) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576213) (lf 891817741525762098) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914654638221) (lf 11678277678) (lf 7748515297854340235284) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 819747494782468136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1004400582565707784) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1062957271447494724) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 7453223270889304653832) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 783705506442493968) (lf 9003001990056021557284) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 116562057658446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 1004411578487455764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3293511) (lf 7453151215494289850380) (lf 1187857)) (node (lf 35737416572945) (lf 963865983540641816) (lf 945863679390810160) (lf 35737416572945)) (node (lf 1712209) (lf 954868679756480564) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1062954526560845862) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429905047) (lf 3187075) (lf 6789140490831622602772) (lf 14429905047)) (node (lf 1515577) (lf 85767007666204) (lf 8117504242315940200504) (lf 1515577)) (node (lf 64327135043605) (lf 116555749425228) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 882810542673657912) (lf 7986667575) (lf 7986667575))) (node (node (lf 221207) (lf 95668451147822) (lf 9003001981259928535060) (lf 221207)) (node (lf 106115557187741) (lf 7896071247040891846696) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810525) (lf 945830694914506760) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 1004418179181199434) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 2056431) (lf 1062972121699680338) (lf 1138823)) (node (lf 4362346525) (lf 113260637192270) (lf 891802890870849572) (lf 4362346525)) (node (lf 35738222010417) (lf 11677859886) (lf 35738222010417) (lf 35738222010417)) (node (lf 105180088500219139439820828) (lf 1004400582834143244) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 2885902347) (lf 3309861) (lf 891787497708060680) (lf 2885902347)) (node (lf 11342766245) (lf 954842293356625936) (lf 8707745999584586399782) (lf 11342766245)) (node (lf 1053962173398212802) (lf 16912449648) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958119) (lf 105014366699556) (lf 1958119) (lf 1958119))) (node (node (lf 936836693155233928) (lf 3391835) (lf 846753699786522636) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 100063074762776) (lf 6936804531906789441586) (lf 8929061901273685835922)) (node (lf 14027440272) (lf 1135026961187029044) (lf 14027440272) (lf 14027440272)) (node (lf 7852679219) (lf 105015708942384) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111123) (lf 89619862126608) (lf 945837291111579668) (lf 14698111123)) (node (lf 94300641405253634983526424) (lf 8043735265026314502172) (lf 7674755369545411149892) (lf 94300641405253634983526424)) (node (lf 118211661586583) (lf 981901273442500692) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018041) (lf 909832140706365500) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483200005) (lf 8657969249) (lf 6567671468958578475016) (lf 2483200005)) (node (lf 1368227) (lf 819734300642705424) (lf 7305739405685070168100) (lf 1368227)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 778327) (lf 990896930777956364) (lf 778327) (lf 778327))) (node (node (lf 9887797105876965343236) (lf 3277107) (lf 7453313342881852227592) (lf 9887797105876965343236)) (node (lf 129205167022219) (lf 1116978477548142616) (lf 9002857878166480322602) (lf 129205167022219)) (node (lf 59928820162629) (lf 864786792409727022) (lf 59928820162629) (lf 59928820162629)) (node (lf 16644866216) (lf 1004413778584485924) (lf 16644866216) (lf 16644866216))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 8117396131735627300876) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 116554675683352) (lf 7674737345251296985138) (lf 64325255864341)) (node (lf 120410953375891) (lf 1116992771199991862) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 120959097602096) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 136352529055768) (lf 8117396136133673811988) (lf 85837127663781805736280076)) (node (lf 67623924883483) (lf 113260972589096) (lf 8707800062571324244042) (lf 67623924883483)) (node (lf 8120885273) (lf 666607515869544456) (lf 8120885273) (lf 8120885273)) (node (lf 68727732019261) (lf 909834889686761540) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 7453151213295266594824) (lf 4764803079)) (node (lf 30239724199943) (lf 105562780467216) (lf 8707745998485074772004) (lf 30239724199943)) (node (lf 6912860231) (lf 12885688384) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 122605479002132) (lf 1990885) (lf 1990885))) (node (node (lf 3154239495) (lf 3473729) (lf 9002902895471056437256) (lf 3154239495)) (node (lf 131403384938639) (lf 12885426200) (lf 1098979471933243440) (lf 131403384938639)) (node (lf 131405666967751) (lf 981884780365135924) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 860285396503117862) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116558702747794) (lf 3482023) (lf 9002920912068589207564) (lf 116558702747794)) (node (lf 101717107957911) (lf 105563585773596) (lf 8117414170323392626744) (lf 101717107957911)) (node (lf 64327135158341) (lf 9150548936441364922432) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 936846585403932722) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506572181645) (lf 12886237248) (lf 7674737328758622568468) (lf 121506572181645)) (node (lf 35738222026805) (lf 963862685005807656) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733439179) (lf 860290892048072712) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 1099000917779185732) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2751602697) (lf 3424537) (lf 9002749773083725561864) (lf 2751602697)) (node (lf 8486322024707362447522) (lf 79169937899536) (lf 882796790993518630) (lf 8486322024707362447522)) (node (lf 663623) (lf 119860995244116) (lf 663623) (lf 663623)) (node (lf 7315693605) (lf 936853735786283028) (lf 7315693605) (lf 7315693605))) (node (node (lf 82209907356971112272592904) (lf 3260747) (lf 738667307924226060) (lf 82209907356971112272592904)) (node (lf 11215908654132681310224) (lf 102258474123288) (lf 936857579513495600) (lf 11215908654132681310224)) (node (lf 6510223439) (lf 1116998268757737524) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 105014769352746) (lf 16040943823) (lf 16040943823))) (node (node (lf 31338296188949) (lf 3416479) (lf 7674584206371291693076) (lf 31338296188949)) (node (lf 66524279136309) (lf 1134992876326256668) (lf 8707854095871248138296) (lf 66524279136309)) (node (lf 134704470319301) (lf 117654187327564) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 891813887665029176) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 864791194952532022) (lf 6936723459416915230756) (lf 1319055)) (node (lf 105565801365660) (lf 92365419806760) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555816989) (lf 1098953083654234120) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 1062960575552520266) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 90117) (lf 1007727) (lf 1099000918181838922) (lf 90117)) (node (lf 1564827) (lf 927843788759089210) (lf 9002758795676143108132) (lf 1564827)) (node (lf 138551351550108) (lf 954855486422417448) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725718605853) (lf 666609717040283660) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 756683911430455428) (lf 3490077) (lf 7674593206973476683784) (lf 756683911430455428)) (node (lf 26940786663461) (lf 7084369458605781860368) (lf 6936777503711955402790) (lf 26940786663461)) (node (lf 663561) (lf 14362083414) (lf 663561) (lf 663561)) (node (lf 2007269) (lf 990896931314827284) (lf 2007269) (lf 2007269))) (node (node (lf 79724190736521) (lf 3490127) (lf 7453223273088327909388) (lf 79724190736521)) (node (lf 32439284424723) (lf 119852807651352) (lf 990902974870536240) (lf 32439284424723)) (node (lf 6510223437) (lf 7516815412) (lf 6510223437) (lf 6510223437)) (node (lf 1076488969238724782) (lf 882810541734133802) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84626873552489231146975240) (lf 3408255) (lf 9002758786880050085908) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 7822284264148849655836) (lf 8707746011679214305340) (lf 66524279136281)) (node (lf 134705007206549) (lf 1135026961187029068) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 936849883938816056) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 2023615) (lf 1062970465587028060) (lf 1597579)) (node (lf 4362346513) (lf 119857706958938) (lf 6789203550022498926628) (lf 4362346513)) (node (lf 96718788228421268019740704) (lf 12885426228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139103053766813) (lf 882810539720867852) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 13624254603) (lf 3162411) (lf 1098953083654111240) (lf 13624254603)) (node (lf 12416524453) (lf 1116971880478933008) (lf 882798990016774186) (lf 12416524453)) (node (lf 44535388921925) (lf 954858784151732270) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 828752497765449764) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570256915) (lf 3277149) (lf 1062926485121531916) (lf 5570256915)) (node (lf 33538661834789) (lf 105559559241752) (lf 7231970451485188653106) (lf 33538661834789)) (node (lf 1728595) (lf 7822284278442500816950) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 122608163455024) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 1597464) (lf 6936777493816350752788) (lf 1286173)) (node (lf 136902151184553) (lf 981870487116922908) (lf 8117504248913009967172) (lf 136902151184553)) (node (lf 1108007568553853078) (lf 1117010363385905238) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 945860937725395004) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074084997) (lf 17249018049) (lf 8707493781512778776584) (lf 11074084997)) (node (lf 10773132748219717271556) (lf 1116971880478343184) (lf 9002839860469435924516) (lf 10773132748219717271556)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 6510321745) (lf 1062972117002059788) (lf 6510321745) (lf 6510321745))) (node (node (lf 86321394720901) (lf 3522871) (lf 7231970428395444469768) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 819747494782369816) (lf 882803388063301680) (lf 8633913991695749628042)) (node (lf 59929625468997) (lf 954858786031042606) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 990896932388569124) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3342691) (lf 7674692288364302270476) (lf 46732801155093)) (node (lf 1499191) (lf 1117010363385823256) (lf 7748542335944778924082) (lf 1499191)) (node (lf 8929188018558074372242) (lf 927847081589702720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 860288695843356722) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506572230805) (lf 89620667564060) (lf 7453331363877431509012) (lf 121506572230805)) (node (lf 138001394393267) (lf 11275206696) (lf 8707854109065387671632) (lf 138001394393267)) (node (lf 696345) (lf 738665112055087112) (lf 696345) (lf 696345)) (node (lf 68727329235005) (lf 945863686705791044) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 6272631650169745866760) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 119856431841296) (lf 9002902910864219226148) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 14227767372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 860290892853379092) (lf 1892547) (lf 1892547))) (node (node (lf 13892722831) (lf 3227973) (lf 9003001974662858768392) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 14630469656) (lf 945859281344233520) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 864793387331960884) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554371817700) (lf 882810541465698342) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3691192343) (lf 3309941) (lf 9002956940865608237068) (lf 3691192343)) (node (lf 100617327796375) (lf 10469769244) (lf 7748515317645549535288) (lf 100617327796375)) (node (lf 6241820693) (lf 1116998268758130752) (lf 6241820693) (lf 6241820693)) (node (lf 1135041812513980628) (lf 1004423675128807474) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615939732) (lf 1335392) (lf 8117504222524730900500) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 7600878305864728363048) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 1004423676470984774) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 155659) (lf 115457138689183988937637950) (lf 1062963868517261392) (lf 155659)) (node (lf 1826967) (lf 105564055797824) (lf 7231889378995314442276) (lf 1826967)) (node (lf 516151) (lf 11677368366) (lf 516151) (lf 516151)) (node (lf 68725987057741) (lf 1004392886252634124) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 92368641532038) (lf 3440927) (lf 7305676339897124077576) (lf 92368641532038)) (node (lf 26940786663433) (lf 7822284257551779889168) (lf 6936804525309719674918) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 14630518874) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676933) (lf 1062930883168428052) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697043081) (lf 3277139) (lf 747674507178983436) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 138546787024920) (lf 1062963868517138480) (lf 92487031319405306755432466)) (node (lf 53331750395921) (lf 963886874261880884) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132323242032) (lf 990885382885965866) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 6107144219) (lf 734172510832263184) (lf 801722100888240148) (lf 6107144219)) (node (lf 31339638497305) (lf 927827290380402716) (lf 8117504244514963456060) (lf 31339638497305)) (node (lf 1098999269653364884) (lf 138546787516492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515448) (lf 1062972119954849848) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 872488965) (lf 9445859000902036996286) (lf 1099000919389798492) (lf 872488965)) (node (lf 12953329821) (lf 136350381572192) (lf 7453286336677250744356) (lf 12953329821)) (node (lf 1153027620231151800) (lf 14362001460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135028616763703452) (lf 909832137485139980) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 13624369291) (lf 3326251) (lf 7748434226463977652232) (lf 13624369291)) (node (lf 32438747488267) (lf 85765396856856) (lf 7231925411090868355114) (lf 32438747488267)) (node (lf 51132458688581) (lf 7084369475098456277038) (lf 51132458688581) (lf 51132458688581)) (node (lf 16711999657) (lf 882810541331480612) (lf 16711999657) (lf 16711999657))) (node (node (lf 12013707411) (lf 3375457) (lf 7453286323483111211020) (lf 12013707411)) (node (lf 64324987412517) (lf 117653516156952) (lf 7305793456577180106802) (lf 64324987412517)) (node (lf 102158438020455122562727954) (lf 9298023804341949300790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 108864469516336) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143888187405) (lf 105564055535640) (lf 7674647256766074994708) (lf 18143888187405)) (node (lf 136351858475176) (lf 9298275991627431346204) (lf 8707809066472044118084) (lf 136351858475176)) (node (lf 8120885333) (lf 1117012562409160794) (lf 8120885333) (lf 8120885333)) (node (lf 16846315739) (lf 1062954528037240892) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 6272559592575707807752) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 7822176171160722800656) (lf 8117414159328276348964) (lf 10773348927598900822020)) (node (lf 125358554259650) (lf 12483166266) (lf 125358554259650) (lf 125358554259650)) (node (lf 942181) (lf 860277698713649172) (lf 942181) (lf 942181))) (node (node (lf 85771571798154) (lf 3391803) (lf 7305793433487435923464) (lf 85771571798154)) (node (lf 61026184060967) (lf 963862685005709336) (lf 882806686598234160) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 1116988373153349678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1062939679261450276) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840614172431630340) (lf 3309933) (lf 8117450174931155845132) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 136347495694360) (lf 8117504239017405317170) (lf 65424767508503)) (node (lf 6241820755) (lf 927847082797678656) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187076642734132) (lf 882810542271004722) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88521223348365) (lf 819747502097350696) (lf 9002857866071852417044) (lf 88521223348365)) (node (lf 138001260109979) (lf 6715398561528040243240) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120967193) (lf 74773166424072) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672121417788) (lf 990899676537126980) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 6936714436824497684488) (lf 11208417415)) (node (lf 127005338443943) (lf 138548129792016) (lf 8707800041680603316260) (lf 127005338443943)) (node (lf 963883583311200390) (lf 917580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925283) (lf 1004410478975811604) (lf 1925283) (lf 1925283))) (node (node (lf 13892706439) (lf 3162439) (lf 6789068428839538032652) (lf 13892706439)) (node (lf 35737416622097) (lf 16912449560) (lf 891820483057057840) (lf 35737416622097)) (node (lf 8781650092566125297806) (lf 102261024309300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16913375460) (lf 945860936248999974) (lf 16913375460) (lf 16913375460))) (node (node (lf 14429642899) (lf 3408249) (lf 6272631656766815633428) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 819740897712701468) (lf 7674737348549831868472) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 963886874261880908) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 1099000916571226162) (lf 8121147447) (lf 8121147447))) (node (node (lf 270363) (lf 16644595832) (lf 8707809040083765051412) (lf 270363)) (node (lf 68723570810909) (lf 864783492532666408) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029675162) (lf 936823495659749384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 936859779543466058) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138821) (lf 2105567) (lf 990907373118521426) (lf 1138821)) (node (lf 1318945) (lf 10939531340) (lf 828752495148138532) (lf 1318945)) (node (lf 1564855) (lf 11677564974) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 765688908842614796) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 2885787659) (lf 3195173) (lf 828737101985349640) (lf 2885787659)) (node (lf 31338833158153) (lf 79171280273424) (lf 9002839861568947552294) (lf 31338833158153)) (node (lf 129207314800843) (lf 16643981408) (lf 129207314800843) (lf 129207314800843)) (node (lf 15369543845) (lf 860278799299035172) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674566190327676371080) (lf 3277145) (lf 765688905688498188) (lf 7674566190327676371080)) (node (lf 1089973376620322978) (lf 954863182198259736) (lf 1062970465587003440) (lf 1089973376620322978)) (node (lf 7583965201) (lf 1135023662652096564) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132188794928) (lf 1099000916034355242) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12550643867) (lf 837759150552727568) (lf 891794094777827348) (lf 12550643867)) (node (lf 66524816023593) (lf 85768350040092) (lf 9003074060844199149628) (lf 66524816023593)) (node (lf 1761367) (lf 113257214640206) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 882808887433527356) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1409392645) (lf 8658067553) (lf 5460866824533992112136) (lf 1409392645)) (node (lf 352291) (lf 1135043456478969976) (lf 9002812838871671652388) (lf 352291)) (node (lf 565315) (lf 16643981364) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1004417075508805644) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932939) (lf 3162419) (lf 6936804508817045258248) (lf 42333143932939)) (node (lf 10994736881380117200906) (lf 981870486713761816) (lf 7231952432688632627242) (lf 10994736881380117200906)) (node (lf 51132458688525) (lf 864786791067549742) (lf 51132458688525) (lf 51132458688525)) (node (lf 15436906664) (lf 1004411579561197604) (lf 15436906664) (lf 15436906664))) (node (node (lf 12013756563) (lf 3490145) (lf 7305739392490930634764) (lf 12013756563)) (node (lf 64325524332597) (lf 138546787221528) (lf 8117450195821876772914) (lf 64325524332597)) (node (lf 118211795902611) (lf 963870382258569270) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 114362027737136) (lf 16846315699) (lf 16846315699))) (node (node (lf 51131384569877) (lf 13087014936) (lf 7305739396888977145876) (lf 51131384569877)) (node (lf 33539064487979) (lf 102265856147496) (lf 9003074065242245660740) (lf 33539064487979)) (node (lf 6510272537) (lf 129755190755423) (lf 6510272537) (lf 6510272537)) (node (lf 16846119099) (lf 891820491177246788) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7231862348606289805445) (lf 3408135) (lf 6936642379230459625480) (lf 7231862348606289805445)) (node (lf 1368103) (lf 9664102416) (lf 7453367401470543560740) (lf 1368103)) (node (lf 1026937276495052932) (lf 116561118134336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154255887) (lf 3350935) (lf 7453376393276635529224) (lf 3154255887)) (node (lf 96218744414351) (lf 426008) (lf 945857082320945200) (lf 96218744414351)) (node (lf 114912858300615) (lf 927841584031383604) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670533) (lf 3408241) (lf 7674755338759085572108) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 95667980976156) (lf 9003074055346641010738) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 954868681635692608) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 1004411580500721714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506840682637) (lf 1335348) (lf 8117450179329202356244) (lf 121506840682637)) (node (lf 9224227824150619963546) (lf 837761893560385576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 860288693024784392) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1062972120760156228) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3326229) (lf 7674584199774221926408) (lf 1122313)) (node (lf 127005875364007) (lf 9150368766067990708240) (lf 9003074047650059616292) (lf 127005875364007)) (node (lf 5436399685) (lf 13825212494) (lf 5436399685) (lf 5436399685)) (node (lf 1876069) (lf 909832138022010900) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3342663) (lf 7674512144379207122956) (lf 26939175837705)) (node (lf 62126769446953) (lf 95663954444312) (lf 990899676335603760) (lf 62126769446953)) (node (lf 5436465229) (lf 963875879145439284) (lf 5436465229) (lf 5436465229)) (node (lf 7584210991) (lf 1062940778773078054) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870385950048390) (lf 3219847) (lf 6936714443421567451156) (lf 963870385950048390)) (node (lf 35737953558581) (lf 981870486713958428) (lf 8707800052675719594040) (lf 35737953558581)) (node (lf 121510330785989) (lf 1117009263874179148) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 882806688410271800) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572614215221262) (lf 116559171977268) (lf 9003074038853966594068) (lf 86441664369572614215221262)) (node (lf 139101174472891) (lf 864783493874843688) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555817045) (lf 990866691188293640) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345000124) (lf 990902981514461258) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 2056415) (lf 1098993770618060882) (lf 1204359)) (node (lf 6509830173) (lf 113260637323342) (lf 936838887815643172) (lf 6509830173)) (node (lf 96716463925156082222497824) (lf 136351119769646) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 105181121531399715726983196) (lf 860288693293219852) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 5033517067) (lf 3326245) (lf 936823494652854280) (lf 5033517067)) (node (lf 101716168335497) (lf 963849491537641488) (lf 8707755006783841157158) (lf 101716168335497)) (node (lf 981897982089117834) (lf 138555109113976) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023655) (lf 122606552743972) (lf 2023655) (lf 2023655))) (node (node (lf 936836693155217544) (lf 3490139) (lf 882782497342357516) (lf 936836693155217544)) (node (lf 33538930286643) (lf 1116992771199516696) (lf 7231952437086679138354) (lf 33538930286643)) (node (lf 14027440272) (lf 7516979252) (lf 14027440272) (lf 14027440272)) (node (lf 7986896979) (lf 101161445556272) (lf 7986896979) (lf 7986896979))) (node (node (lf 12550627467) (lf 89619862257680) (lf 990873288056373268) (lf 12550627467)) (node (lf 94300641436780481642561560) (lf 954848889352650780) (lf 8117477227315245695044) (lf 94300641436780481642561560)) (node (lf 135804116066455) (lf 116555749523540) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 909830485197799484) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4630683653) (lf 8657969217) (lf 6789032397843495747592) (lf 4630683653)) (node (lf 1400995) (lf 864770297587499024) (lf 7453313358275015016484) (lf 1400995)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319))) (node (node (lf 9887797112474236461066) (lf 3309875) (lf 7674674271766769500168) (lf 9887797112474236461066)) (node (lf 837765199679471754) (lf 1134992876326060056) (lf 7674728333653995716650) (lf 837765199679471754)) (node (lf 44535388872717) (lf 9150449847353957941294) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 936853736860024868) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3195235) (lf 8707691942095406694412) (lf 1220629)) (node (lf 33538661720085) (lf 116555749425176) (lf 7748524321546269409330) (lf 33538661720085)) (node (lf 133605092909203) (lf 9298023806540972556346) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306159669) (lf 122610311200816) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85837127663780156267462668) (lf 138549404860440) (lf 8707691946493453205524) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 116559507521576) (lf 8707854105766852788298) (lf 94905178124558541550665754)) (node (lf 794709) (lf 860268901815189512) (lf 794709) (lf 794709)) (node (lf 70926889558125) (lf 909834883244310596) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 7674512142180183867400) (lf 4765048839)) (node (lf 56628540203047) (lf 9664299024) (lf 9002893903664964468772) (lf 56628540203047)) (node (lf 5302181895) (lf 12885819456) (lf 5302181895) (lf 5302181895)) (node (lf 1876163) (lf 860285395295158292) (lf 1876163) (lf 1876163))) (node (node (lf 5301985295) (lf 3506497) (lf 9002920909869565952008) (lf 5301985295)) (node (lf 855780147877691534) (lf 622616) (lf 882808885621522480) (lf 855780147877691534)) (node (lf 114912858267791) (lf 100062001020980) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314408036) (lf 860288695038050342) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 116558232961156) (lf 3506545) (lf 7748569336651822268428) (lf 116558232961156)) (node (lf 135802102669491) (lf 10469605404) (lf 9002857885863061717048) (lf 135802102669491)) (node (lf 46734814781461) (lf 981890278326222912) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 945860937054306354) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730837) (lf 1335372) (lf 9002902902068126203924) (lf 121508719730837)) (node (lf 35738222026781) (lf 92365419610152) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 1004406080123928584) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 936857586962661446) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2751668233) (lf 3473689) (lf 747672308155727880) (lf 2751668233)) (node (lf 8486285992611741450374) (lf 927820693310439440) (lf 936839987327270950) (lf 8486285992611741450374)) (node (lf 581641) (lf 14227865684) (lf 581641) (lf 581641)) (node (lf 7852564549) (lf 936830092729516052) (lf 7852564549) (lf 7852564549))) (node (node (lf 82209907429028706310520840) (lf 3293515) (lf 6789140486433576091660) (lf 82209907429028706310520840)) (node (lf 11216124835161333678120) (lf 105557411659800) (lf 945864778902454320) (lf 11216124835161333678120)) (node (lf 7583965263) (lf 1135012667535654964) (lf 7583965263) (lf 7583965263)) (node (lf 16040943791) (lf 860285396771553322) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759285257) (lf 3473789) (lf 9002749779680795328532) (lf 31337759285257)) (node (lf 35737953558569) (lf 819740900531290140) (lf 9003002001051137835064) (lf 35737953558569)) (node (lf 117112149942421) (lf 1117010363385823308) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1004411580903374904) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 927841589735833654) (lf 7231871364596804927524) (lf 1564833)) (node (lf 138551351550138) (lf 92366493548584) (lf 138551351550138) (lf 138551351550138)) (node (lf 51133398294605) (lf 1098983321566609416) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056887) (lf 1062960569982378058) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 155653) (lf 1007711) (lf 945870277333106768) (lf 155653)) (node (lf 1826971) (lf 102265520914490) (lf 6567806592340562624548) (lf 1826971)) (node (lf 1564735) (lf 954855487496159272) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 1004384090159480844) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 79174032212100) (lf 3522845) (lf 8117315064743311228936) (lf 79174032212100)) (node (lf 31338833174565) (lf 819734304535265296) (lf 7231925408891845099558) (lf 31338833174565)) (node (lf 1663051) (lf 14362214486) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 990873288258060308) (lf 1876165) (lf 1876165))) (node (node (lf 114908697059469) (lf 3162451) (lf 7674584201973245181964) (lf 114908697059469)) (node (lf 63225878470707) (lf 6442876952) (lf 1062960569982206000) (lf 63225878470707)) (node (lf 7583965261) (lf 138546787221556) (lf 7583965261) (lf 7583965261)) (node (lf 70926084186161) (lf 882798991828877354) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269787) (lf 3473791) (lf 6567806583544469602324) (lf 1269787)) (node (lf 35737953542185) (lf 864776896805077020) (lf 9002893916859104002108) (lf 35737953542185)) (node (lf 134704470204565) (lf 7516979276) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 945860937456959544) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335443) (lf 1958111) (lf 1062972122370768988) (lf 1335443)) (node (lf 6509830161) (lf 119859854442586) (lf 6936777502612443775012) (lf 6509830161)) (node (lf 106115557171361) (lf 622644) (lf 106115557171361) (lf 106115557171361)) (node (lf 139103053717661) (lf 882782499154460684) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11476787339) (lf 3195179) (lf 6789203534629336137736) (lf 11476787339)) (node (lf 11342749833) (lf 1116971880479064080) (lf 936842186350526506) (lf 11342749833)) (node (lf 51132727140427) (lf 95663954493486) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781959) (lf 1004403882979688484) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570453523) (lf 3293533) (lf 1098955282677366796) (lf 5570453523)) (node (lf 33538661834773) (lf 105560632983576) (lf 7674692309255023198258) (lf 33538661834773)) (node (lf 102158438020456222141603906) (lf 864791190456238134) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 107764957872176) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944730714125) (lf 10939170840) (lf 7231925398996240449556) (lf 15944730714125)) (node (lf 105565532897448) (lf 981870488190664732) (lf 8707800059272789360708) (lf 105565532897448)) (node (lf 9076798001593970114710) (lf 1135024762163822678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1004418178241675324) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 9002641686692668473352) (lf 13221568645)) (node (lf 10773348927599102173218) (lf 85771570872336) (lf 7231970443788607258660) (lf 10773348927599102173218)) (node (lf 5704884293) (lf 12482871354) (lf 5704884293) (lf 5704884293)) (node (lf 106390194929471084095471648) (lf 1098983321835044876) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 702640716170477700) (lf 3211577) (lf 7305757404690416893960) (lf 702640716170477700)) (node (lf 1433647) (lf 92364077334552) (lf 936846584397054000) (lf 1433647)) (node (lf 51132458639373) (lf 963865984212058158) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 990882084351082532) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3178861) (lf 8707709956493916209164) (lf 46732801187861)) (node (lf 31339772796967) (lf 119853210615832) (lf 8117477217419641045042) (lf 31339772796967)) (node (lf 8929206032956583854226) (lf 954868679756578880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582258228) (lf 1004403883919212594) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 103914386186381) (lf 1116982328255512604) (lf 7674692292762348781588) (lf 103914386186381)) (node (lf 103916399583387) (lf 136350717116456) (lf 9003002014245277368400) (lf 103916399583387)) (node (lf 8120868889) (lf 1004392885984198664) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419804) (lf 945863680263340100) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3326221) (lf 738665108900970504) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 9664462864) (lf 8117477209723059650596) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 14362001484) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 1004406080929234964) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3260741) (lf 9003074032256896827400) (lf 11745222795)) (node (lf 35737416622121) (lf 786456) (lf 990895278289027120) (lf 35737416622121)) (node (lf 131405532684431) (lf 102259682132020) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906717924) (lf 882796792805621798) (lf 15906717924) (lf 15906717924))) (node (node (lf 5838659591) (lf 3342709) (lf 8707854071681992327180) (lf 5838659591)) (node (lf 135801968418983) (lf 10469900316) (lf 8117450199120411656248) (lf 135801968418983)) (node (lf 7852433477) (lf 954876376337989708) (lf 7852433477) (lf 7852433477)) (node (lf 1135043461982748884) (lf 1062954527366152242) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117414157133615939724) (lf 1597536) (lf 8707800032884510294036) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 7822239234749645635624) (lf 35738221977629) (lf 35738221977629)) (node (lf 120410684874907) (lf 891787499385962504) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224522429) (lf 1062958370959122502) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 286739) (lf 2105595) (lf 1062972121565462608) (lf 286739)) (node (lf 1564815) (lf 105564055928896) (lf 8707628904894762926116) (lf 1564815)) (node (lf 516143) (lf 100067235512366) (lf 516143) (lf 516143)) (node (lf 53332555702301) (lf 860278797688422412) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 92368641532036) (lf 3490079) (lf 8707628889501600137224) (lf 92368641532036)) (node (lf 31338833174537) (lf 7896071233846752313360) (lf 7231952430489609371686) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 14630649946) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676901) (lf 1062972117538930708) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817677) (lf 3293523) (lf 6789149493632830849036) (lf 114909770817677)) (node (lf 102816619585683) (lf 837769590141796376) (lf 1098992666072973360) (lf 102816619585683)) (node (lf 62127843418129) (lf 981901273039798324) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 1004423674591936554) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6107389979) (lf 10939924496) (lf 828743699055116308) (lf 6107389979)) (node (lf 66524279119913) (lf 954848888547278876) (lf 9002947960054632546364) (lf 66524279119913)) (node (lf 1098995421161226388) (lf 954876377143345230) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130805) (lf 1098983324787834936) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1409359877) (lf 2105473) (lf 1099008064269221996) (lf 1409359877)) (node (lf 12953329809) (lf 136352529055840) (lf 7674647265562168016932) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 14630469684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 138553297944732) (lf 909804096918732812) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 13624500363) (lf 3359023) (lf 8117369107938839773192) (lf 13624500363)) (node (lf 58827831894059) (lf 837755296490422296) (lf 7674647268860702900266) (lf 58827831894059)) (node (lf 59928551710789) (lf 819750797209681966) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711983273) (lf 882795693293994020) (lf 16711983273) (lf 16711983273))) (node (node (lf 14161191059) (lf 3408225) (lf 7674647252368028483596) (lf 14161191059)) (node (lf 64324987412501) (lf 119852807847960) (lf 7453367409167124955186) (lf 64324987412501)) (node (lf 102158438020456222074355730) (lf 100062001201206) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 108858027065392) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537319477269) (lf 117658683621400) (lf 9002812830075578630164) (lf 33537319477269)) (node (lf 1116998273120780456) (lf 95668786282536) (lf 9002956971651933814852) (lf 1116998273120780456)) (node (lf 5839167513) (lf 1135026961187078234) (lf 5839167513) (lf 5839167513)) (node (lf 16846315707) (lf 1098983325056270396) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 666607514862911496) (lf 11074183301)) (node (lf 125355601207458) (lf 756683908678221840) (lf 8707709969688055742500) (lf 125355601207458)) (node (lf 116561454579844) (lf 138550948364346) (lf 116561454579844) (lf 116561454579844)) (node (lf 876647) (lf 738671709124853780) (lf 876647) (lf 876647))) (node (node (lf 85771370446980) (lf 3506491) (lf 7674728314962298044424) (lf 85771370446980)) (node (lf 25841409253391) (lf 92365419511832) (lf 891813885987192880) (lf 25841409253391)) (node (lf 1695823) (lf 1116988373153480750) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1062972118612672548) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 8707745985290935238668) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 138546787385368) (lf 9002947954557074407474) (lf 30239992635415)) (node (lf 5704933445) (lf 927847083871420480) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028083) (lf 882803389875388466) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914654638229) (lf 837761900606865448) (lf 7453367392674450538516) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 783718699239850024) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 991257) (lf 122604673695752) (lf 991257) (lf 991257)) (node (lf 114852675792886373586534460) (lf 1004423676336767044) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 7231862342004387381256) (lf 13355901063)) (node (lf 100616656707719) (lf 783705503489703952) (lf 9002947946860493013028) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 16643981388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990851) (lf 891817739512496148) (lf 1990851) (lf 1990851))) (node (node (lf 13892968591) (lf 3211591) (lf 6936642381429482881036) (lf 13892968591)) (node (lf 62126769446959) (lf 95661001654296) (lf 909834881834975280) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 1135009369000722484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 990896932522786854) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 3449251) (lf 738671705970737172) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 837755296490618908) (lf 8117477220718175928376) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 981901273039798348) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 860290895269298232) (lf 7986798679) (lf 7986798679))) (node (node (lf 270351) (lf 16912769148) (lf 9002956945263654748180) (lf 270351)) (node (lf 11658900736126696767540) (lf 7600923341861002149928) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9224371956933029609626) (lf 1004417075240370184) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 1004417079669555274) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204357) (lf 2105535) (lf 1004423677276291154) (lf 1204357)) (node (lf 2214830105) (lf 10939662412) (lf 846766893926055972) (lf 2214830105)) (node (lf 1564847) (lf 116559910174766) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 105012756086796) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 5033271307) (lf 3227941) (lf 846751500763267080) (lf 5033271307)) (node (lf 31339370061833) (lf 79172354015248) (lf 9002857875967457067046) (lf 31339370061833)) (node (lf 120410416439435) (lf 16912449632) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 1004393987374891044) (lf 1892455) (lf 1892455))) (node (node (lf 936828446616682632) (lf 3293529) (lf 801717702841729036) (lf 936828446616682632)) (node (lf 1089971177395601554) (lf 963870381587218456) (lf 1098999263142838320) (lf 1089971177395601554)) (node (lf 62128917192721) (lf 117654187327540) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 105015306240048) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 864780748316999696) (lf 909808493555744788) (lf 14698127515)) (node (lf 66524816023577) (lf 85769423781916) (lf 7674737355146901635140) (lf 66524816023577)) (node (lf 5839151175) (lf 963886874932985940) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283577) (lf 1004410481660166204) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2483134469) (lf 8658067521) (lf 6051162634893771505672) (lf 2483134469)) (node (lf 417827) (lf 9663873040) (lf 6936804524210208047140) (lf 417827)) (node (lf 581699) (lf 16912449588) (lf 581699) (lf 581699)) (node (lf 794719) (lf 945860934504169484) (lf 794719) (lf 794719))) (node (node (lf 42333143965709) (lf 3195187) (lf 7231952413996934955016) (lf 42333143965709)) (node (lf 102816082649227) (lf 85768349646872) (lf 7305739408983605051434) (lf 102816082649227)) (node (lf 59928551710733) (lf 7600923345159537033262) (lf 59928551710733) (lf 59928551710733)) (node (lf 136354878750888) (lf 909832139095752740) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 14161240211) (lf 3514795) (lf 7453313345080875483148) (lf 14161240211)) (node (lf 31339638464533) (lf 113256140750872) (lf 8707746006181656166450) (lf 31339638464533)) (node (lf 133605361361107) (lf 981884780768084022) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 114355585286192) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569869) (lf 10939662360) (lf 7453313349478921994260) (lf 51131384569869)) (node (lf 32439015923739) (lf 105564391079976) (lf 8117504250012521594950) (lf 32439015923739)) (node (lf 991319) (lf 134153237332063) (lf 991319) (lf 991319)) (node (lf 9298289549712696230074) (lf 891820484734795844) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1105927) (lf 3457287) (lf 7231790284410349322248) (lf 1105927)) (node (lf 30239724216359) (lf 100065222246416) (lf 7674728330355460833316) (lf 30239724216359)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581))) (node (node (lf 5301739535) (lf 3375425) (lf 7674737322161552801800) (lf 5301739535)) (node (lf 131403384971431) (lf 12214255640) (lf 990893079265738800) (lf 131403384971431)) (node (lf 131405666967755) (lf 954863182198259764) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 860280998456541222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771907383428) (lf 3441009) (lf 8117477196528920117260) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 10469408796) (lf 7231970454783723536440) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 9150539929242110165056) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 909832140035276850) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719763613) (lf 12215148598) (lf 8707745989688981749780) (lf 121508719763613)) (node (lf 9224227823600260169882) (lf 864783491727261736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 828737104602660872) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 1098986074036666436) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 8117306057544056471560) (lf 22541666230281)) (node (lf 127005338427527) (lf 819734300642934800) (lf 828753594659766310) (lf 127005338427527)) (node (lf 581701) (lf 13825343566) (lf 581701) (lf 581701)) (node (lf 7852630117) (lf 909808494965243924) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3162443) (lf 8707529812508821061644) (lf 44531361882121)) (node (lf 62125695639569) (lf 1116988373152940056) (lf 1062957271447273520) (lf 62125695639569)) (node (lf 53331750412365) (lf 105559559241780) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 1098983323579875366) (lf 7449927727) (lf 7449927727))) (node (node (lf 13745439023113) (lf 3375485) (lf 7231862348601457147924) (lf 13745439023113)) (node (lf 31339772813353) (lf 85768349843484) (lf 9002947957855609290808) (lf 31339772813353)) (node (lf 134705007206611) (lf 1135023662652096588) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 1004410481391730744) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 10939531316) (lf 747687701318516772) (lf 1319067)) (node (lf 139100906021021) (lf 864783494948585512) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555817037) (lf 1004423672310235144) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513899808129212) (lf 990902975072010314) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335431) (lf 2056383) (lf 1098993765584724050) (lf 1335431)) (node (lf 2214797329) (lf 1135020366734786638) (lf 990882084149395492) (lf 2214797329)) (node (lf 96718788228421268288241712) (lf 138550143057966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 105181121531399715324264476) (lf 828739303625916428) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 9597722763) (lf 3162407) (lf 945830694041813000) (lf 9597722763)) (node (lf 12416524455) (lf 9150548910053085855760) (lf 8707773021182350671910) (lf 12416524455)) (node (lf 1053955576127045770) (lf 819750793317351470) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892551) (lf 860285396368900132) (lf 1892551) (lf 1892551))) (node (node (lf 1204243) (lf 3539291) (lf 909804095509233676) (lf 1204243)) (node (lf 31339638579237) (lf 105558217064472) (lf 7674674294856513683506) (lf 31339638579237)) (node (lf 14027440272) (lf 138546787385396) (lf 14027440272) (lf 14027440272)) (node (lf 7986896947) (lf 122607894986800) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698111115) (lf 1116982327450206224) (lf 1062930883168043028) (lf 14698111115)) (node (lf 106115288719529) (lf 954848890426392604) (lf 8707773037675025088580) (lf 106115288719529)) (node (lf 1108007568553951430) (lf 1117009263874277460) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 1004413780195098684) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630814725) (lf 8657838145) (lf 7231754255613330292744) (lf 4630814725)) (node (lf 1466531) (lf 963849490866044944) (lf 7674674287159932289060) (lf 1466531)) (node (lf 1630403) (lf 12214599734) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 1004423672578670604) (lf 1827035) (lf 1827035))) (node (node (lf 9887797112474035109892) (lf 3326259) (lf 8117396129536604045320) (lf 9887797112474035109892)) (node (lf 1053944579064422562) (lf 11274616856) (lf 8117504234619358806058) (lf 1053944579064422562)) (node (lf 59929625501773) (lf 9298023799943902789678) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742795) (lf 936838888822538276) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944596496403) (lf 3228003) (lf 9002839847275296391180) (lf 15944596496403)) (node (lf 64325524299813) (lf 1117009263874179096) (lf 8117459203021131530290) (lf 64325524299813)) (node (lf 133605361344659) (lf 102261024456762) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329415221) (lf 129755190755376) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663781805736230924) (lf 10940022812) (lf 9002839851673342902292) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 117659019165736) (lf 9003074068540780544074) (lf 94905178124558541550600218)) (node (lf 8120967253) (lf 666607518017028104) (lf 8120967253) (lf 8120967253)) (node (lf 70926889558077) (lf 1004413780731969604) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 79187223900077411688054791) (lf 3178765) (lf 8707529810309797806088) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 113259361976336) (lf 7453376408669798318116) (lf 56628003266567)) (node (lf 6912925767) (lf 136352327729216) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1004400583371014164) (lf 1876131) (lf 1876131))) (node (node (lf 9731956875) (lf 3522881) (lf 8707800026287440527368) (lf 9731956875)) (node (lf 1071961176664260774) (lf 13825064984) (lf 891816085010481200) (lf 1071961176664260774)) (node (lf 131405666967695) (lf 100063074762804) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144652) (lf 1004403883113906214) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 954848892909928580) (lf 3539313) (lf 8117504218126684389388) (lf 954848892909928580)) (node (lf 101717107859607) (lf 113260167282716) (lf 7305793459875714990136) (lf 101717107859607)) (node (lf 64327135158293) (lf 105560633245760) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 1004418177570586674) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121508719730829) (lf 14228414548) (lf 8117477200926966628372) (lf 121508719730829)) (node (lf 68723839311931) (lf 92366493351976) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439131) (lf 882810539452432392) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 936857580520210502) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 79790579942186610048679940) (lf 3375389) (lf 6567788562548890320904) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 954842291477315600) (lf 990883183661023270) (lf 8486322021408760414342)) (node (lf 663621) (lf 14227996756) (lf 663621) (lf 663621)) (node (lf 7852564517) (lf 1004417076045676564) (lf 7852564517) (lf 7852564517))) (node (node (lf 82209907429036952849072140) (lf 3342667) (lf 6936714439023520940044) (lf 82209907429036952849072140)) (node (lf 11216124826914795094032) (lf 5100699672) (lf 1062958370958917680) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 116553870311476) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 860288695306485802) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893641) (lf 3506557) (lf 747678905225494548) (lf 1677893641)) (node (lf 35737953558553) (lf 7084387479601361141788) (lf 7305793462074738245692) (lf 35737953558553)) (node (lf 134704470319253) (lf 1135024762163740748) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 909832140437930040) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826977) (lf 100066497658934) (lf 7674593222366639472676) (lf 1826977)) (node (lf 1135012671898730652) (lf 927833888658145320) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398294557) (lf 1098953083654496264) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 1062972121162809418) (lf 1056879) (lf 1056879)))))) (node (node (node (node (node (lf 90119) (lf 974959) (lf 990906273606893648) (lf 90119)) (node (lf 1237135) (lf 102265521045562) (lf 6789167521225479897124) (lf 1237135)) (node (lf 532543) (lf 963862685677174824) (lf 532543) (lf 532543)) (node (lf 68725987057749) (lf 860277698176778252) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 756683911430455428) (lf 3359007) (lf 8707610875103090622472) (lf 756683911430455428)) (node (lf 22542605918217) (lf 9150404794865009737744) (lf 8707664934791293583398) (lf 22542605918217)) (node (lf 50033081294923) (lf 136353804124246) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876133) (lf 1004423673115541524) (lf 1876133) (lf 1876133))) (node (node (lf 114908697059465) (lf 3195219) (lf 8707601870102859120652) (lf 114908697059465)) (node (lf 92484965266054652776169490) (lf 7516618776) (lf 945870276460675120) (lf 92484965266054652776169490)) (node (lf 5436448785) (lf 113256140750900) (lf 5436448785) (lf 5436448785)) (node (lf 62129722499121) (lf 936842187357421610) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946378251) (lf 3506559) (lf 6936741465019331723284) (lf 1946378251)) (node (lf 35737953542169) (lf 9150449837458353291292) (lf 8117477222917199183932) (lf 35737953542169)) (node (lf 1098999269653364932) (lf 136347495694412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 1004418177973239864) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 1958079) (lf 1098999268176199772) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 119857707090010) (lf 7231925407792333471780) (lf 6510092321)) (node (lf 141300197728441) (lf 13825065012) (lf 141300197728441) (lf 141300197728441)) (node (lf 138553297944788) (lf 1004410478438940684) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 13624270987) (lf 3244331) (lf 7231925392399170682888) (lf 13624270987)) (node (lf 12416524425) (lf 10469212184) (lf 6789203553321033809962) (lf 12416524425)) (node (lf 59928820162635) (lf 95665028235310) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 860290893927120932) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3342685) (lf 6789203536828359393292) (lf 10134659219)) (node (lf 64325524299827) (lf 1116998268757737496) (lf 8117414167024857743410) (lf 64325524299827)) (node (lf 102157552558725185994768402) (lf 864791191529979958) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 107758515421232) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537051025429) (lf 100066497314840) (lf 7305712375291212873748) (lf 33537051025429)) (node (lf 1116998273120780456) (lf 1116978477548699676) (lf 9002947964452679057476) (lf 1116998273120780456)) (node (lf 6510272597) (lf 1117010363386036310) (lf 6510272597) (lf 6510272597)) (node (lf 16980599003) (lf 990896933999181884) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 6051198663690790535176) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 92368640737296) (lf 7453331372673524531236) (lf 10773348921001831055364)) (node (lf 97926681115943859833552900) (lf 116560715481146) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1098955282677751820) (lf 843877) (lf 843877))) (node (node (lf 702640716170477700) (lf 3277113) (lf 7674692286165279014920) (lf 702640716170477700)) (node (lf 26941189349415) (lf 927833887449874456) (lf 1098976173398310960) (lf 26941189349415)) (node (lf 59928551661581) (lf 9150548926545760272430) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1004423674189283364) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 7453367388276404027404) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 1135026961187029016) (lf 9002920932959310135346) (lf 31339772796951)) (node (lf 8929206034056095482002) (lf 105559559340096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 860290894866645042) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121506572230797) (lf 11275624488) (lf 8117414150532183326740) (lf 121506572230797)) (node (lf 138001394393259) (lf 138549740404776) (lf 9003074071839315427408) (lf 138001394393259)) (node (lf 991329) (lf 860278797419986952) (lf 991329) (lf 991329)) (node (lf 114852675792889672658419772) (lf 1004418178778546244) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 6567779555349635563528) (lf 11208351879)) (node (lf 100617059377319) (lf 9664593936) (lf 8707773020082839044132) (lf 100617059377319)) (node (lf 118211393151111) (lf 14630469708) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891))) (node (node (lf 13892706443) (lf 3293509) (lf 6051198665889813790732) (lf 13892706443)) (node (lf 26941189333009) (lf 917528) (lf 1062952873400696880) (lf 26941189333009)) (node (lf 8781650092566125297862) (lf 954865381221548084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16913375466) (lf 891817740720455718) (lf 16913375466) (lf 16913375466))) (node (node (lf 5838921751) (lf 3252619) (lf 9003074034455920082956) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 8707746009480191049784) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 981897974504865868) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 1335408) (lf 9002947938064399990804) (lf 8117414155484147122316)) (node (lf 68723839311925) (lf 819747497601056808) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 1098987168514957382) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105591) (lf 1098992671106433104) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 1116998271643877440) (lf 9002776810074652622884) (lf 1826959)) (node (lf 1581247) (lf 102266258800686) (lf 1581247) (lf 1581247)) (node (lf 68725987057693) (lf 747674510333100044) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1138699) (lf 3522847) (lf 9002776794681489833992) (lf 1138699)) (node (lf 31339370061861) (lf 864770299735310352) (lf 7674674288259443916838) (lf 31339370061861)) (node (lf 99740291233316286277107722) (lf 138553095848026) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547845) (lf 1098983322371915796) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817673) (lf 3342675) (lf 7453232280287582666764) (lf 114909770817673)) (node (lf 133603213598867) (lf 864791188308672536) (lf 990907372917112880) (lf 133603213598867)) (node (lf 7584096337) (lf 116554675683380) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991998988336) (lf 1098983323848310826) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537361555) (lf 89619861766160) (lf 846758097833033748) (lf 10537361555)) (node (lf 66524279119897) (lf 963856087936237596) (lf 8707854098070271393852) (lf 66524279119897)) (node (lf 9003002017000365523092) (lf 963883576398102606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 1099000916973879352) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483101701) (lf 8658067577) (lf 1099008059235991647) (lf 2483101701)) (node (lf 303139) (lf 138549404860512) (lf 8117369123332002562084) (lf 303139)) (node (lf 1153027620231151776) (lf 786484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135028616763703452) (lf 1004413776973873164) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 8707664918298619166728) (lf 7453250302387237781643)) (node (lf 10994736881380318601250) (lf 864776894657298456) (lf 9002812842170206535722) (lf 10994736881380318601250)) (node (lf 42336231399437) (lf 9150404811357684154414) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644882660) (lf 1004410480049553444) (lf 16644882660) (lf 16644882660))) (node (node (lf 12013723795) (lf 3440993) (lf 9002812825677532119052) (lf 12013723795)) (node (lf 33538930286629) (lf 6443073560) (lf 7674728338052042227762) (lf 33538930286629)) (node (lf 120410953392339) (lf 100063074943030) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 111063492804656) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 117660831105048) (lf 6936804515414115024916) (lf 33537050976269)) (node (lf 136352328261800) (lf 11274715176) (lf 8707854102468317904964) (lf 136352328261800)) (node (lf 794711) (lf 136347495825504) (lf 794711) (lf 794711)) (node (lf 16846250203) (lf 1098981670956818492) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 6567707497755597504520) (lf 13221666949)) (node (lf 1026913085091496068) (lf 756683909751963664) (lf 9002857874867945439268) (lf 1026913085091496068)) (node (lf 125357547602052) (lf 12885524544) (lf 125357547602052) (lf 125357547602052)) (node (lf 942183) (lf 1004392886789505044) (lf 942183) (lf 942183))) (node (node (lf 85771571798148) (lf 3522875) (lf 8707745983091911983112) (lf 85771571798148)) (node (lf 61026049810471) (lf 92366493253656) (lf 909828284765110320) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 837769590141796404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 1098983323445657636) (lf 16846250187) (lf 16846250187))) (node (node (lf 83418980840616371656237060) (lf 3285391) (lf 9002893890470824935436) (lf 83418980840616371656237060)) (node (lf 65424633258023) (lf 136347495825432) (lf 9002956961756329164850) (lf 65424633258023)) (node (lf 7852433491) (lf 7896161332227578953792) (lf 7852433491) (lf 7852433491)) (node (lf 136905641320661) (lf 1004410480989077554) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682645) (lf 92369916264488) (lf 7674728321559367811092) (lf 121506840682645)) (node (lf 9224227824150620029098) (lf 783718700582027304) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449786155032) (lf 860285394489851912) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 139105067245805) (lf 1062957277017636932) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 7305649318299359805448) (lf 13356032135)) (node (lf 127005875314855) (lf 6715398548333900709904) (lf 8707854084876131860516) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 16912449612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 891794096455729172) (lf 1990819) (lf 1990819))) (node (node (lf 7600842263877932630150) (lf 3260743) (lf 7231790286609372577804) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 819750793317302296) (lf 936856480001851440) (lf 62125695688721)) (node (lf 8781650092016033906830) (lf 105558217064500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 1004423674323501094) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642887) (lf 3473785) (lf 6567779561946705330196) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 864776894657495068) (lf 8707773031077955321912) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 116554675683404) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 1004406083345154104) (lf 7986798647) (lf 7986798647))) (node (node (lf 778273) (lf 864786790463569966) (lf 8707854076080038838292) (lf 778273)) (node (lf 11658900734477227950108) (lf 7822284270745919422504) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9224371956382669815962) (lf 945860934235734024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 945866978798223434) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335429) (lf 2056439) (lf 1062964968028889170) (lf 1335429)) (node (lf 2214830097) (lf 981897979403911246) (lf 882795691481890852) (lf 2214830097)) (node (lf 1581121) (lf 11677728814) (lf 1581121) (lf 1581121)) (node (lf 105181121531399715726983244) (lf 860285394758287372) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 2885804043) (lf 3260709) (lf 882780298319101960) (lf 2885804043)) (node (lf 92919941079177) (lf 927820694518611984) (lf 7674728331454972461094) (lf 92919941079177)) (node (lf 129206509461643) (lf 16643981424) (lf 129206509461643) (lf 129206509461643)) (node (lf 6912794663) (lf 860280998322323492) (lf 6912794663) (lf 6912794663))) (node (node (lf 936836693155233932) (lf 3342681) (lf 828739301008605196) (lf 936836693155233932)) (node (lf 1089973376418857106) (lf 100062001020952) (lf 1099008059235991600) (lf 1089973376418857106)) (node (lf 1712334) (lf 119853210615860) (lf 1712334) (lf 1712334)) (node (lf 7852679251) (lf 122607492284464) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627475) (lf 927831143100301328) (lf 936830091722620948) (lf 12550627475)) (node (lf 66524279021593) (lf 927827291588378652) (lf 8707755023276515573828) (lf 66524279021593)) (node (lf 135804116164807) (lf 963886876006727764) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114361) (lf 1004411581171810364) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4630618117) (lf 8658034801) (lf 630578717843881992) (lf 4630618117)) (node (lf 1351843) (lf 79168327057424) (lf 7231952429390097743908) (lf 1351843)) (node (lf 614467) (lf 102266795671606) (lf 614467) (lf 614467)) (node (lf 778331) (lf 945832893937762316) (lf 778331) (lf 778331))) (node (node (lf 9887580933094851559428) (lf 3227955) (lf 7305739390291907379208) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 85769423388696) (lf 9002839863767970807850) (lf 129205167055019)) (node (lf 51132727140421) (lf 7822284274044454305838) (lf 51132727140421) (lf 51132727140421)) (node (lf 16644882600) (lf 909817291058266148) (lf 16644882600) (lf 16644882600))) (node (node (lf 14161436819) (lf 3539297) (lf 7674674273965792755724) (lf 14161436819)) (node (lf 64325255864357) (lf 963886874261880856) (lf 9002893911361545863218) (lf 64325255864357)) (node (lf 133605361377491) (lf 1135007169977778230) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 115461539381296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 136350381572120) (lf 7674674278363839266836) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 11274911784) (lf 8117504252211544850506) (lf 67623924949035)) (node (lf 712729) (lf 630578720997998600) (lf 712729) (lf 712729)) (node (lf 2072701) (lf 1004411581708681284) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 7305577260705321746440) (lf 2617319431)) (node (lf 56627600613383) (lf 102264245534736) (lf 8117450188125295378468) (lf 56627600613383)) (node (lf 5839118407) (lf 119859653066816) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 105013292957716) (lf 1925349) (lf 1925349))) (node (node (lf 3154239499) (lf 3408193) (lf 8707754990291166740488) (lf 3154239499)) (node (lf 131403384971407) (lf 12482723864) (lf 1062950674377408560) (lf 131403384971407)) (node (lf 114912858300559) (lf 963870381587218484) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 105014500917286) (lf 1941613) (lf 1941613))) (node (node (lf 954848892909928580) (lf 3457393) (lf 8707773006888699510796) (lf 954848892909928580)) (node (lf 101717107957927) (lf 102265050841116) (lf 7674692312553558081592) (lf 101717107957927)) (node (lf 51132995624981) (lf 963875879816708160) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641205973) (lf 936853737799548978) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914386137229) (lf 12483584058) (lf 9002893894868871446548) (lf 103914386137229)) (node (lf 1548349) (lf 954855485616848936) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1004403881100640264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 1098986069003329604) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1677860873) (lf 3408153) (lf 8707601867903835865096) (lf 1677860873)) (node (lf 6715398561535624495238) (lf 864770297587728400) (lf 846767993437683750) (lf 6715398561535624495238)) (node (lf 4765294601) (lf 117661971955796) (lf 4765294601) (lf 4765294601)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3244363) (lf 9002677717688710758412) (lf 44533509398541)) (node (lf 62126769446929) (lf 100059182432280) (lf 1098986069003108400) (lf 62126769446929)) (node (lf 62127843434573) (lf 105560632983604) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 1099000915765919782) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 3391869) (lf 7305649324896429572116) (lf 1677910037)) (node (lf 31339772813337) (lf 85769423585308) (lf 8117513249515194957880) (lf 31339772813337)) (node (lf 121510330785941) (lf 981902372551442508) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 891817741928415288) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 10939662388) (lf 6789149506826970382372) (lf 1319063)) (node (lf 139101174472861) (lf 927833887450169384) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057755) (lf 1062924286098661384) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 1004423676739420234) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204363) (lf 2023663) (lf 1099000918718709842) (lf 1204363)) (node (lf 4362346521) (lf 116559172075604) (lf 1062939679261065252) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 12214255668) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053766869) (lf 1004403881369075724) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 10403029131) (lf 3211559) (lf 990866690986606600) (lf 10403029131)) (node (lf 11342766217) (lf 981863890047156240) (lf 828755793683021866) (lf 11342766217)) (node (lf 1053962173196812426) (lf 837765192095268910) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1892519) (lf 1004400584444756004) (lf 1892519) (lf 1892519))) (node (node (lf 3422724115) (lf 3178845) (lf 936825693676109836) (lf 3422724115)) (node (lf 31339638579221) (lf 954868679756480536) (lf 8117396152626348228658) (lf 31339638579221)) (node (lf 14027440272) (lf 138546787516468) (lf 14027440272) (lf 14027440272)) (node (lf 8255332435) (lf 105015977410608) (lf 8255332435) (lf 8255332435))) (node (node (lf 14698373275) (lf 92369915805720) (lf 1098959680723877908) (lf 14698373275)) (node (lf 136902151184567) (lf 8043744272225569259548) (lf 9002920942854914785348) (lf 136902151184567)) (node (lf 999917328870719638) (lf 981902372954128470) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 936853738470637628) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 17249050873) (lf 7305541231908302716936) (lf 9463472261)) (node (lf 1351717) (lf 79171279847440) (lf 8117396144929766834212) (lf 1351717)) (node (lf 1663171) (lf 12214730806) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1062954524816015372) (lf 1827031) (lf 1827031))) (node (node (lf 9887797112474236461060) (lf 3359031) (lf 8707691939896383438856) (lf 9887797112474236461060)) (node (lf 1053937981793255562) (lf 783718697226534936) (lf 828760191729549360) (lf 1053937981793255562)) (node (lf 51132727140365) (lf 95665028431918) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742763) (lf 945860936114782244) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 3260771) (lf 7231970430594467725324) (lf 29139004497941)) (node (lf 64325524299797) (lf 117654187327512) (lf 9002902918560800620594) (lf 64325524299797)) (node (lf 8929206034056162730178) (lf 963872581281824826) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867061) (lf 134153237332016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86322065875085) (lf 927831143905607708) (lf 7231970434992514236436) (lf 86322065875085)) (node (lf 103916399648939) (lf 119858042454056) (lf 8117513262709334491216) (lf 103916399648939)) (node (lf 6510256153) (lf 1004384089891045384) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366109) (lf 936856481008582724) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 9002677715489687502856) (lf 9597689991)) (node (lf 56628540137479) (lf 116557896908816) (lf 7674737337554715590692) (lf 56628540137479)) (node (lf 56630151012359) (lf 138551351017536) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925351) (lf 860288693830090772) (lf 1925351) (lf 1925351))) (node (node (lf 9731956871) (lf 3547567) (lf 9002947931467330224136) (lf 9731956871)) (node (lf 1071961176664260750) (lf 14227767320) (lf 909830483788398640) (lf 1071961176664260750)) (node (lf 131405532717255) (lf 1116992771199516724) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590604) (lf 860290894061338662) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 116558702747780) (lf 3178869) (lf 8707800028486463782924) (lf 116558702747780)) (node (lf 135802102669479) (lf 116558702215196) (lf 7453367412465659838520) (lf 135802102669479)) (node (lf 6241820741) (lf 1116998268757999680) (lf 6241820741) (lf 6241820741)) (node (lf 1135043461982863572) (lf 990896933328093234) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6936696433977169445004) (lf 14362632278) (lf 8707773011286746021908) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 7084369471799921393704) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003542139083) (lf 882780300131205128) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 1004417079401119814) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 92918464454791) (lf 3391773) (lf 6789149491433807593480) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 79171280076816) (lf 1098969576328527910) (lf 8486322024707295297670)) (node (lf 5436383241) (lf 138552693194836) (lf 5436383241) (lf 5436383241)) (node (lf 6778560549) (lf 945860935041040404) (lf 6778560549) (lf 6778560549))) (node (node (lf 82209907429036952849072136) (lf 3391821) (lf 7231862344203410636812) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 116553870114840) (lf 1098987168514752560) (lf 1466419)) (node (lf 53331750412305) (lf 119852807847988) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 1004403883382341674) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 3359103) (lf 6567788569145960087572) (lf 3825410069)) (node (lf 66524816023607) (lf 9150422815860589019164) (lf 7453367414664683094076) (lf 66524816023607)) (node (lf 134705007206597) (lf 119853210615884) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 909828286174543928) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 100066497790006) (lf 8117315080136474017828) (lf 1269911)) (node (lf 1135012671898730652) (lf 927833889731887144) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718605901) (lf 1099000913752653832) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056863) (lf 1098989372571549770) (lf 1056863) (lf 1056863)))))))
set_option maxRecDepth 524288 in
private def p37087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc04982b2aa035404a81914b095a4592a81d5012a0612ac8a65503896254068ab91550986451a67cc4bf097612a49cd4cdfa31a05f48494b0996362c2467c8cd1072a337a67cc37d070633e2584cb1b16122bdc1bf8afaa9ff01340aa4d8b9b02362c2fb8d84a9fb20c43e454fb88221c9c39583d4a9f312cc25793aea9ef00dca7954f58466026c15954ed846e53b2a79c677088d228e26386770d7e10cc1198093006e0acc451844691cf24a447354f1824200e41a0855d285a53bea12814a90e324a443854ed80920942a75c433098a06c4a19946729d323a4439c8d310e5539e028940ca9cb197c33087b4a7eb1aa49fa54e38d021a7ca4b4275903a206413a82e2a9c324c4a6fc95912ae1c42a6ec97712f2254aa6dc0e1022d53661fb94d7908210baa6ac835083d534e31a88390a2a1912a68c22d085d533e33a802f2899533633a87c10dbd532e33c86bf0466024ca2882b12993242c44854c78d0e1a0492c54c5a42e1c1c92a54c3916621b2a60d497107e20aaa5fc18102fa46c2a5ec7910f3220aaa5dc17d0ad2052aa5cc09b056122ce4b888b2823731a436c8c94822b046c0fc8114849f08dc026824ea96f52dc149828d23f552de9468287246d52d6a5a867d0cf24ecaa5ad2590cea496aa59c291051647ea93cd217050e49e2a58d4b1274a19ec9e354b18cea19dc9d354af8ce21d3437054ad826e151a1a9c40b06a552ae2d385b3165152a6343940ca8e3101ca3854a7887a01a40768470a94b1a1c024940ca947028c24d54a1832a064424d549f8c7e1bac013818f042152768b6828722f9526e496949992f221faa4bc7a50f4619c2a4ac5f918cd524e116949181c20462a47d21b24f60a1c84d40cf8d961c0a065c0cb0026033a13dc23904f55236051849ca7eb08e49fa4431881e210c1cf8430a90752349d2948327315236a4684af095a457aa46d3b9098e454aa45c6cf093a126401087ab0ce152262078430a90f1a0c3cb86b0a90b062c2eb5483896a12b48a442d18de6095416844eb8c8203b427554818146127a29ac7ab0a6a17aa86ed0cd21ba131c820547f907e20ac3d186cf0ce151f6a3e93a5098a457aa3ec4c309924522a3dd15d2786131c9d154798d0251de36386e4a8eb18d411394710c8a51ce46d8933926a24caa38c227084551be0239415004d51b63d0818d077551ae31e84110f6620aa227c04f089d51a639a8137062907a6070822d0221079e0f381f503d1519e1968571023e0532690c3910702348242cc89312e62162a32c04702a9518e08580c6a8c304aca2fc04703ae0552a2ec1dd0199516e4a38894a8b31efc26486dea8af1fb437354558cb6195423654538f7e15bc3a45451845e00d4125544f8d7a1b72a26c22f067a092aa25c6bf0db9512606281bf03960842a23c3c50421511636f944391c6251e4b38946a883074408480c4a87f0cf4a1dc7c10e91228ea1d88a2a87b1e0c0b8836a91eb23d4a1dc97111c150e600c8013010950de47a89711121008e0118013089d50d600c801302160212a19c67b007615c422354318e661ecc18b542f8aba04840a6542d8cfa0d04125542b8f0605c42d0542988721c5c090852aa84f0534a12c89710df253c437542391ea25c442e54218f1a1e4c415541f8096113aa0ec1f903ee0b8440f836c82bf1e9c2f541598d0e0932046c15f002a0562045c08d0022022aa0bc43f282d506e34f829d06ba01ac13e5419a82a0552a0bc6d3015a1272a0ac129024e0842275c70109d5504e20a870105c1504621d84d3089e195c24e42df882a0b7a3fcc6410e0213ba3fbc7f7101a1fe29f6c23d27d9503e32084ea91e324a4478495193022542475c97111e9211e42388eaa81b08dc127540188765002485c971114523b625892f29097212c48548b9909622e2424c84911d922d634993fc913f227c4b988b4a8171b7ca04c8f512e22512a03c973113d5016341868524b550063479400a80710ec342844ea803161422842db882a0b6a47dc43b089d213e42788faa7ff227c4b988a4913b25c444e48a792ce229a9fec23704a14fee498886792b2219a375c16b02de009a373c6eb0cae1b9a9fcc16d02d2009a217c40f085d4fde3d381950bd54fd6037827ca7e70fc4115842e8843101c2104d2982560c523b2c07f0102009a3afc7650cb21d7a58dcb1b1a520e3c1bc8b0e9a532c6c6948377164d2c6e1c48373070e2c6a9f8c23905a60aea9f7c5bf0b7a169c5a153638a96157c9b153ed82561cac18a53eb83ee07fc0f253e9a7d24d94257936ca7d312cc262935e9af72cc46c385b31af54f9e0c88195093d4f969f2936f098e4d7a9f2c4b5095e4d9a9f1c4c726fd4f860fc820103c94f7e9bd833d247d091e1178246a7af4f6c9ef93d6a7a34f449f0831b065e48b29f0d325063a49229efd3df249e0c7499453dba7b60ccc18d832f24654f669ec8333065e48829efc321066e48929eed21506564b029ebd3d727b74f6c193833d24454f6e921832326414f66909833d25b14f5e91a931906564d6a9e9d3d327ab141428784fb1ad14f4e54b8d850a222a5254bc5030a0e13cc54b53d1a63a48f41919356a79f019c035821094e70bb417b8a72a79b012c22950e7808e0572819d3cd206600ac01790e6a0674f34823803520654f360168033007240d29e5c227083d) (ReplayFast.packedGroup 6 0x212c47254eb8f96538e4a7892ca9ab22ac44654bb809a52a2a5cc05f00c2084249ec1f3127921ae07e870f10d62572a59c019010552be02194a8a917485c33d9220a90b255c387547f91920eeaa3ec1370e6a0c5aa3dc43f28fd51d620a9540a893011ca2454678466547aa2cc689295d514e20a9506a89b08e4a8c5441aa7254aa168c2f505a149e6a599278a87f00b4a5d542d8cea514aa0ec67d287d4f2e33a9458880f101ca3a4989a8fa51ea4c3c4b529f1261626394f6930708e4a714981880e53524bfc22f29e125e621994f292ef00eca7549738d8252e24b8c6372909259e0fd941c92c300e4a1649598cfa513249ac03f288124a621f948a923700eca334307846a0c1a121c22f0485108e2038422855f08cc15742b384660aca158c2330561124621b84908c8b18d4322435588160d52132c23104c90986118826084c708c4131448d886e12321a8c40b06a109261178248848b08bc122424b845e092a185c2350615237e20393ca883f101c20f441d880e107220dc4070835111e21984468a5310e42944463886a118a292c4390a4914b621c852c8a4f10e429345d78c6e175a267c63b099d221e46f888691bb237c46e48cf91be233a461c8df118521ae46f886a83e724d40f94883926a220a481c9351205234e49a891a90d324d4434400f91a6003a44dc8d3113521964698864917b234c45e484d92522132492c92912492456494891490c724a4431490d92522432428c95910a1255e4ac8956929f25e44bb491992f2246247fc97911fd232e4bc88ca9277260449d48539302214a464c981119122fe4c088be9287253c4b04923929e248a489c94f122523464a788d0918f253c463492192ce248247bc96711ed22c64b388b090bf259c42f491192e62442462c973118922be4b988ae911f25c4447484592e22112482c9711209202e4c2880a92832624405493f9306202a49ec987101524ee4bf880a8ca724fc3294939927a194a495c93b0ca5223e49c8652911b250c329488b9282194a0f9c88d03e5221e44781f290ab222c0f94853910e07ca02ec85300b9214642a805c801f2144007484d909a003a422c845001d21fe10d86350c8a24b44bc887f031206dc4bb879f0f9224ac4c088c9065a0eeaaa1c04f0b02114a1ddc40907750ef620483bc89a318ec268448b886e122a247c437091d122621b84888a5710e4295443b88765512a97c63d2a855486208952e88a310ec228415f8c7a057a14bc2972a41545e11c9516a79b10ec9e6551d88765472a91c23b2a4554462089510aa371104a8d54c78d0a531aa69c22529a551c641e9470a9eb1b04a7a54db845a536a13ac0e904e9528621f94a0a94710fca5154ad8e6a52b2a40c43f290150ce2199432a8a319e4a28545580ca5152a18c23d286151b6204946c82b308dc0ac548d887e5232227c43b089d507e21d941e8a6b18f429a53f78c464fdaa02c68728090b7620a82dc85c71054171424d846e0932277c64109dd0aee11d82ba857f08ec15f42bd84760af2aafc43f2799179e31e85e6889b10ec22644538876114a225c43b0895128621f84a0893710fc24d4499887e1262694c23d1a5113a632084e889cf190427344ed8c8213b21b4c41306d10db6209836c86df104c1b7453f888214fa1eac41107a90f3e20883ce879b10441e6427d847209f213cc23904f109fe11c827e858308ec16053f1814a4fc2188c23d06210c5611e83148a8f11042a345418882150213bc23904ed11be21e846e8b4b18fc2d245a38c7e168a2d0c63f0b410d9e209836686d7104c1b553f388224fca18cc23d06310c4e11e8312862f08f418b42c384760b0a238c43d08e111b621e846c88d310f4234446b887a11aa24ec43f0939127e21f849e8a8b11042a2459d8c7e16722cfc63f0b3d10ae207842a885b103c2164429881e10a22f7c63d0bdd17ae31e85ea8bd318f42f445ed8c7a17b29f3c43f27cd54fe21e953eaa2b1104a8a550b8476542aaaec691049d536611594d8a85718fca155469847a51a2a1ec4132879556e0259402a83708e4a0d5559809e50024b6c6830eb921e64b68878aaaf04b40ae555585b603a4aa9c0e10105222644481f28d631a0c35895518cc21d72460c96d1181553eaa58746aa9b01d4849554b91ce258aaa4c22b085d551e4388962aa8b1a2c2295543833a057aaa0c82b05b20842a9fc06f0d5211c2a9ec0e901ca009aa9dd19b25ca06bc89055398a9e15a42b291d0aa6f1e9c31187f2aa6b08dc34f94a9002209f2a99c189036d54c62ae93a8910b086c49b81b711be2212a97c7a9079d114602284508b5717142de85ab167d54b634f86b0a2b312b42639158a9cf1a4ca73552ba3ae15449d65529a3e24ec42ad93c8aa4f203c40b87eeaa4b4bdc8cf855b2621548e21f86d30ce10f4620883d0aa43010c0318082aa3f1afc04986530562250c455c8d3115554760288452aa3704b42a25519aa26545e031827caa2b18f431f853eaa271a9c351882a861308d41844cbb85de32ea2a1c441025a150aa88c7a907a12546220854290b724a442d48ad84721a7c13c42d181a6102c37988390a2a0b44388895111590f4e20883d2aa1f10443d483d2aa1b064c0f2550b8da602b416042e1882a0b82a84c40f045610a2128c2370d220942a83c2dd2a0b1bfc37d8670aa07)) (q (ReplayFast.packedGroup 6 0x59be39487e70ec559760f083f896db2dbc5b683dd16f1500605082ba9ddb00e40a5942504913b9e34e846e96173b6c12082810412104c411840f16125974a0086ab16163b8c33f848108ea09246e38ee71132019423788710b423bb472880412cd315f4b33c12d02b53bb6b37817f0ace052a585c6830896104c2078b09103a080c2c287550afe15e47288eed0bd605fc5828b03960617dc5855401805200f401c8ee328023942b2ec413081e3b6c5848eeb902a208c3cd4bd184820a042088413081e0c4ca3495f90e563bac7288ef50aba0d0401c867d0492225c4a196710f0e0ea45848eda8483090476c965d17a1598e12596618e8e55964a18896848309047498413081e599c5e8c4132cd2103c6688bd1082a5592aaec7b703460ff2120d66908261054207955d2cee3b64a738ee3048259a4209840f1dea52ec728966f007615c4b308cd10e320c2445d88b310e2257c0a58747072a598ab3bc41108260c4c1888659002a5032b30d65d065a3b62120c2411dea19f433d967684835984749867f04823b8caac8e50acc359a42098415081e5576aae8cd117a25596b308c9c848355946e39669082605f4561824115ed559633995651d2619fc7719679808a23eab3bce9329ce3b8ab34c413081e0e94b3456758e321d1ab39c7e907f559c6208841306261c5439587471de959be2088413023a047c1888ed8acdb1ca4a8d5669acd2103c76d966d06f60e0457d566d95820df45ea566b8826103c1d25669acba3b64b348e932aba3bd419694bb1ca159a6b2e8ed90826103cb33c31d2cc559963aa83fcaabb597476c8413081e5574728831f2cc70e9476d566185ca3b5ab2fc0430d225032b2ec41108260c4c18895f90cb21cac00a8e51281a3bd41a08e92acb7104c20a806304ed5966ac78246acaf08ec11c82dc8e5f1ccc39747cb8f3e1f2ab2ad1b726ea0d0491e56538072090ab28c68f283d593e379851305de1c42b26c6c90dc1592e0ff85eeac93067c3d985eaac8f20fc3aa879a830f037406f8026816702cc0c381b88ee306243cf83ba82cf1dc40b38354ac8b08b4b21c3a32c795906170959110224fcab1fc3e31895538ea7187ccac7b210ca44563b8dd6168a440c957110151be050823b28dd046e08d8c90877b086c1de56398b6a2cfab1bc5b70b9a368ab1acc930b9a2b92b19c5c70b762cf25b0cb61191e17e45b34b618bee183c5b053bb8b924eeab18c5c90b5e2b2ab17c1710b4958b62fb8abaa777171c2d78b42a73754044c3939b098e4eea09ac5cb1af504c609a8131042158ae36c8c9aac530114044562795d61b6457356258a5e1672b11c4ef0a2d588636c8c6cac3f004400c80ccac3b0a7435a561b8822064c108561983260f4ab0bc70101da13b2b0ad5f927ad584e46588d6ac230284aeec6c9057d56e61fa95b8aacf089cab347a1832654421dec1890f4217e41de95dd0371521630a86d91062086c284959d290a53aa9fdc217106202d443546b78d6e195435c40fda7f603f2b07c03f0189583629785a0ac17015c13255eb8e0257aab04c2db040e0dbab03c6d1058158164ab8708836f06dc0f88182ac0704fc10a81b6ac03086c284959cabff1e743e555fd8656428aafdc041010957e60958310abef05c42d155f585de306aaf9c2f5178953ae41994eaabe354f417055ef902e17aaaf6c301258157ae07682e0abd313aca859506abcf006c0aa55e583320842af1c201281d57861ce9489101e2044aec55df828a06f2aeec883119952164988803290921fe307887eabb708042f655d784ce0b7416d881f2bad576613382e12baf081c1b655d58a5e50aaa83c0ed2a0d574e43288e8aba3012c21d55cf808252e4013551f8082547aae6c2010231572e022844cab9316142295561844e5582ae3c12b02b55716348824cab871a349fe55c19106236aadfc6810dc921ae36c886a92e31e844b855bd8d0e1ad20c8c18f03221d92addc0c3293d535e0c78191004d246611694d69203246448055b98326543aadbc18f02a2078aadac80f102e1fd2ad9c865129956c6890911b09564472ad7c2992ab956b625792f48def1dec41544cf890e1bdc267472f8e5e20aaad5c04d27f956a640882e0ab4f00dc05e55a5ab4a131425992ecab4b4bcc2579302ab471ec41e955a1908a2244125486b81a61bcc435559f8e4a1d82acec60f10661912acdc81907a5566636482bcab2f1a3c2295595929e235aac9c04b0899564616d82e10df60b02ac7c89b11d1175e3d084870bad56369fc836cab171ecc2f7476f8bde17b429786308ddf22cc44783090ede1bbc49d5589808e031aac3c7ad032e0c3c1ea558592ba1c3a469c6d9106218540c5879d090e1f2c46985d691135264444558381c60462ac0c06304f553aea758644aaff1a7c13d557d8d16112aabdc68d049955e60ca85ecaaef1aa423755758402044a469c8d312f955cea2d86de922f21cc48b47fd92b61c42389c19f0f6617b2386c7130ffa1c32ab8c21b0c8955be10c956d90761082ab5c63f0a5e4fdaab4c0e105bd559e41e8420aacb010ca0655638eb21fbaab0c83d084251cea398644aa8b4bcc25d9120aa83028c066552b8972446aa92c1b9293619124aec8dd12b9547ea5c8086aa331914499895aaa0f1c0416f54f98d3e545aa7bd5392a4953ce342844aa9e3) (q (ReplayFast.packedGroup 6 0x10442098311062619643338415003e0b0c38a811d2e065ac412096772e1653b47118e111c2a0b1c2b8803b0672104c20a840f193a371c650570ba9da3802b3bc41108260c4c32c967729da0a8c70d570590e25bc2b80c89d04c55b2e1208415081e5c02b58c2fd2d6219ec33a8eab1c4659fc7e756b185fa104420997050cee5a0c7678e452cfe40b217ec2ff05fa19fc33e96ca85fb0bf4b5897192e165c0c17e96b11c025a1471a803d2e360904b8bc2831c295c4e00c80c8ad3f00fcb4f570d802a007c06356b18822104c1888de3802a007c06442fdae1600f4b81968504825c4c1b8828505fa39fcb5c8e8f1bc6156438b8249112e250cb8f42fd84825c4c142970b007a0cd4124889712865c5cb908567048200f40788285066a092444c885b2e1a225445888e7088e090414296b101e20904333872b2d92403c79f8f0f0a0a0b1c17e57218ae25ac438a971f8e8e1e1cb73571d8fda1ba2b8bc241007a0a1419a8249113221c4b428e350242156cb785713ae1600f4b8196852e265c5c71a8e012e365c66b5c8e44ae2f00f4b4297172e325c74b8d84811bdd5c76b5c84811bf55c66b8b803d2d0a104420997191f0a5c6cb418f8cae335a14b5c820910460a9c2d0858d2e315c6e1a0970f04915c662b38c01180616cc5645717890236ec085847d1cf15c5634086aeae27090414182810826103c1d28f18ae175c0cb4282ff04823f0c73380392e165c14b8782492e230a0c792570f8e2e157409088911132225c4828871128614a40a585b90e8d5c3602b817b00f95c2e1a096caa877157438b943aae131d1cb83c5b90a515c1617f96caae07104420995f8855b096c156888eae030b1c20c8c10adff092414182851e315b2620884152d91403e6fd810b201d5bf678196fb858e3c92b7cc411082a1b24b6453cb8d7e4f2ab7bc5d3091d5bd600f8318ade70914a2d86dcade305fc0a556ef9c225b147154fb385de1b726f1c3370682397a2c2c58502b535ee1be8c0c848309046bd8de31f655aa60eb80cc9f67104c20a88ad053e5aa47d956ed8cce0b0a7d9cfb308f63772b75c7870e8d5ba60c0807c9bc7104c20a88ad053e5aa424084751bc553d636094d529e95b9e209840f16115a962088413082a0af4b5282ba90ab230442a56e5975a0bac5da56e38cbe1b82b70c1db02ad5b7e363948cadbb1a243f3875aadb7239438c89430e8d5b6637086670eb95b5e394812d0afa2542b6ac0110036056ab69c32b1e955b462088413082a5b3e18983110cc25b3600d827ead9710442098fd52d063d2ab64c0a105855b1e04980b8ad8b104420a96af8da602b41614d7b8d0a5aba09acd7b1af204d459556c3802a114ab60c78707523d0ab5fc845112209226bdc5931af616c42dc8b2ead7b197c24e56bb802223eab57c2412d5e23eab5cc41108265a0ab5bc84b11dd2a8e33e832b04912a6e2dc85cb15352a7654e8a430b662a8ab5ac859048d5ace2ca8b42ad6310442098312ad5f104c20a80110d3e09fab56c4cd01e2146ab55c81d040615e42bf85eaad53104c20a96a78d5201bc13f56a58cbe006413f56a38d8e5202b50c685089d5a7e042969d8032031ab4dc891113222544758863128e123405c85010db9550e3429542ad330254b4bc89910c602f2b4ac4d3282d5a4e2ec9480ad230194237568f81361b04247568d812a02f2b45c7ed03ba0ffab44c68f2d113b5e0bd8ed6ad1315fc9e656858822104c77ac1370e6a0c62778c6c70dc13b7e34296789db7090c76cc85f01713b5e2078ad89d27104420a94009ca3104420a95989c1b1c6408f8dc7061222ec459887112be052c1ca87469b8f0dfc1be8b798296551c3a34b0b83ae0fe2120ced716f239447068edf1dea2c2c749824105460a9476d8dc7081e10640bd8afa9c1b2de47788b0b1d265974706881d0822205420794ed07f21a440ee87ee9c1b39445858e930482383476c82a31db538367068ed716163a4c120968501e60a946e3568799ee0bac653568596163a4c12082a52d0a3b6c728820d03f6371c088817b146d5a165858e9305460902b2ec411081e0fea76cc41108260c7c19c8ed89de310442078ef107f63bc45858e932cfe3834728841103f6080c2078edf03be06bc5b68ef58822104c77a4ef19ca22c2c74984110826597476f8ef11deb0cfc1928ed99dea3b64b41c72b06253bc65858e932cfe3834728965d1dbe06bc0fd820303be103c7788b6eacbb59fc20881fb0406103c3f6965c9de32c2c749967f03f6080c76f8ef103be2d52b3fc68d29d93bc62088ed587b630825bccb0b1d2601345bc95c31de12de676a967f1dea104c20895f91db2207440a840f0dae5a0c76f87f1064e1f0467d8b7919db0f6c67656839daa5a06208840f07f13b56b3f8413082257e476c8b0b1d26013440e8815082a103c9fe86570d1a0af47788ed52d02076c3f783faad031b5c77a881d0822205476f87f1064e1f041d98cecacff2c2c749967d809a0942771c09301792f4600f815a96172f4476c8b0b063a0cac76d8ef50f2e3b8a42fc85f11295996208840f2cca0232771cbd11db22c2c18e96711db52c2e5858241054e371c0178bd11db20a04771967d0f0e1e5c77a867d0e325984124567d961659c6209840f07513b8eb388ee32cf71524a7956719616090415384811b8d) (ReplayFast.packedGroup 6 0x9043178fd50e325c4415642af8822103c33e86791faa59cc7e742ab9e9609047338261068a3dc408f832900723e44155824b0c92192c33c8fcf2df23c0c1d996530616095445b88a7055d0aae7c88f4b1cce047c19480390a92104c20788911132225c4828871128605340a581b31f920aac7ea83a90cfa1c64b7542ab823e15242ba8fc30e463aea130c2412e2200e4194811f04820c0c130425b85960c1c12d82aa913f19f438c824906120c16459889084c30c1444882490c96191c184889f04c10c1644e88b31b8d0c0e74996fc8557388c17e8f4b1cce0ca420a82ab19463a4c78196fb04810ab601c867d06060922155ce670ad2158c7ea88d11f91096e18382cb05fa0ab4700856705fa385c1558e11023e0ca433f803d086609042088413082a33546738ca3060a095412488911136096a71fc4ad1c7d0aae08f83290ace09042088413082a335467382ab19450ab6156855f055a159c74188d10aca3a3a156ce93055a39547498efb065230a2181c411081e226444b887112860534aae8748855b0c0c1568e5b1ed20d0478a8241082a0b1c6514f019bf6403cb4f4303855a0c0a4c0c30906160d141da81b92b822602767c719023e226444b88711286052c2e6874686073afc7808241082210546238c1506060aae15582589d7f0cac1948e8e855b19fc01e82ad1d7e396c4688e830956111c474889b1d913afe04d8241082a3afc7678329023e3c0465182598cfe00f4219823104aa0964b5f4f01882630ea767c411081e59cc7b24ebf8cfe00f4256844711d2226c125832911a234aa156c2ad0cfe00f42198f551d7e39ca761c10b2d3d18be208840f2ce50ab63178e7f1d123d9433f803d0652092c21982ac9cff1fa474e462f8cfe00f47618e5b1d92224444c890511ce111c2618e8303ba1fac31785d10bb239fc446c12511193b2633f803d0826103c1258247063a0a0465e8e5e9d8719fc01e843311a234ac75fc32904960ab615688909a5719fc01e8413081e3d7c261844711d2226c1258247066a0a047a18cbd8f2e0e9a468c411081e07743f583fc911b1c8c295430785960bf41838f471f22398c710803d0cfe0ca408f83ef113221c4473888d1f5623444bc814d095a068c7cc80a3019a00fc2408dd891a3159c731488d807a19fc7a38e6306520fbc44884332df23c04156855b0ada15c47d18fa719ca3eb2414c7e70d121d8a156c24104621044209841519aa339c651830505590fbe120824905063c7a183c2cb05fa07ec10183071c2e077c19183ee8e430eccb778e11023e10cc2098415081e06cc1f183db1c721c7471f87e71a5632f4182825a8e3b12b435e86de84b709041188411082a096a36dc2410462104420a840f060a0f6c650825b84b6096444688450d76023c16143ef8822103c1f6cc2118460f6c5aa430785960bf44148e6705fa3d2c1918241082210541838f0307665bec64f4307823e00e41918241103a2054b6296f92d923ee47e786bb0cae199c79284370cf20a0c1258891112e226c45988c707da1edc3f883070f0e1e5c7b8817f068a0e621f6c241046210543b18fd50e321f04446830904b632a2183c039064636c433c824b1122225c44a890b116623444a383071e065b2432f86ae860f047c120840507661afc15782b306160fb41f783070db60b3c16680990e3a1c8441d81ad069a24f275ac00b06153a763448ef092970b1c72b4829882220a474e8e5b0646339c1d9894a9d3b19fc01e8411081e0cec6738cf107b6092c44c88711a1e17240a748299052159c72d48299052159c4a54e9787ba308a672c6892cdd252e7498e5490530c8c1d98411088a3392165c2fd1d5620a44a58ea11d3a0b2c75383271d9e392e209840f1c0f1e5c1d442cb8822252c75382fd1d3a381c7498e970766090420a96b1193d0b26120840505920b2c49e494b85fa3a747558e070822103c4a58b0b1c95252e7038eb52e16258c4a58ecf0e320cb475f494b929610442078e9307f63a5c3db87eb0fd23b0c76484c30cee5c6e35f86deae1700ec208840f10e2239cb858ecf07f61fac3f48ec31d925c662618978ae171044207891b2cef068c1fc4ebf8cf6104420787490f6e0ffc0ee8ec3285a1b9c76448299c0e20a474e8eb51d4e0c6c12083450826103c66884191d313ad6208840f0abe3b0c0ee83f8961f1044209840f199e33441ed8b6a90533a7412083451c0e104c4148e4b1d6a335474e88291c0e392c75a8b0f06e220542098823081e3afc3cd8b089d7f09041a2857d1d7e1c8c09283091176243475dc5b70a513ad6208840f06362c2c7534b0f84820d142098af690533a74703882904820d1474c817f082610542078b0f15de0bac51c48299d3a09041a2837104a6104c414810b1d323704154828902f62b0a6e3c2611a5f193c18448299d323aec74e8241068a104c4148ec909721c1c69748299d3a0c7c120834508261054b7c8e97058e327217ec2fd1b8e381cb4284110826103c18895f90626007c395967707f63afc7558e4b0ab620742088829102a103c1fc81dd27ee3b0c2c787ef2d463ad42e98c78acef1044333841505863a5c7678ebf1d56392c2ad82411d4e0cfcb3b96b1858e3a62b3bc411082a103c6518c9f1942163c1ee83db195218945b44dc78822104cb5c83130cb2371ca768e449b8f)))) (q (q (ReplayFast.packedGroup 6 0x5a6a71ac31707620efc71a4e458d3a11b271ac3bd211d385e70b814c9c43509ca284e178a5624144364e1188d641ba36dc675065a419c18b83b1077e418c11986da9c0f11b4837430b87620efc833832d0615380623790569bb35adc2924dc78b2a415a6dac6c91a5659241604d2b8fda5932675c33f035e50ba674c7a70bcd339e2e98d6c96d725fc5b5896099c31b243724cd981ee428a651c33b035e509c1254c9f8d8e12725b5c891112e24144a1970895f32ca42e58d6e93df1b4c24f498186065ab44a5c095096a02e2468c627032a18c245bc6270c6222c60ca85ee90fb0efc18b472187ea0c5a181c0950d7a0c0a377c31707620efc1de904a8db71afca6a83bc880b0ec41df83bd20c50fbe19f943b035e258c438942e877b1afca81430786ae09f2182c46f21b10c0e25a848c85f70d5c18a42c9921e21cc0a542afa9de5142156c17d12fd0aae3c1962e84c3195c32a84d308da096e00c849c84b300f412541ad812a1af425a940b0919069e01a802f207905d6092832306160c14125413d808e057406bc01f019902ce141824681331764a8d409785960bf412d854904c200f433f8097013202cc70b8e011c420ca408f824b1122226444a889b116621c44a3814d03661c8471c830b0aea1c8c71a40b381ae02cc19183291cc502ce06b867f007a15240598e6307de047c44c8871029a068c240847d1bb23b0c7cf40b381ae19fc01e85490482104c207824b113221c40598345027a047c0a68e07055904f61208411082a05d206bc67f007a396c7a3833b04962264438854904121044411840f01ae06cc7af85751eb61684090813d19d216dc0a5413d87c60f6c67d875519ea171c61940d78826103c17d8e071e8502ce20881fb0406104c207813c813319fc01e8549082207ec1018413081e0c1c05980991e8e3da41258899112e21c44a180d7027b2c3c6678cd103c618941ee8ce081af04f47a38549081e035c1f183db0e96171c67a40d79e8e396c2a4840f029e035c2e48cf481af104c20783dd01ad04f67a38e5b0a9210442078ce3034e04f40a785c919d504f672d8411027a2be20d3c413081e05340a583e901af0df4b60874a813319fc01e84330a9209042088405082a103c04c8e8f1f5a36d408f824b1122226444d887111ce053422381a3036606b40d38b0f069a0aac6718c9f04b2035c4438ceb126e140c41e86448557068c58783b30db63c3a04cc2410822105404c8e6302eb3a4c72a83b31296327a04cc7190cfe00f41208413081e047c04c83ef1122225c459894306121d1c1a2878707523db204cc11f0e3219fc01e8099049502ce183867f007a385c7008e211c8a047c12587190133224444c8897116621c44a1830b12360f8c3a4409784c2096c2a482cb05fa025c0ba80991c2e38040598e44813305d418383d70cfe00f42a48411081e0abc44c887111ce111c04c82ab0be207741fe87b70c3e0b241818e891d9e40b2181c89911ce111c12084b906060d1472f8ecf1f190c0e1208411082610542078ccf19a22dac64e8cdb19b2558416383bc859319fc157889712863da47a187890e950aae40e8411102a103c16487ef07fa068c0a6811f1ebe130c7b24099860e0abc44b8943113221c433f803d0822104c207809907f20fec0d187b7029a047c7b48f4316121e1c3a541758cfe00f42a48411081e05d415588d12ce60c0a155c67f007a1524157889911ce111c15588d11d060b242558e7f1ce50aae01e82af113221c4208840f05563d0cb3b82fb8a9205fc0a742af8cfe00f4b7f82408557047c01e854904822264438814d02960ab41a282aa855b068c240847d1ba63b0c7c042ab8826172466d41758a92090470b8e011c36047c194828504925c1444c40978596098433f803d04b6152417e80971c2e380408f8329016639141559425055d02ce38c8329023e0904b8b82ac812f0b2c130825b05fa025c31785910822103cb454099860e19fc01e8e5b1d1e1c64125889712861d243db86e6812f3a4c33f803d0866152412082310412208c17d8307012e396c72a8e891d1e1afc38c824b1122226444788e70d2a1a5c2238e6d097212b473c8e730146134c24d960d08d1025e17d83071d260f5c33f803d086615241208231080a1bbc08f887d1e1e36d4816824b1122226443888e7029a052c22381a3042a130c25c8f0100ae05d4422809701322224059487d8cfe00f4767824a8ddf0c1c33f803d0a9209041188f651ed22584b8788991eb6239c22384c3097212b47af8f571eaa1764a5184d308ea3d42183cebf1cb60d047b442fb8a92234417d830386063a241948f64860719fc01e8307088e23a444d83031d92396a183c2c906070ca469542fb8cfe00f42a482af113221c4473844705920aac08f8d2b1ec90b2674184c31d110abe2088413081e092414083fb0eaa0e9a155c5490822104c207814d03460bea130c25b0a920b2c17e82410822104c2078f4b1c46399c01c8329023e09841a2834d069e3dc415582af06063f3c125889910e205340d182c91faa0bee1fe875507510b2601c82fd1e96047c1948e231d263c0c125889910e205340a58215112a22c444b8943112222cc35f83d71b6209041188405082a103c38c830b0e9250b41da83b70f7626040dc8f25059227bc43e82830dde0bea181c11f0652) (ReplayFast.packedGroup 6 0x52c184906b02fe41a40bb8675129a41da0bbc65f0d76194c3a3825f0f0e587483040d9817a19f4a79805d065a08d438b854916d50176022805100ba03640bb81a502ee19f41a087170a92243c4b285290e8e16e44bf41a5913625820bbc051008a017406c81230cbe1aec38b86850052004421c907720e202540b2890f121221cc00788f719d641ac0bb90750fda1b0c3628dc11b8a197c2a481a50ba209740bf9069297a1aba12ec147034618b20d2c65f0d761244266846d08b641ba0bbc09509665bda0b2c549008a014400881a50a510366117823320ee1b24831405d8246199c32f804500a200a400a80110a4619d41f7805d01b208bc838906320ce41ac25a83bf063250ac0d28a1081b319d435d87170872059406c888e82cb0174014867507de199c0228051002a22444b0906320ce21f483540d98052048c32f87170a920114028801108722414294859308de0364422846120de0d042db82ae81b3025422e90d280bb00a433a83ef0d761c5c2a484390466036402e888e81b3024c11980290cea199c35d87170a9201140288015002222444b080d920cd017604982331216540c02e82b08247199c35d87170a920114028804f0052005400886c70da61c6c091904720ee418c09086750466024c06cc6b90ba9017621c8905108a14ac294816501b20974230946d11960172091c71b05fe004400a8029009e014402286850a9205dc36986c70d761c5c21c822f0cfa1c7c12581210246224444b8dbd1b724174825890b111e250ca0e94cb2a061d243a386f50f3e20bc3b4893f11960eea38dc045009e1c6c38f81250242413a38fc5490cfa004400a8029009e0144022868502ee1c5c36386d30496225c4a187470e9220bc11786bb0872224444789050cbe14ac29486370b261e74237871f0eda1654845476d8eda08bc04994cb108a103437a816501b20974230885110151c7e84690d701261184422471b80220054014804f00a20114342854902ee1b4c363865f0d761c5c21c904720ee418c83381210cea08cc04986b905620b140d28529121e212c45e800f0ca60c2412e834304fe41820d2c5930b2a069235cc65f0d7610e445488a7121a213449c85290b2611840d2417782ee0c16182832b065a411a182d04f0682419a0bbc6d30d8e199c32f871708720c5c18a83b1082205dc823907720c6048419c823301260ef483488a906ae243442690610a52016c2c981a588de41ba0bbc6d30d9e1b2c363865f068219f419b8dbf20ba412c82883bd1216224412382811cc502f6a7985490d0a0114028804f0052005482f90791bfe37ec090830521ca19e465190c9017a2244a28824706520cd414090b10d72430205ec0450052013c82f812100a241e4a798549060a439433c8ca3219202f486d80150026242c4828177065242c40d2849f0ba214ac38a8e34834b199c3698317211e0ec41de4177920a242c0228029009e417c090805120f253cc2a4830521ca19e465180bd21b608bc6fc8dfd002610e471082af035606940d881770e36127c369908f01260ef4a65884501b207cc44388cd123a1c7c4b8852a8e3715242e885b70a4d0c1602280bd21b6014483c804f20be0484a7985490d0a00a400a80130a461b1c24f85d1060a242c482852b111a194432587152162328c8648db5211e1756a8183b1062d0c16a798013008a02f486d86c7093e17440289079045e013c82f81211bf637fc2a486850052005421c852311220c14194833b066a42c486490c11b6a222c84786490c96024c295890f1156003ca81871b07620c4435c83a10d5d0c1643686c70a9205340d781b121925c7487140bd808a013c82f81211bf637fc028907929e6152434280290022175487280bd19b2438c182886d029a052c0d7817f219225348604e63a97a1ad2182c095045e048421c8905108a1c6c731864b0609398e0908cd921c637ec6ff8ca30496432444c87ed10e2052c0bf80ef2181336604a8121036212cc2e9814d10da23ac482848f0ca214aa38fc71f0e460eea05ec0450baa43940289079009e417c6fd8dff0d0a0cec19a90c9218202f425990e3129b1fb4077c6e10cbe1b1436194bd2e2902f6009804500a241e4027905f065242c419d90c9066a43042ea90e5012a08bc09094f30a921a140148015002202f444586490c962534077885c929b004400a8029008a1a14a79804f20be014483c85d521ca004c19490b1067643241178335218202f4445864b0c9202540908549087202e44a688fd11f2003c425871b060b14a42c98595060925360788095091a133428d8cd921bd03be21c88eb120a211424685290e3613342ca846d21b102f604a8dfb1bfe224444c890b11d6218c05e80b9034606c407890e30fda34ac84786c12a0625cc246848f07620b1426685d106220ff40d080ef06b21094108488b866a430419d888a8bab0114027905f0242014483c94f30a921a1401480150cf2328c2ea8e63129a5142731c4b511223954475898121bd253633c812119460cd4860888b865242c48648dfb1bfe091c14086b88e371a7c34e908900b6436235cc6b30d72198434c8317078652f22eac4b50d7a19e404a822f1bf237f421c885d10ca218c475894d11320c0c24786dd0dbe091c2e985d510621bc4a7e82810d6625d434a893b0e36222a72ac0950d7a)) (q (ReplayFast.packedGroup 6 0x400c4868f12a11f0d041968e9e973f18fc31e860d0bf235da5c7c63f0c7a2e3c5cf85f517414236394854681ff0bd407f508b8e561d72833c039284e0922831c3350491417682e8e9f06763d2282ec329064a3aa25fec22f12c253244b944f789ee2ff2710c63f0c82388282cc3f50fe5415e34793cca0970044229500fa84a3c027e4c6410a313f0627c8d1a9f57092444c88711f3304842a896f09f1b15743a34f65981213e45ff4f55aaca0922685cd0f0b66342a7a8c75508053c0601c814a9d9f07643144ec98cce19643744ec381420afa75fcebf063a0cbc7a44ebf9ede0c8c7a24ce78aa612ac67345d59d7e17545824ebf8b62172c5804ebb8d16507a22fc57508bd1d0e3df874282bb007c0ae4e89803e055273ec5171cf93a0eb188bc09cff04ac0aa4e798a2e3f02349c6932a3939ce3f6862c9cdb145c7f648d983b618f42c188d89c6b1b24160445d8aee1172710ce952a7e3aca708c63f0c825aec2354e078fd61d8a14dc0410536380603180889bf718fc3208ef72a7e3fa26fcc63f0c7a194a6e3c04f087536ee777953f1fc536e622f854d202936d63958d7d82560c5a675c5d31aee35fc66cc5b316592dc63f4964c96d7068c0aa4b4d9dc6574c4bc4b478fce18b2559c717101650ba54ec10b0a312a6e0888518942310bc1d7448f895a1af4484884b11ee2394247800312f125fe35e84b10ba612224b8c6592d85253631f8641061524fe32a96e2927334045b885f919fd2476257844684b3111cac78258921b18f432080ad0da6128246cc7eb0c55232e3958316828f00cc09084390ab6051c4c248bd8b5e2c1245ac0511169229e4a18742911b1a44a76488b877e0fea443c63f0c7a116a43ec3bf07f1214601e9659088d213e26284469017551c3a440d981b2202c5a2860f168d202e2fc860316991e76a448b1a8edb18fc31e8d770bee35f23b4d4e10c89051ea7481468e3f507c088471b8dde108a37ac83b08391bbea6f88d88db71b2437383f305811ae616382628ca704b42a345d58b72345222ec63f0c7a1172230c12b29fd117e394951488bb04b42a0445b888252b222cc3410491114634695aa880b18f432083ef8d8e1262185c06508d5097e3d9819f07a508d6ad295b082cb01bcabb40d9956658b455a40bd8af2114202ec1f52ae9003602e804500a2013c82380bd29e6003406c833920d20cfc8358305024237046e287170a921a1400a80130a46162c0b29071093a127c2e885e10c42177c30f852b121e22ac11a84050dd241da11ac31107fa0d6c1ac8425084e0844271882a82cb0114028804f208e036419c9069067e41ac18281210e2e1a140148015002210e404a8165121e242442588bd11ee5c7483b86750d7a0c0c11a823104664184831835706160c4211ac4cd001e0fbc329416580a20114027904701b20cfc83581210e2e1a1400a843902ca198434a86db2e3a41da06cc051008a013c82381210e2e15240098011046a41dc06c890d109e14ac29485d10b26127c83883030b2a133470840d980a2011411a90770cea013c82381210e2e152401489630e8e097c06c43ef8d2a117c703425f921e21cc2e6814a846b0144022804f208e048438b85490d0a00a4009823520e2127c2e8852b121e21cca1781b120ea187c370425d95362a7211ac051008a013c82381210e2e15240148cd920ea08d48358ceb10da241406c42358d0a5c7206cc52902ca165434e906e80bb017405e94f3046a036212bc871121a5c1c0a542358cfa15241a0822f0e2e2daa0d2c05b04c5036602e80bd0cfa1c5ca798549008a014402780290022036418281a50495036605e867d0e2e53cc2a48045009e00a406c9051066e092c44b89430f121d1a06cc04f008a017405e867d0e2e53cc2a48029002a004406c8247034b224448285290b261654773905681b30a040d2830701b10696330831506ae036606c904880bb02f4022804f005200440928121209e0174448867d04960cdc82882470502413414190490d3e0c1a02ec013009e01140068121024a413c05e867d045e1c5ca798015002210e448588eb120a017419e9053034a41743778661046a127c82c86bd0606223c266846d08b2415a11ac7170a92011402780110ba214942c9846f1b8d0696090804f008a02f4a79800d00ba0cf4829852302ee1fb42c541778d0a1ba202ec015009e0114342871702420494827890b0cfa00a412588971286152433e87470f0e1d243db86e920ba0174091c6610d5d0176a0e86ef20a5003605e871729e61524342804500a2013c0148015002210e435d865f0cce048c02e800d024a048482790471b7636fc82c867d02ee224444b890b11d6223c4a181a50e921d1c3db87870f12414435a829d20921a5c82b846d099a0c0c077905c834b0cf418b905307620efca81904a82ef19f4333824b066e0c5482883572092091c06cc28320990176a7980bd0246199c35d87170a920114028804f00520054008843900ba411c82c822f0cfa025406c889104960c1419e8337062e0c54829905107620efc1ab904b2092540c12394f51152095c42640d98cbe1aec21c8905111e2114294859308c2380202ed4f3017a048c32f87170a921a140228051005210e402e8235065a03646e28dc120e202540b28cd9121e212c482907510e622f4007895f19d6) (q (ReplayFast.packedGroup 6 0x534ea6982ef05da2962a69cc1105ee294292bc1dd0195326e17b8a6a8f7b04c42a340bb90221ef405d842b10321a1c64d8c5b24ae106434187f12d5a490a92bc8110856316c40c86830fe2326492b8bc30d5a5bec64b5257a46a20442158c5b103e0e4c3cd8c969937204405d842b0cae206464d86830d0a1fc492b8c5f05da106460e92370e0231bc26384ad21f6523491d52578d061b643e0925724854996611838f15b1326e40880bb0856206491a86830fe2499443f8c5f0d5a326a932c683249e48d4408842b24ca1ab4a6986d92c42596e1ca8adaa4cb20442159716a4af10646274c9b99360e2461a40bb8d0602ea5afc14316bd480e26a9416a213218c4a54a4585ea291287ec4c72e1d1eee32b8655104e5b8c08889af01c21c0a315c5490c5502ee40c88110fe21a1c3dd90fd017632643e091088177206440887f10d0e1eec87e870701760e8c217822d2e0e1f049369405054e41e428f84d908ee498a05dc81910221fc434387bb21fa480c3e082a718be0bb460e82f714d602ec923c7010a2d02fe05f92570962494a05fc4ad0986499205dc0e1023208a45b383e51869000e05f80030175480e87e9109854e41e42409404a1fb2044b588819102221fc3e090fd085e55240fa822d0196022c884907901e6291cb2d828b07a65a6c90150fd90225c5c43f47bb8d0e206440887f10f76493a835c0651c891eee34292450f760a9c240906a8f7720443dd8c9910ff2f1cac082f329a2317a3ddc6850f76195c9238c6a8f771eec40887072e2e10bcaa4822d019643f4045906b01e629145238a5314ca21fc1458a572d1647e2b8bc6d92e1d5c26b848a5905e6291ab88c5cb14c95c3e62782f3176d5c2e2e48abcae130bd417b8bb4ae0f326c57585cb19295c162638c6eace72f1c36c8bb6ab032f1c17a8a6aa9a71e2462e47bdae0a1a0c3de8687248249cc1998419102210ac61147bd8f7a1a1c1539231a0ee1a142409258a41b038416d47bd903220443f897050d0e49ccb5897050f7a0bcc5e383e7175d1ef634292592e0a2044376920d240248c4217822d0f7a0a2ca8e90768f7b2f1c5e08a470f7a1f0ca69851528ab58144985231976a0ba41458c1120ee1c0423a945524c1483640c88112d364834ac0842f03ea0f4cb399230ab032ed42409580ae0b1a1c92656ffadfe5c141c48387169d5c166198395160d5bfe6b18cf7071e2c92b7ec2eb18315bee618873f07124d6a626d6fb07ce0f6462656fb98860f8462f514198ba30cc1c38ae8a27f4504256913eadef03841148118a207440c92984b521fd440e26384ad22055bce25c84c121fd5bc692a84c72209491e92284c7095a12e487e92472d864922b77c4af22895bae05080c8adc707d41008110a77b4ecc9de84af22cd5b86085803f019148c6aa38bb3076648c2b64c22903bd5b0e26a948cad830194236568b8cb2195c40c969b2d160f4c1ab813306295afeb5d9260ad6358fcb588c98ad771364a2a569b8cae1954b4d55818cae1954408907700c6560418382d52d1648c4906963f2ce60ecc1798c42ad6f08a408856b585e2316ab58cc3107ce0fac62d93f316c958fe64c8c4b2c7e0f74aa48c5aad5b1f0464c569b85aa09ec00c82bead1720641e783d105aa02a415f5673885e5524b1f82f5045a596e5228a5707c629aab1fcb652c7e3262aa3c6590caa0d5c183801b0631532e01794caa95b144ca5654ff8cf25bca0bac72302e90abe01a82ae9cab129c72a54f5886e53d2706c3391c191d0e33a8742a8770cfca1d489f8656227a651c03519454fee28693fa90ff0f8443f544dacb65132869d6731319368e34c95468b5716ac6d140fd844a03f212cc67f04b1418e2fc90d2923b00d4123484f8072418a38ec0371239175e01b884e899f19dc38e40db81b6133a0c6c18d0bad33962ba8ce482db05b4a7f40bd8d1e02f20d3c03d034d1dc61f18770ab3b086cace4985886626124b9c23312e52586117896091bf20f446f566d8afa59b29fbc63d27ed59de0fa8201022d59ce17389c6acdf276417289c6acb3012caa04ab38aba2acab1cc0930d7e0ac2b17c5d9093d58b6ac882baac3b0134b7055f78f0657daaf2c6990d3620aaad8c6212b610d4e3b58352aba71a1c15455c18142027416f55b18a5e5692a71c8390db2538cb0055a5832a17aaabbc335067241e2abac1ff03ee0782aa3c6c30d0219c2a8ec2a701155456350846c9b0b209c40f863f02de168c54ac06904212a4e54985110a1e140c54a4a939b0a2a842828a929b0b144c2838d84a9ff09b41b654ef8452037c1085067823e419aa70d4e106520d049a654e1a3ce0cac8d554dfa9be0cac19491daa9bf469c1a0933e97af15c41968bd6a9ab0a94a5754cb850e5ad403e53ef84820a1c1418dc8a70f1cbc18b49af8c82038c10849ad935a26bc33853818f0e58dcb1c537f924224225c1cb83098612b49c34b83a70212c49bf4b1f97064fbc678813f163d4fbe0a2814115f52e0e5578b6f02862e0a6d1d3ef16964fbc2d68da2a9931b4c0568623093d52b637886eea85f478c93483412789509e37c8670a84b2064a0740fd85de034c28a80fd29a5101e41e840684b300f412c541d81420b02a05c81110321fba9e6c63d2bc9436e2fa94d2a1b308ac21650d38316432610d81b8956700e41a08ab29e27) (ReplayFast.packedGroup 6 0x56741cf892f14aa21e40b18182ae471a0cb8582f505220a0cba396b510225524115948927e62ef43808a5d14ca13f4b9185cb2be55c8e5298a5704561c0432c8655104e20941cf970914aa34a4a8fc1c12a3e0c041ae907c836f085c307959d293624bc49680f310f252640db54e3a9c62edab85d70b17815c2632c839f0626147ca70445588aa168aa3ac3412e110d7640c88251022207c1ae9474ac6758cc844549b8c1e5674a4d81bcae230bd4ba397112be55c262b88258948b29145a84bbd977a2f0c53382e718315ad6b848bc32d6a299aa53d53f294e0b6ab90c46d01d20b6a6d3c5b31b4d5afe6848a8109fe346ab58c1970ec9531e0ee8402950f2a1ca638a3706f228e2a63c383071e29d2543ca8718660ddc5214d399a7230cc66e8383160d34e669c838f06f22c6269ccd3906ee2d3a5fac06b04f92fa634194c6959f2b3c5fa837d17d1418614a828920c158de32b865529b65c8408b53bb865a45aa931d3bb2c6e2d228bbd26322ee0cb491452678146032292cd259220e12bc933569d807e5dba87fc0e1084a380487f526f833e0f5205fc0bf24ce4964255926ead3701bc13d4d4d9a9a13e46ae435d80d60d72b19c819104a204440f941b28e958860729738a0f30c1483c560584025d2c16d551d833e065420054f58b9258caa02c5cb18654e069c08d9ca0df172c64b493580260064044487d80c601841b740bb81761cee57385c9192105a6008969c81771a1c05d86731022207c39d868310fa05a4a44971f03ee07e404586ad053e50e41b6893520de5ac4b02870105b656449e9851f077e49b4190922ca0df490492190fb0e0e48f428f84d5099a1c0491d968b2d361cfc0d641698cb2207ca7a86ad053e5d5cb95906f1636575c1b68369077e05a418b487d8d0e1cec3428811280a5c7c43e86ad05525474b5887010a3e5882b58d68b2d360e3cbb456218e0209a49e997672a2a5d82a8ed2410e0e5d3a43ec8112e3e5d1c5de870127a6147c43e9072a80b1a1c39d951d0d5a0aa4a02975eaa3b1ceca7ac6831022207ca63c79b0d6d53165d782f31845519e1c38bb4a80b5cac584826720df5d8c1c7975c9b0b57dc643cc872eca172c2dc8c82990f2ba464985b3190d2ef65de82e905ea294239dc73b0d0e02ec3428d85054e5afc83793ffa4c249ae56882e91579498693082e90b92305a930c5c9178148c65d782e9181541be15386b72a3a20644088825073e5134212870101c241ac87f801300825644b2083f320de5cfc838813f2e6d41c65ad86d916cd41be8bb847522e9361634280bb0e76109434386570caa361414e9071241649843dd920b020a1a1432b8827104a1c04906941d078a0844837806d2a29482e32b86552e4541c634286570caa48c4838920b24c31c0c26c906ea4bb171c532520ba4625bec838c7070d0a5daa6c2c685084a195c32a86b7073e482c3dd92310e0e41bcbb593f509b20414381951508d200648388d84a4a70044bb7520b8d0a195c32a974720de48c443e93f50e0e41cc26c87032a2a11a400c80e91b0a56441e282daa3f7171c6365101a7fe098a87fc089104e209400c9071297143f61639466a0e35db4906435d86ba09f25deca4705de2eb243ec0772e611cee34280bb0d0e5ac432b86730caa2ef415386ad053a43f4880887d0e065d7426a84d92ea602fc92e9071280a494c8fd84b504621a5c87f8ec303ba482c1fc82c70762302c39d94f4a0e311dc256907090fb0a7435682a70d0a207c380887d2c420044722906ea2031c1cbb550fd853a1ab415386570caa207ca63907708ee11fc930926b09b2391438180112e692ef634296b12e5e1c04bb896bf0e0e41aca62810b2ee62ef488090fd24a15dceafb83a4a98b531492fc47524bd5afeb5f94c6aee35cbc342865524621c1cbb597712eea41bebb9906d08ea41babb9c47b2ee55dd690680e10e02207c722801900da56441df836f07495dc6b978701103e506cbb885a3177a41bcbb9c48124a1558eab18bbaaee31364037846caedf027c0e280ccaedb0f14ac856b1ae121ab4b9985cd2d615dae839848129895da651a82ef15a15d9e9e9851f24d55d3e91b9069247a5d3c28f57658b6a2b82bb1cad905da2b4292ed251095a4972bb0d073298a11dc92f57578d0a490491b8707247a5d5cbafc685246e1204834575dae9a3172badc4d92eb301bc7225757ad765d5623a9238aea7313cba8c2ed18255d3e26c847724715d361768c1a977b2ef41798c5108ae31525decbbd17715afe23e84752d7e49aaba5c3c501525642ba4c3c505812ef622b8bbcae5b5cb464b5747946a0bd455e5745957a0bcc56c574398720bcc5d85741904e209418a8313078204bc108573f986a1b64612573d83b60232b9dc5cb182d5ce605082daae6f2b6c36c8aeaae6b588443e573395b20bdc51a573180f6291aaf9d5f314d15cbeb9782ed05e62eb2b97cbb505d23042b96cc910b962b9ab95cc3318460e54569560598662b4c1c18c1e92df58144b7572982fa2b4ab93ca5305ee308a3ddc7bb2e4b081c0885723a9260464b90c0e30e055c7e1169488ae3b31741798bc4adf71c0428e56b198ba5ab617b8a68ad3757d4534568b98160bbc529487da41a038408883a903ee08a443e836eac43196c32b8825241a0384a0e80a1019a0744b0d93f90751))))) (q (q (q (ReplayFast.packedGroup 6 0x8b421783f3283a0fdcb8f865506aa48341ae9547013e5dbc00a804b008e06840db8683037308fc182905f065242c20dbc1a90eb2187c2c841a9985e2b4c2df8c28830706f4174816701760a4414180f90caa1bb40c181a916a6307460b8c1310621b64b00850928a906a6408822d085e0f5cb8f80b10cae195440c86ed0e0252340db8355241613c41a88c35192a31bc41c821b0c1a1914496949920c606e40dd8c8f030a05141a085ef035231fc2ba963286ab2044116842f2e3e00fc066976f01420d74aaa43518cae1c04a46865510320d44318862d2a3a17bc1ae85770aea421c824908906825cfa1a8c657291a0f5c0d4835118d231cc4698c8a86a302c4307821b21c2526c341973f06820d420dbcb6316ce41c45ae8b5b107213f4305870912b624cc3228221154d06a6a8e85ec83072044116842f07ae4fcc06081c503ba075c0c19231181e307460b84d11825060e11688112e3e03841ae964082cf0d5405d81bd051e03e40d48c5b19220b94113883d18321c0463a816710f20f5c3e6841e82cf316c1728c190e0231d4141828f1932059c1eb88df11b624cc3e580e10cb6195441388250452030406181c503ba08440c18c6b17ea182c94841a985220a0c14780b105e65cbc62c87011072314427e81b707ae06a43e68b5904365c3c306864508aa24b4a4c9063037621d462b47cd81c2196c32a8827104a08a406080c3038a0fd410881830f9906a632d8c5f0352100a0dbc2f32e5e1c0462884fd10720a0c147865b0dda219c62f81a9036e2d6222ad371021642f21aac0bb037a0a3c07c835510ee316c64882e5044e20f460c870118ea21e41eb8455083f107c5b288db12661fec40c88110be218243f7875918f921e640c88110fe21d643a98c7d0b7a325a43bc0b10cae2064179972f18b21c0441c8c5109fa219c1eb845516b2086cb87948d0c1a1914496949903764324831818518ae17b443ac61f298a05146294867903220443f887590ea6314c2de971c86ab02ec0de8283051e03e41aa8c5b192232641728227107a30643808c7502ce0f5c20f88db126611543e5cb650f9656720b3c2e518321c0463a883d044e326432d816716ca0fa4307841f11b624cc3fdc6450f9713d4635416785ca30643808c7501c220f41138c99104a204411480c10186060c6358c3f09ea182c322892f126e230446e816711be3214b1f86eb2c350d56141828f0cb60bcc62c8c5f03522d64376972f0e02314427e8839036f56744988957036d0d46871810b278906a6b97870118a213f441c80e10dda207c11480c10186060cb8797430db2182c384895512b62304499890302ce191462a81ed0dd606a20dec0f9017620445e181bd2e3e5cbc3808bb9176a20ec0588bc1044e0d543e58b510ff60d4449689372932237443383d70376237c19a94c490cf2ed440c88110fe253143ac83e5177605140dd47cbae5e038432d8655104e209411480c10186060c3e581c507ea08443e6cbf52b211f2e40c88110fe21d4cb8e85cb2e890d565e08bc72e5e1c045dc84fd176a089c41d86ed2e1e1b6430581eba8aa19120dec355178106ee0dd81eb03790d5607c80b106aa02ec5e187cb16a22044116842f07ae20e410d87cd07e62ecc0c487fb2192526449686450a122eda3fdc819102217c430495628f9b02c45a88baf102208b421783d7082e2f0c07886590cae19cc32a8401178e183c3e687031d86038c3fd8bc50e7e538a3fdcbc70c1e086c41c8baf102210bc1eb8819073e5d0455e83d5027e0614a8e81bb29362efc441870712fa57fa3e6c21b058a1c0417c8bb9115e13f4449949b0072091a3e5c811045a10bc1eb93f329b207740eb8bb3178e2ebc5db8bc109a31b64418879f0a12182ca7587cb23de07ac4ba832928fd0d561b88bc301f22ed4b97883b0e022ee41aa83d708aa100c5a88219083e236c4998bc106a313f432283510c121d645dd445581c2196c22a435586aa2f0c5da883b2e5e0dc405880f90176196c40c881109a22d4410c83e5083e236c46b8883129e5c3c3e6887f0fe21fd43ac85f12bbe2eea3e6c6d90c2a1f341a081bc89a3038422ac2290182030c0c183a486ab53145e1435189fa1914ace85f128162f1a0dbd7170e11060e413882527f2586c1089591031e09c401340f981760d44b85829105060a3c5de87012d6a1964408881f14ce31d431d80d5030610aca4483d7192207dc11584ff15ce2d94618813f036e03e464c8c3f07e60dac6be851f236d060e1a8970b05220a0c147887716ca30c4b5a8a67177a1c0463a8c9101aa18ec0c141a988aa13420c1c4ff15ce04fc07c8c3f073e41ba07cc2170816058c0c1887510f621e445f885310ce24bc1aa80f90ff606a43224877977a0a4414196b5102255249f98c3115ce324443b85bf18fa1d5c8374877992241bc533870118ea324427f8c4b0456196432a8827104a0e7cb848c3f0626547a1a8d70b177a1c04b5a8811103e5c8c1a8971110ee1e6a1a8c35110ef5d1c17a8a652e2216fc3ab8a5e86a30bd41418a53148a0a4414797472e560d4452a839f0b9a57ca1a8c3d7042a04fc0b1818310ea21dc45f894f06a2059c1aa832b060229844008a5707e65604a7e85f10c06184c5318a5f0a5e5922b95ca452e8e085417a8a53027e297440c88110fe22994b88958109fa) (ReplayFast.packedGroup 6 0x2a46b4382f705de328253bca8105da29da538ca7115220bdca7a4a7194e22a82548cd5d05d63322539ca9114e6358c1758ccc94e729cc65d4a9195222a92a7ac2ef197129c653882ed151d2a465398a90998f331466585b3198d33162e585b9198951ce09685869a97206440f8d4aa64b1a24370487b904e2094097887a9b5f066cb584da79b4e17342e389b09b4f28ac2e489b69b174d34191926c9a9b4924992832b2719350e0468138969f35345a78d4328e653d25a7cd4d1b5e369c5a74d4d9a9a350ca7a85b116420bb45784d438b9616e46a14d4d9b5e2d3c2d98d4c974b2e946c544718d4211c2b77c4af23a95b963958314ad8f038c274453d8a7a1cda5d2c60d0bea2e92b5dc2270436088455756418d0648c2b1fc685246158ee3508468abe707dcb924b4fabe62d3a038c01d0032004413693f900e158de1929320ac6b4d6c8d7832d263157ce59382ed15e953d65a48b2305da2bca63fcc7f165d4e066439299a19e58ea5c0c3d907ca0f9c5c04d5983ee4a6210acb23042a2e122d5c5ab29ea4e026a6ccc705da35626a1d5f3198921fe6a6887f09fa14246a156338d0248c2958c6150c0635fa945d28b058e4ac2aa3c827103220944089546ac131b2c24e560181c6145a6d7cdaf1abe0bb466555f39b420bb46ab55e1904e2094a3fc09f013a084246bc827104a0b5416b88d6a88f209c412947f031a511aaefc13307820c42ae6c06908d9560636682beaac702a41085547aa2609faa8fcab5028a2c12a7ec1f52b99538e10083d4a4c307dc93054e182c20dbaa6fc5c51add531630585f719fd526e1c18c9ca8ff1b3415e4cb589fa32d2a39c5b11681515611d8239047a5822a26c5c9134531de2e185b718ed1fee3fd873aa107420c14891fca84f1a643594c199832296a9ffc239046e0aa29f9c25f0c514f961638c129dab19843338702890f309c2438c2c98e331c4631848718f12d5e5ab8ed516a92d5e1f283d916ad4e5e3ae93d6a537066c15f5299840e0462930c207022d2ee65dc8a34919b23341dd51778a6216824f2c1f5085d1fee4f287fb22ee5d8a4b7c8370e7e1b644b7878aa2ef27948bb87fb2532591493547fb93ca49842e487faa4c3279494c91772c8a498294cc04524614a4636186e2a50f08e411e8368a4cb1b34761525da8fa50aa918c6990d5d2d4e1768b52a41730541768c52a3d7308c1768c0aa2ff1b0c372517793ca5da42e48a44a1ff1bf4a1350e395be16a457050e1a7125bbc9c150d7a3d615348ea50d587d62d624f2c6fb0dfe1c04022881f21ae279457285b70b86320c86a8c7aa1af1bec37f8701008a207c2e485bb0b5e2b844d18adf21ab14c42d0859d02de11b2867c441087a1672864c23d08821cd433850898b6e320a843c39d2bc2259e1338966934726844d1867093d727a44f5867093cb278c4f28670a0f300fc0444c7398b631cc57250718b9231ea837c23b047248325afcb5f15a62b7c0a28aa6990b32148378ae90b7e324a837c5c50b7a2b92642cc8515bd418e3948760a09316fc5dd4d9d8fd61d7a6cbc5310b3924063058c4e91bf089c1f288de831b029415f40db831a240406d4d4b8bde07fc2d24c858b9217346ce4b69828605045b44c7f8b9a361a63ac5c715e931ce2dd8ade98b717242e18c7a98a3314463984f318d131462818c5098af49941ca838915a5314627c8c609897188cabc4c19989e0bac6094bb995a20bac56c42e785ce2ee452c82e514a12ee652382e7adca0bc41738c10973b05c41b74b7797722e745bb4bb9827e05046884b9d82862e725afcbb916be2d525dcc13f028230a25aec51d14cd2216442864494cf53849369179065a48b2530c1b920f1291653282ef182d0116340804492fb08a44d7496b82c60d4a46fc60d11bd255641e88dfa8e6237a49bc94f12d524bea6f91769207534c53396fd18b506f60de972f18b60b9460c48dd95b22b441768ae691af581410848d38b66365a460d6212c820332457c03d088d220ea0a817290ff13ec6a5487b82660842022c65d008a1ab44334879870e0df460f48778b9a317243ad3e5227644c4256913490cf58d42e385c915d1217e13383a88ff731643e6c2ed182d1f2e2e38c588f7711d486a44d18d2e118a22ac4ad12f1107e0cf81970a890d7660b85c915a10d560b8836c85f3226c12341a5807a09220c1d7011121059e00d808481f34974177973b15a102ee34b81a4808b02ec07c816706a21cec022870127fd011617c8283045a58dc3dd96bb020e2044217971f0cae195440c88250e0643fc009804503060d54a26839f15d216d4afb8ae086ab2b6cac883f315d61b6494c84752535060e32b822d0f762044217971f0caa1c0c87f80132c6e12740228041020e060c408842f0cb22064412944d2e825904ac883f30d060d541ae83f7a2fe0cac8c1435d827e0ca4838928686ab5cfc6129299222212bc94e42f9845a1eec5e1867305f2498455e42f9902208b4217971f082e03c416290ff05f200a44578893048d0d4639d970b05e65d142e48c58860b145c08a41bdae5e2f0a0ddc0352d8e217c12341b7836e435c23a90ce836f120423d939683070e7c35b41678e7620440b380f9045a10bc1eb80bb037a0a4405882e903060fdc1f981b716a6305c6098c0f1072086c284860d031254920dbc6571022)) (q (ReplayFast.packedGroup 6 0x18dc31a88992fa22494be78fcaafa31a1c23e8ead00720d043408fd10ad2120c6ef86571122226444a88eb10c6251c2448fbb2d263894be896630b9a1e241578f7300160a9c05c80f101155f4623e86811fa219cc32886dd0e0e3c9aa78c6370c72156438b94f112f15f3e3df8616a9e353c429257cdacfe3b42be5c09d0146503a244c63b0c6e1af424457c985020222be3c09509155f16be2847d1fad5f1676f84831bf95f0e0d886188a4f18dc31c81210a4d5f0624597bf91d6247abdec12d004d5eee0328088af731a2c227554183ae5502bdbc04703b25502391c72306115ed6420842aaf67154c12c40b38cfe02cabd8c8390c8925561138954af5f1d343a990feaf5b104c3bc882a93df02b44f757ab8b3226ba9e7d3cf04fd45d68ba834106564692bd4c5cd15a55e9e3bf85a2af435e845305607878e581a8bad175065a489abd2c65f0cae1ad2bd1c72f0625426623a9098af4311ec4975107a206441ab31c67d2cc547568f791d50956477abcfc7310e5a20aabcecc9f282e5e6e07282deaf3315ccabe579785460562bcac69f04f95e4e393872510555e463cb8d9c8d231a443b154238f520f523bac7750ee619c24a5c94b28460c0abc7c8432e3d5e3641f87eea7774eec902578b84525b24bc4c7ed03c15e1e010849eaf0b010404457838b3201b423757818eee168a48dc67b12361c644054b4d898e2d32bbfd3150abe4bda250c6c709415df6352882aaef757943574a91aef21ada536ca9114d958ee0b282e10e0258eaba1d657004e54f403182e0ad7f08e41714a7bad7e144c27d8a7aa95b088cba1508d8b2242342c44421844620eca568420926f24dc3e35727ae4e30c2bb4d76909cd14fe394853eaef30aa4bbbc69f0d5d5dd652f8c5305ee31f2bb9cc5318520f6462357718cc25732871d0e325e64c542b8919aaedb15b49784087810e017c03284ecaed7294c61882f5175d5da62378069281d3a5e6108e9718695d9e0328086aecb4bcc987855b23351136027844caec71b3c24c55858d8a1b8a92ec6250fed216692e943c883b1ab43559496829f20ecac2841c829303cc42c807c800b053c0028148aec31a743594e638d02197c3628e62ae5f0a44baf47699072086c3b454838242047c9984d61836206d48c74d5b887a520a65ac39106f62c5a63bc2e919692e165c28d610c06356a5e7cc77179d2ace33e8ab2a87719d4a1d53fb85de4feab43c1d92e5d45de36b968692d71dec8bb4383870625aa6cbc77b1b2d5d7e33c891c98971e9c62543558f060d52b4dc6a92d355b0e36596c28f430fd43d042578242095a077c68101dd21ae286886aaebb0e44627575789b254525e6c2f305da2f32ba9d2d72596131c88b54838d4219c28abd48322ae12e426084a7228d5d3eba79753097213048985753a26e131c9b0574fa6e64d9c25d913aae97005400d8088ae8f12dc25292eca0e341c456f57318d321a143595709ae6215942b3919e987730ec12a8c1498c3318463484fd18d554e63658498a73b313cb848b5aa2af455c25484bb2739455e8a684a322ad4f5600b801d0111366ea2095390ace15348f648d391a6366a65fc2e5197d364e9ea850309e6364aba2c68b2cf15ac630b95199242238a8a9c4ab22a53d96300860d1b31257625f84c525dd13de7b2895d0a1213da871d0e3233e15ac8c850e38ade15b497b4cc385ca0bcc6614cc185ca3302664c0e1022132e62e28b2e8d471a8c13c470b8e16108a469c8d316762d062d38b4091a716fc4694c7799720b941798cc88e1f20e4a8c870e979f2f3c5f94bf9ad62108a5fbc5ad180d07ae41c81ea97c331dc8714ac5958a2fac1be8be0978b2ed455e8395178925765fc84fd17ed1c0e35084d90e051c2e4ae870aae875ac4ab657418ad6111ab58c95d2d615cee2a88563279147a62b485610a9e47a2a97d52f193d5ce6345917e90b32164121507b852641eab9bc67d262d522ea45867d0cfe4bdab9ac7190e915cc697b856923215cbe02385772aad035e00a80d6ae571c5c3a45725ae4a120c23e9096ae4b426c24092ee9abb1a6434086b2997335741748cb8979f30241768bceae473564a7e8119135e5732a65c05729952856b9185030a1e2852b91ca130a0a28a2b8ec8390ed15b1e37c94812d8d32ae11e8caa95431cd45504edb81263b6ab8bc67904915c4633f81baad0f19dca5a4219aac22b6210ac219042955beb4385050a1e351a377c83b0dde55bab5dc5f91ad9537ea6f8d86842b5aec10a54dfa9be2cbab84c3db18895c0600b802101995bf68f4855923a5108e41d8422ad6320ec38756879a92140c6ae470b90761c2aa92c17d235d540641d870b29eb2574ab6529baa424a6ca88539b83ee081c0894219ad76087c10c8ab491ff23fc4965319ac1a18b289ed0c101e644f2461c6cb09aa12621a9c4090ed60de418089411186233c0f8c35303e20eea6b1c61f0fdd33361128ccc930f54049cd8987099213149ce4ccd816a1834a924a7780b60992537ca7714dd2e261ef83e1171132ee19d91e6995b46bc98c832924692a164a787c494ef2a1417b8a76995721ec01348df907a237a552d70d28c92a8609b8544950b2a8469344d180b61342541c03f010929be5418a6f15092a861778caa932b266c176899494ef0bac6564a6f85da29ba536ca7714d9) (q (ReplayFast.packedGroup 6 0x19b43338635087a15fc3a784e112d61bac63f84670fba4c94bff44e18c7218d464144df89ce601ca07443d85c6119c3ee88151022203431994210ebd0b8e23384f105c65fac21e87290e4a137c27094250b41138623386370c6a36643a7980289bf119c21e87292fd618cc27897db09be6012220c13f1a1d10f6c0784f12fd6138421e8633142a138a21ec441087e10f4bf944e3a1fe592c29b97f10ce2124ca07820d2f8a20aa270c4e12fd60b8c23386370c6618d42788a251b32288c2ba980508ca603c87f867109c6205c41187772ef5138e2d082070412503c367882a89c318dc31a97e92fd60b8c233863509e21384af195db0e5214bc2cb8a1f09c63c9ca0744e388ce1be43418d5a89c35fac17184670c6618d43938201041a138c27097931e4e205c3bf85eb0a5e287c6d98d6e8e4f124cbf584670c6a13c47728c09102e206439387a72fce005c32e8a1311f61ba46d857e7887e119c3418670981318cc23397eb2fce13c47728493087e0b8c31a980b301219c434797fb181235bac04c2e30c6a6022c05c63308ce5facbf384f11dca0b8c31a86c130135fec50f57e78e5217ac0ff82032fce5e4abfdd7eb08ce18cc29785eb03fe080cbf3979310561ddc34197eb09e23b94249843f0c6a19c4c048a2aafeb5fc433884930bd929c60cf87b307a10b8e171854908ce27c4c058a7089cb1a74b4842e389ca0b8c31b86352ff51396171820d0c66119c272979301c618d42788f272f8a139c21f97f5301e14da6d9c43f08ce13c46d98536af8b205c2cb98069e4f038c10682070c6613c44158f27087a119423386352fea1a0cbf84f278b4a178c27344e585c6081c40f84e50b4536ce360868f18133c9c6d94a4d949a14346044db18c663c9c6d8882b0bbe36ce7e584b9204536c66d884b91b653c9e25b84bd1fa13b9637e846509d90b8e17197fc93e31a3c22546c1887e1a2436042e38a92119c319863509e26034a0784ed087e124c232980f08965f14bed86712a4608e417184451e0a3b944f882c71e4d5f6ebc9872930255f1627884ed08ca503c249843f08ce18cc31a98112fb619c4be298138e4a08242d05811887e1ca45098670b01b603c23384f1301a1ca440f90cf0df21bf450a8670b01f1a0c233580d903e60142d084df28495f6e31a8a12af8b5fc4415940f0ef6124c338556f94e241acab7564b8cc219942328536a46306640134e898ac25f6a339c0131d11119e339846714e259e423c84831bc9119e34e84670ce611b4b60964a8a6f43fc27384ed0926081cbd3867088cf119cbfe97eb0a5e19cc29b844b14e311e423e8fb48a6f119cbfe97eb0a6e14bc22086732f8a18d42328a710926176422586711426287c22297de94e35fac23397fd0a5e19cc22584f109d65fac23284670b2e19cc31a847d2ade48c4a0781f901c61abc3598f272c8629c2918c811284e48c4153879ab0171a74b48956eac97004447d956f890611f46ef446788ce5faaa12c1ff040e50942f74467affa13c4c028467103e206426f964b0b41119e278980508ca10f4bfe86730c6a602c103940f08ce177cbf88017136223ec2c385c3143d119e27898053016166cbfe8207281e1254249816b08ce119421e942b142a009c3398633041220ac278956f283e59e49cd8a92aadf285433986330c6a6034a60879910861b84ab797ff1a5a2cbc08d837d1f11603633986aeafff11f4bff580b89e26014bfe85a1102e601ca0784f1300a19cc2d097fd09261ddc21e86352fc628ac31a98098b9a26c2c03c20109c217bac02c59f0b3a081c40f84ecb00718dc31a98019b5617345a25787af0e19c2bffcfd1090613046ef803f1c495ff631a86372fd15fee0718a9f0a0e35fabfcc2070b495fde10085eeabb7139c27488192bb5578e2f385e91032578aac5c19f2b1533a6297861f19d15fd64cc850714255fce6a584e6afe31eac3d78670afdf038c27657ed809e114abf5c6390c6a35e42828da0afd335fc2828da8afcf207c26f85a4afcb005c012815682bb004c0ae57e38d361dec33857e18ae6112abefc5611f955f764918618afb715a474246c18d8e19c204dc63b0c6e026c3608490af7f197c37246738d0a19caa67c4892f7e4f32339c6732f891d06a678f92835b06b43a09450aa83011caa057d98346032abe3c63b0c6e5f1abebc1d92b115f562b8834100095f3e2bb951aaf9315dc04c53cd8c6e18d4be74e558c6e18e438b85248ce7197432d86570caa1a0423e8db11fa219cc26084bd094e38947e58fbb01465a4ca4694811f8a3954482895f2f92120c23c8ddf1f6a00fc27080652d22031c01386eb02124f32be4c1d903ba39a4a1d8f929cab1c5c31b86391ca919ce23e867308f23ed29bfc6370c721c5c2aa97c926fe1492be4c6370c6a1efc2aa86168ce711f43438ead0ce63f14be48e690aba149cbe9c90f11362582be4c47d0ce63f14be484831bbd5f263408fd10d0e3ab403297c91c4a019431a90790d5a31fabe8c0a3004d5f2638b86370c725f2444889051cab153c29246738d0211f47e886871d5a36c432e865b0ce6195431997830906377c03297d11cd201040968027011e5f4c71280352f92395444c88951f76218c4a380ad01723c14289944aaf930104be4975eafa751fc0848a82afa311f43438ead12c211f43408fd10ad2) (ReplayFast.packedGroup 6 0x130445a88fb001a0ab49168a6702fa0aba156d4f30afe22d434288fb001a11ec25a8fc3055a4d1c6ad933e9f8748ac6ad92289f730d041574f91a6964d04b1793489ee31ca47b1c5d90a893d863418685266d3d56195833d0682468a7a5cf4b06520cec9944f4ba3960c8c8d6485584ce0b821c1c16310aa0e0a3b4c5090ed1138e32b84e296fb0b1cb1c4b6d96da2e045c48b7c9e771a0437045d78ad6175a585c411081e2c2a793c5d92cd91bde31f86f68d6b198432c86b49e4b152404690e29e1b1a243724f038b2258bc2c64b798e2e04845bc4e17a53e4afc1d992c8994708a40f141ed8242328c19d864b1c2d040602097bc81f703ec0f681009ddf09046e0828b1d3123b625688ec999b142c6664ee5865a4882763c3e103e13aae15d80a52ac535261428287212532fe83d9274996732cc8b3914f09724582391c4bf097a4532092c1250e4532ce65984bb098e4f1a659d3b309824e9a5fdc6c7093d2fae35586ad0ce1220e4418210979b2f345f58cb305d235225e6cbcd197e2fea604c4b918112f5e1418bd69d0f433c2d08211025a061a733c23f22ea4cdc19491d69c7b15342b291629c4758ac64b4e118cd619743704df5989e3776b2d8c6c9b77197c32b86ae9b7308ecb5f4db3abee5a6c1aa4db18ef20daa6b0c4d320d534ce07980b8981b442444c462f9ac23c943178f71181a104c1768c11987e0df45734c0d848210442098415081e304461c8d33068a0af415d8f4b0cce5bd2317c62f1f9e3c942088c0d2a163a4c7dc8e23096a35846d882e5176e1044792862f1f9e3034a858e931c463ee425a8d611b620b9417582ed082a0af433384130576007c18c8f4b0d7608340fd9797054e3aac08894ff14ae0c0452a4db19ac23c946068e93048208340fd8413082a103c61c8255176a36c4a6982a7022136c6207862f1f9e30347498e23048235842098c3904aa2ed42088c43082a0af433382bb003e0c647a583012a163ee425a86bb29fe0a8c7554d618c5e3f3c6068e931c461044a858fb9096a34fe20a8c12981b18bc7928411082610547818d33181e303469f8c0b2bf20c047a54d3f9a7e3e442098415181a10446078e671ac23d2c1808c0a9ac320742088815082610542078ef52d723f0c7ea83fb07f215743f78625182934fe20a8411181e103c608881d102a0f5c1ee83b3183a3d2cb5c87f08c5f3c942088415081e18bc7288d331822303c1ec8c0a8c5f3c941208d611bba0a2c02b8f911ca234cc781862f1faa36c4755802f1a7e1c9c04b4db1882207ec101840f08a20fec1fc967f2f1135867928e511a6609042098415081e53547558283175a304460682a71ee20df45684d5b89a6127269fc4110826105460595f92da534ce12082c71e0530262218989097612dc8b24b6ba82a2a7e020815a9447435c2b38551275524366b090e903664462422c2330126211245fc90d1f9a22fc76394d514452a7634395aa944b0ddc537490d917e22d476344678c7e190423348bf921a3f34aad88be921b2434511ca251be9243645f8641153a288a45fce3d117e37d46998fcd153e24341408d3f01e2302435986810d06409481584c7130a09644748341065621947438f63000601040958b6a981330244864d3f9f92288c7e64d33917e3b7c6fa4c098d3e3cec1418eee921b22fc6fa890d1dbe3f32486ce3d006a19fc123889911ce2a7c38e890d1fed2a7e2a485651b7240aa486c985121922fe45f8ff71a7e18f432084990936195c011490d880a409245fc90d205619f471e88bf05223cea45fc095086e302401a822f048e28944488fcd108a22fcb508e86921b01cc71e8035045e083c0fe86411e76044414880f31a663f8c21a8683121a3fdc04a8a251f9a2a7c05c84a90a32402254fcc0910ba211445f8e87009e5722486c63d0c82243454f8f0d037619e41f790249a6734cc69fca251f9934ce3478e10981318fc320805700b236ea54fc63d0c82101424c849b204a195c00984c711f63f32512c63f0c8211dc2338fe294471904804847308fe3f8c8358df4943f19f47aa972a92d3011cb5448bf8242047c7b1888720291dae28497b08a5704842ae87170a551c9e049864c8333066409c464d8c9a19243238725a2020ac2326c24703062244326890b0561060e0c1824683e30de4180876b0f3e20bc39f81f112d21e2a0f8c8bf119207c2319c7a1032654340f180472b8d18563bb859c8a6f1d5c3a7867089c340e4822832b2069119e34e8468884f15fc4f8419d833a48c2171c03f2fa1017627084270c6a0b8c31d980f0c72363c31b8d9108ce13c4297857f27a659e4a0f939b00ba57bcb064507809e055a271c6670ec51386171956e884f27c423342e3b01e0b8c40797eb219e13c4bfe84271022592c50a86710926503c0718a9289bf08b4214443d8d061aba091c6590245109e31a84270c6e13c4171881108ce1ca431c8d9f0cce35fc2838a9f01c6503ca40880f09e249842d0442788ce1ca4171880d101e18e431a843d2c9217acad281ff084e137c2d08d951742184480985510a9a3a14aac8fca89bf0b8c40684670e5210f42f581ff101e18e431a85a11af1109e23387510e56203c31c863512d636946bc8ba11a2a34fc30a83eb1ec23ea418083fd1a66109c1b5443d89e20b8c406881108ce1ca426f84950cde)))) (q (q (ReplayFast.packedGroup 6 0x146205cc0950171189e0fc82e08bc3038c06e849c8bbf1ca436042578aa2095a159c3b31d6a0aca294c3b3181d146671a82bd014a0b8224bc497281d135e3f39324887f4c342b292ee8873038417044358eee1682157c6c928390aae1558a4700f628d2155c07900ee2af2130c783173908c69638329233d0526733925a816f176455040998aea3dc2007c00f098e12d499684c1265e08c4942841d26561324999809904c21a7c8d292c3029202dc00c80ad04f61fec16f40b7898e003c1189285096a4cb4260932f083a4cac05b80630a51066636785df093d02de263800f013246941189285096a4cb4260932f083a4cac961814909924ccc130869f047200cc21f862f1e9e02c413d827d060a17642ef85e1055e4cc41558435283606641088027021e014c05b8687297a54b221ad2c30472469421f862f1e9e4c6c21a810f04224fe402192270cf20a3c19a8faa886b57cc6d88c86829300cc140829f05320a748539227263601640a4441d89a65d620a4c33502f60522182c9ef2a0e126a157c4c7001e1304290932e84c308e421f80b10402081c03380a709ae189c2ec8139004e1464033869f01c2041c13d829900a508c600784c70132469401984c1265e132499984b5265a08c413080a709ae189c24e94170bb2197c95594832662573404984392656016c42688a9055d0986263800f04a60c1413092ab096a4cb436980ad28260afa130c093098e1304007932f096a4cb418284d5099a0984995805b0d2e10d41188099234a00cc3178f4f09924ccc9618b7d058e22a445288f1109a501c231811d290602ec2c985d905020a242a386b726361e64bcf4305898e1304007932f04c24cac28d84b5265a505c955809300b610d41188099234a00cc3178f4f09924ccc05892c3060a2df4163864d1152229435b884d280e520c05d85d90512230cbb194bd2635098600784c709824cbc25a932d09a6107204cc2610131189e05384d7093514a623d90a6855f2df49614099801e131c94284c1265e18bc7a784c9266612d499680990ba217642ef9331016e0abca1093370e2e153c28b84cd09a64cac34b805b0b2a376423142af855e321220ec4c70982003c28b932e816f135428b409984620abc26384c1001e4cbc2649333096a4cb44f7862725561afc05b841d0fba145c99b84cd09a619d4995869700b614a49988123013114a699584350e2e1cb220ec0b7001e131c25a932d13de4aac35f84c926660abc31481db0c4e130499788c3046218bc7a78529266210e420e882b0fa25d8c99b84cd09a619d438b932b0d2e016c396c92b0b2a2124231441d855e1b5c40b87f10d06567a05bc4c9098e003c99982af0c52076c31386d7107e02dc40b878d0fe102de263800f096a4cb426493331e9e18bc15784c1265e230c313883f0a524cc421c89ef25561afc0498629034608c421f882b0d9e1f44bb1849f266e134c00c80210cea1c5c995841d0d2e148444780f12f0a2174853802b016d14a6bcf809884c3131c00782af09824cbc3178f4f09924ccc25a932d04721a7c13093310bb2026446186590e5a1abca3d862684c3131c0078d5b0a5223bc130859302ca165499548ef898e23bc2a78f6091df12d4263800f265a4b0c3fd869f04720abc21f84c926661abc47794972fe2189a477c62f1e9e50842a793368a53131c007869f047212d4996843f0c5e3d3c38a87171ec24cdc33886cb0d9e50843574261801e131c853802b04c20a0414c829d244e4b0c98d972f01e6224444c890510b614a400496e884c31a7c359800f098e098485342af898e1304007932f09924ccc25a932d0a92160c2bb9337266219d438b82af214e35849958595258623bc6ad928491df1a5c21c84b5098e003c99688ef099a505c87e92aa9ab70104479c063053e0222477c4b5098e003c996869700b6118c47988ef1156212c5be8525255617444f7464d81260a0414f82a5250a489c02d82c7006a1932157c4c7001e132499985772662160c99b87170a92130499784b5265a11ec995969509a61a749558e452eb211a400c92850b26126c2e88525121e4b0c4558b7c84c3131c00784c1265e12d4996826108f64caa007c00f1ab611ec1574d5bad423b7c82742af801e130425a84c9055e356c156934b2a8646aa6add1a72a864cf2157d3452a8646a2156c26109a623ec00880132d7a11b2007c00f0026500a119c47b1dbe42c2007d4f3098212d426482ad0cbe356c0078573268a4d2c7e682ae801f0ab432f84b51f22003c9a1823326763f367e69410846711ec6ad400f9ab60ab432b865f29e612d4264800f11f6004423d823308da134c9a2857f268d08ce99e857f267d003e6ad817d02420ab4a798549006612d438b8fb91f9e22d491592290da648141198093001d3f3e32b865f116a23ec9158fcd80223f0e269846c9f23356ca798549098213249a593490afe04849a6817d1f7222d4916400f887201642ca800f121e14a26add4f309920ab432b8d5b0ae615fcb3c90ab001a23ea6add67921590ab6a7984c90d0a0ab4b3c8d5b215a15cc8554d5b855a53cc6ad8573099212d42608f9126861274269847b2675356e26484b509820ab47c89345093a134c15742ad8d0a130425a84c9055a4d149a5849d2cf2134c85682af88f64cf2156d4f30afe048434285490276) (q (ReplayFast.packedGroup 6 0xd4c06883b9133317244d543b9847a595c40c823b04720b6c10083d503f2590c1dc8837a80a26921dcc23d07720e0c50443b9847a172c4d4838386021fec96240d186a618d44e89389047208ec1c189e7106e0ee4b2b82db103e1bb4068945520fa27ea41bc38313ce0bdc11e823b08434b141d992a4870727441a98383047a08e411d965705b62064a718a0688174e2450d4383a71208f417b83832ac20ee4501819f142e17e42fb89bf0f4228721dcc2f708410e0e1eb8db913ad0d4e4e8938914320bd44e78a290de218ec11e8239047641bcb2b82db1332140440f88111032034410081f928aa0f544fe8a05081641f4505842f2c860f5c4d88a2b13ea087441b835306024ab41dc8382a0fb102c11e823904760bdc41d8223258a4a9493d83b5069b0edc1a6834f127927fe1ec89d2932f508c1fc49918ece0dba17ac9d1271241bc9d582f50a02266c27f8a1a85eb08f44e89657103208ec11c82db04020f5440f945520de0a0411b80172aaa523c4cb82f5132626444c7830120fa48b24cbc23d1336281c4ff89b5132e27da9d5c9d120de0a0411b82390476005c514899905ea1404aaa948e932f0c0403a90a88a0327449c48501132e2662280c9d1271214542808a18a75348b491e831f22f1265e27e8996a73f0f744eb539b937a0f6c4eb4db9847a08ec1e683cf040220646dc53938db227b29c4c0ed0e0236e29c1c65d0cd61b92993d39124960cac993534b8a12443e30695609e970f340fa910f079d399e11e82371e96493a0cfc19f1ccd4d2618683d4a68b1a7c14f9516a6870f441e693418da23b0a999c6f10e35432e051958894fb343c28a8a7c8f77432c999847d0f754c0e9a097472606128c9795341a6024c2425592eea67b4f74974533b8656598a865d333219611e4866533388f6120c2409394a66315942a793a8a65b15842af854b27592436486953aa6330f8c67d4e67847a08ec3d983d4953317bc2f487a70c6107b60d781ec9497447497684c72609289654c8a251cce292a38dc83b0e3532fe3028406918b352465f4893918a224a955c8190fe54a763bc836ca50b4fa489c525ba62623b49815159902e1fca8a7d3bd22b24e7c25a914e97072e0c9c4938309564e3a92cc6250b1d4616420971ea2d745ac8c2832b231149361f89204a19f0e2c1cb8c32950b038442a4a2d87c654ca4d6ca851259198e17984068cb726b432d85af135a198a510c5170a4226e607184ee936720ec176871083d713f437881ea935b433c4dc85c90b9a28b232dc65b144119b6ac5862c8cd3210caa44663944216dc4d9465b8cda196c33486630b9226b2918c0b501f926e686789b90b8e26ca915c7790f3541f6148828320f948a6102882a834b19fc0d252278ef20da2902c193079947ee0ee9462845f08bc01a80952b41214633f885099db210ca684b8199da2e02393c0350e4d46a6421842a8dbb1af425686dca34f19fc1235175902e20343cd4a778d2e29da8b3c8170fe1458e7aa8f4a81ff087403a80fea29b0d7c13e48898456590a0b1c16308162224b01512b845658f2888c4ad276d443e406842ea21349c49178321247d441e180838293cb21041f989e52a21440e0ff81f703c5433e3bb90ce8ff303b43fc5101ac2651b287ec39f0855435e1cf877906d607dc218470f8a121b6438750ada7ea57aa855d10324b133b61f48b6c97032db45c08ceca0f75bccb785045a6ea49b4197938c8f6b022c35b87b520d657aca7c8e3d06a140d692d9369066a475a815d1c9249a0d049c95025a04a0cf47a55025a04a45ec193916ea04b0c9419f9232a02b2f6c2e48ac0a01331a47fcc5c915b53fde2e48ad29fe71f843ea882a9fc75ea46194fd5a63218c271ec22d08611ed63da808a9877134c64f4c13af3e15121e4d51d079253925ebc36d0d4b1a943c1969097ab31247638c3c9733086c2fc88848bc317848ab494d8bea18343028b988f6b1adc3da978f03791dbe3b7862c8f6b5d8434286830d0e1a0432c865717aa35847d5810b021e0194bab969b129a1e640de843101125d2c18a80410f6a288e6098bb705d231aa3dac40f105610bc4c387d91faa10043da85db0c42288ca2090709447288c25784ad220e38f488882831775288e51184c72206456488790f117ae44aa511ca23253a30ec5dd4fd587e251ac3164fcf898e12bc7fc4fcd8da20afa7d5c6a50eee5a42161c6d1078e0b0a7c8c7cf0dc13dc626284af1fe52f5603281bd081e08b483c967724c226bc8354149a2ea05225e4cbd517ba0bb45e44f618d861b1441546278c4e10ba178cc2314a60bc45d74eb58e521d8a733c2f315153766a8286710d920b7a55bcb77156e05145834d5b901a1cda6a9c7792c8d2c96af59609164934ee8fd8c68964b505c16e48ef91de2c941be837719ed349e2df8da08a6714cc661c16b0869125e0738496996f1d343a98670995f318c607cc690b7e2b6a540cd1b0a162a02592cb0706e62c92602c377195d2c6662e96ad192d2a6654c8b1918092e765ce91bf0aca472a5cec5670ad24e125bed5eb282d2c661788d52944b0bd417b8bee92570fac69d48f18a661632477ccdd16320e1c69348a9a3ae15848e948a5857e0aec36883d0911f28945dc484d8ef20dba424c5d90c591cb66618cb705d2354a326c6310c5a17642c645198d92) (ReplayFast.packedGroup 6 0x2546394857912a1286e34f82390d061e4ca1097930da219c250cc69f053e1aca350c6a12ef9196e32d8dd8942f196c65b4a0f8cb657c2080c65b0201283632d8bea8a6f196c29b42e38cb60b8a504c65b2f0d281e32d97f4940b196cbf84a038cb65f8a0cec65b0339280632d974293ff196cadd49fd8cb6535a3bac65b0ee927ee32d958c93f3196cbd749f58cb632aa4f6c65b1b5d064632d819080e3196c03849eb8cb643fa4f4c65b1b45061e32d818693c3196ca3749df8cb654124eec65b2b9d275e32d94529307196c4c149d58cb653024e8c65b28b1273e32d949e939b196ca4b49cb8cb64fe2375c65b0dd51d9632d8764804f196c01346718cb619c2182d417060a54e4bcd45d58baa30ca4e4c65b28421b4429b49c79dca48424e2c03913871c6499d43f787ee45a24dfd7ab1c8926f66cd89dc9377080c914484d847a08e442643b590620ed24dbc561266126ce37989b2935300fc8fd49a5882e2e024d1c3d7204926862788c08933b0a0c6a448d78f4e358a059c03d01650bae46b82ea9337065c9a44995807a469a4c9c84321f926469f78eee931f00d44ac45d78cf6175a4c5d66f01a124ee0509606892f1be424b488580ba39ea435c05d1e69214e02e8fbe907b01746f5483b80ba401a41bc05d1eb120d602e8f828f730174783476780ba3af2388c05d1c611c2e02e900a8b7301747f5450180ba4012211c05d2021103602e8fdc87b3196c16280d12a790ede10d8884876b0bbc435434d806a3b6a17ad6c72fdd0bae3669446859b18447b2419f8ad25cea0b0c3d9171103fea8394a6818b23148fa9213051a4192010c0c50042279c21182cd02c227644f1956711b624cc11380ff0cba19ac37289db0ed618142fa89dd13c255ac01080ff0cde00949fb8623032a25443fb857d194505860cf80c5804203fca6c80c481a7034406982eb05de2832069c99501a1031616682f5018a0344206823d047208ec4c689e713b2034c37982ef044620ecab692a124ee3c8446a83b5076e214c1a6893b02c226444ea4423804203fc06882ed29b227621dcd335001e44a21a9c0e3281d0d3e2858cbe859b008407f94d9047a08ec07f952113ae27fc4ec41858cba199435940c581fe08f411d952113ad020e50784ff13f10086010823d047603fca9080d1047203144eb89bd13c6062410d834f05ea49dc1db82cf059a0d4c4ea818513b224644c58083138d0d4e18089d2869f08f411d80ff2a420d4a0c2c63501a2103411e8239107a559c46d88d503e6061449d40c581a208f411d80ff2a42275c4f180c5131a24644ec966f27360bd4337865d0cd619944d085cb13d613fc4ea83011fed031606882ef13cd008611e823b01fe5484068840d0042005c1a78841123210bc215898d018a084c4d089d7137a278c06981890c6a0ee4869898b074627544e9910713d10ee64de823b222602d44ed434f847a08ec07f9521046e27649cd92a92412009400b89d3065205542dc419f923203fe07f823d047614044f6834f033e0fa41e6819313790d3e28089ed069e108c337865d13a61d7438883b88847274c1f387110f2e0ee21a7c50113da20d4068840d047a08e44d0821f106e489c4ea89e706fa1bcc17684230ece1c2c93a8f1b257e23543dc834f127520de4e9866f047a08dc32e93968ecf034411c823b25164b221dcc0d1047208ec1dc471185ea034411e8237047208ec9ee832b24120b1c8fc45b981a208e411d918f230e0b1c8c0450181fe276227fc23d04720e8491343b9a5d24a5416392b885eb034411e823904764aa496082c7250507c602e8fa0833f4e7c4ec41858ece53820b1c0371dc503fe068823d004a08e411d801701fe058c4e389ed04aa061492689bd09fe274c1f5813f02aa46020c2c0d102c603fc4e38255047a08e44eb82f513a60c04941416393aa08f411c82611342277c0b185b913d1058e11e82390a0103fe07f822d047a08ec4c59645085e20341e789d513da274c4f48ec713ad03fe0b180ff131627520b1c163030a058c337823d046e19749eb91a90eb906164fa842b108620da0b1c9d301fe0e8c32e866f0eba08f401282370476005c0b1902502aa493417a416381fe1c441d1865d0cde1d740b180d1030a0bbc11e823b033e49340f8873f25d107c611e95ed1411067e11e8025046e005c0aa8e670e7e3d544e289b7027e45ca0c2c23d004a08ec00b83b9133a07c439f89931cce49340aa416393ee266c06880d3047a08ec4da8a31043a3b1c503819f249a0f3451389c3030a18dc30183eb02c51c4638880fe931708f411c839d06d20d9c407895b83ee10b2388c9bb0e2228cc2e58a2e8e230e8c8d440ff93c6034486989c713da26344f3883301a61bcc28a80fe8a030e7c91344ff8cde197433586651345102e337865d0cd61994a2643b9847a08ec4c783e107d6264c926898a8107007411b8239002e485493b808307070a1c84a40d193a208e411d920d01a10d4e4e989d707be26f217ac9d313da0f844eb40ff8e22256c4d0886901fd034606889d127121472068c9d106a603448378501081613fc4cd40d193a20344837898c81a30bd44e8823d047208ecb2b82db103e2064100945507aa03444e689cb07062722068c9d106a60344b2b881f28aa08ec11c82db03f20ee44fc9643134e172c50043b993a2))) (q (ReplayFast.packedGroup 6 0x54fc9a28df91ce211ec6df4df98f3a359c6ec9345066a38846f6c47b1b89376672983351d291e761b88023117e082c410825306da1e746828d750fd6376419a831d1cba1a0c3958763062a15fc00d8e6b173e11d47384dd986e22084105825306da1e746828023117e35d43f58e4f063e3a7c3958315003632dc2bf8eaf1b072e7c6c0c4751d6535d66ba8ed30672393a6bac335066e3a423cec3711042082c129836d1ace204c3cd83711042082c129836d06e2204c0fe879c9ad7008c45f85811fb211d42338fe89acf0dc401188bf27da236475f8e9f06363aa2692c88d1c312dce6ec860f0bee2dca682cd051a4a39841978e649a4b0cd419d8f6e9a0b3a9472783311d5133661a2831d02492e7e31f864108d52e4619b8e9e971f0c8418e8ed2971b0ddc6924b8b8082055248dc91b1f620c8c7b54b3388f611d46f04b2d8d3e1aca595c47b08f237b2558ce211b8a11dc7574939806a598a48dc32b067a3d22443c63d0c7e2e5422d8d771d01206e33e832b2e691db6196891a8bf3069433f958f115d174e0be817f1bad126633d954f115d10167ae85951ea50816724832b1c3104d669683731a01008e0118c69026a068c011863d173e17e466c4135804618f409a876d18d104d624c82050ba6054c2f880231036204c31f81350eaa1fbc5ad94030809174e0118c690c7e14fea558b2b0b7e35aa24cc0231562008c5c985b3171d081601185f103fa081424c81e10ba62e7c29f85b3156114fe2f8820503fa12640f0863d0046174c2fc853f1b0224e22e9c53f0be208140fe849903c2008c5c98939027e2cba29fc5f1040a07f424c81e11716008c31e86410a7e2e3473e453f804631a224cc02318d2126429f881b102617c43f780230c7e18f46328c670be616c4631875518d914fe24c853f17223a3229fc499004617c42e988870a7e2cb408d8d011ece2ccc194888d1d992cce7b3832d20612cb631e80230be212642e9853f0edb1db42d98b330bee2cb2675c5f90c1e360a638ce311a0914fe40d88130c7e18f43f78d670a7d174e0118c6919d618f432094a31036126440985f10ba63ff45c887ef0eaa008c6384ceb8932174c6ba80230c7e18f46754d81827e2cb26bac0230be2206c409901917221fbc6b3c75518d231c631f8c650b6231b249cc0230c7a24e25c8c0230c7a046c63385f718dd174e24c80230c7a2e442e98c712032008c2f8881b10261fbc80f87bf0ade35d2638c63d0046174c638856d20ae3f1a638c63d0c8231c25c8c63d0c82528c0118ff10aae318a24cc63d0c82528c011863f093259fc6128b9508b62e44ae88d671aee174c80183411d7135de80f83411d81174e2e985571ad9359e31e8e771d02339c7354b95972a3a44727832b1cb92e568478f6b06523b4a5c8c5f10932162a5c6c4fd172a17e46c04609971a1824b5d4b8d972217cc5c64b5b8cce196437244998dce18f42f8863f03fa081434487e90dca078c33380d70a8e17c40fe820503c6035c31e864129462d6c24c4b8b804618f43208d671ad217e45c54b5b804617c431f863d16b63a04aad85d3211a35dca558d7e96b717c40fe820503c637e45ad8b9e9bf3008c31e8d7f1726174c0d98fa496b7008c2f8863f0c7a556c84694aa893308142f881fd03c6008c73b8f9d03662d6a202c5911bf2161a011c0230c8238bc25284ab1cf210140118e2f0c82145c25984a51c65101671380238c7a19042028023093138be3208e2f1f7a12dc7364e2f8c82145c7218fed1d7612fc7174eef8d161b92719cebb1c653b9600897129c4f389caad8ee51ffa12ac7e94ee5898612c47de4e439c8612f42588fec9c873ff4252900c9c4f389c72184b31ff9389e26484b11c5d008e32b863d0c82528c24d80231dca3f4c2648e269dcb130c2628e42973f2e7c5c74edb8c16101a763c5f50ed5256e421895b1b613af600994b29cf75a6cafb424f8d0e093a159c7190cea1f0435f874912be242c45982b29ccf0ce40bd8b78945728ac0b5859e9c63531468085ff1a2d37665ba86031a2d007600e89d2936b1bcc387498d81a208f411b82391c62263416391f725260cac94049b189924bd2041c38f06ee0e1c04149ab868246824d3c9ab06e6269a4cfc7770f35263611e823704764a9c903832b256d00764c6801d1b4d1996962930d0656486a069d0f9222a0cac892401d9bb2034c332801d002e021406882370472399c4d88077136a267c4d586f30552088c1b885130e3526c603a89b09ccf08f411b8dae936303444da89ab0de6088c1c2871b0a2a26c26eccdd9030938c611e82371bd74b64909832b257d199633281849b7308dc11c8db89bb3007400b83a3010a4ffa332c65d0cca1abc00e82370472005c0428db98f2e0aa26d7d0652bfa42426d1c60d2461358eb8d94092d1d35268cf918b065645b265bc6830ec52a560368a94995720e4ab846f590621cfc1c487c72b2a1bd2606c9dd03c1302605686d3057d301e0c983f519452faeb51849f0d9e1fd25c4d631180d2e06927832d244928ce075802691bf142446f4a31ac3e0442517c0f3005e3034b97424f8546093a515c59d2bee1dec18a4009a91a195caaf94a30f5e028c0259659019252843108ca30af65692000c0010012052a514c8310db257fa513c5770a851c3e305870e943b013c096857b02b5) (q (ReplayFast.packedGroup 6 0x816202863d08ba117c10288871d22153c76f858d0a4508161928205004622fc31f864103b60104b9e8e7f0b023d3c23a830b1ea5101622e8325040a008c45f863f0c8216540ed80411cfe236423584048b2b18f422f8641110e16548358e708c7b117422f8641027635dc8358edf0b1a18f42ca8fe906823aca31ec45f08ba35dc2a885238c7e36542e48b3688bf117c10545078d122dc2192c20b064a117e3cb863f190d0c961928205004622fc22f8ed31ed63ec419d8e910256141c54f8dff0902550c7ec450788be0c947698fb1067635ac748445f88be08147a483251d520d04732812b004622fc3208507008241ac7cb815b0b0211d47ca450788be0c9475483411cca008c45f85072a863e52283c45f0902376a22fc325067a117c75786410a0e41ac6c04507867a0c946e2845f09023aba22fc33d067e5a84727445d804622fc291845f08ba221a192d7970417082c1928f8f0a0e3dbc19e833f1d4a2a74730450784160c947c782051e8a008c45f86911d4a0d04730812b03b618f47ba85810a0d18f6105879d1f16204c0fe94890d6a3bfc01188bf064a3e3c3488ea5068239840ed863d0c7e08147a2845b1f0e15644108e1f11460ec41fc482184161a4475282051e8a0c947c7834128c239823cec20b004622fc1928f8f0d223a941a08e6103b61e7235ac20b064a3e3c3488ea5068239841028f45077e008c45f81db102607f4a4483f88d23082c1028f45104a083c3438691077e05649fe829900260b8415d469184161a1ca768eff0416387ca6a8dd7104a083c0fe815905323b741708f1d02220b1c2e9c0f314a10c961058023117e1904192857f1eea174c83584751ef5174e2408dd6864b082c31e863f040a3d1422d8f87064a39842a886830e56008c45f87630fd63414a6a85d3167216bc59b4325804622fc31f8e26840b082c1028327064a0c8c35a86911cc259f475246b590423a42348c79707ae204c0fe869105462842348c797004622fc31f8e4f0b0616aa102c2ff0416081419686911ede41747d887970546204c0fe8a108d230814194820b0d223a9410594d51bae119c23d8f7a8d230814bcb832902760bfc01188bf172a1fac3cb86830eba1a4435a8e0b0f2e083c31f81fd1b8a05f474d811101e6238e51f8a3d0b62290a348c023117e1fac31e81dd0c59081617f820b004622fc34882051cc25e5c5ca87eb2f221e5c341857f0eba39ac47186b5854e1ad2471c4811b7d0816105820511c62a7475248e3804622fc10281db049e5cf42c08eaf1b06236600895e690433e3c1278ed2840b008c45f81db11b20bfc195973d0b023f64410820528ca006c5cf84751fd1208601188bf11b216047ec867f0a92076c31e862d0f6e1fb481884c7130a238c4a384cf2e363c4a3cec023117e18f4739469184163dbc73286911236093c75446919cca082c7b78023117e18fc2c187970b55082e01188bf15621e74a6a820b1b9a208478b872b147239641988f230fd61a442bf84811e5128e602685832b8d20861058ab1004622fc18f831b1cb22364791420b902607f41b894890f3a5354107820b104229bc5468111151e0dac51d8dbf1c0a2a2c0c080f306e628e251dc20b06e220841b58ab10f3a535418f8d251ba203cc0bd8a3906e628ea547c79d0d0e2a3c14c824c951f2ac439581fd0f3a53541078a8d0222082c1b888210c820db418a801b173e3f249e98b2b1fbd2a36558888d0f392a2e6df81fd06e2204ca44820f0c7e381408880f3151e2a342d98a3a94df204c0fe837129122ac43ce94d5004622fc107863f009a160cae38a6f063610646e88b1b022238640798a8b151e169c5464b1b804622fc2c1863d1d9d29be02695af004622fc2c195c7041e209417083711042082c1b688d929aa18f47708f49068a3b3c40981fd06e25224107811114dd2ac60fe820b06e22084558825306da204ca44879b16352ac63ce868702b256ac14c8ef70672394a3cec023117e2ac422f879d06e2082c31f88210c822d0c5c48b8f17220cbc6b388d91f4a0db42ca953f1f2d2e4601188bf1562117c5a1879d17122e3c19a863f0c823764a9f8e810b2a39c25c4c641051a0a147608dc50b2a41ac7594b438f3a0e141c58371102618fc0fe948916412ac66ba8b89156201041b8879d07160e141c6882110261e6c5a18e7e971f3b042ca8e209687008c45f881303fa076c2168b2695631e745588dc5051a388401188bf1aea1174760838d07160dc4409863f10421e6cb594ab1866e0a4c6ff479d956235d401188bf171e3b4c1998ea903b61e74710845d1d822e241b888130c7e20843cd85950f122e446e2818116852e3e5588d75004622fc3ce83711026208419b8dfb0f362e3c2c084751fb12e460208e7e971f18fc2d54b89971e2e447b54ab18f3a008c45f845f06e2082c31f88211bf20dac1b6872b171204ec19a8d051d8238843f5817f0b2a32dc565857f053e2ac25c4c023117e18fc5c48e4f1c4f160c5f04b898c7e19041b88821041637e41b6953f06d61cac01188bf065e389c5c48cb70b0615fc73884751cd52e2601188bf08be18fc3f58f971f4a16545c44e27865e18fc32083711042082c6fc836d2a7e0dac01188bf053e389c3f58ddb08f63e5a713c72b004622fc65b85830afe2ccc7384df98f3a18fc3208d671bb2) (ReplayFast.packedGroup 6 0xa2c8ff4fa5951e56fa665c6811ea93316451948695e72bcc6628cca9f43272c1d54f9dad3a53f27cbc1d71ded2da6081863f0ec92aa60f4829f087105165b48aa9028a2bb27cac67b0cfe45dc9394f8f8d061f4c51d4ed387aa1eb47694f8b9b763b0a7c3c8e323e13e0e530848102913dee34f89dc9eeb2a3c3724f6f8d025c5449f87e30fae28ea7b5c81f10221e6a7b3c101012e04c23d8c7ad0f6228327b2d40b0d693d8634e97a69d4b1eb41ea4a6f9d4a29ba7aec4a322a93d662d78b209337266c0c34f55951e1b8a4ffc0c113fd2bbe1bc8aee9ea704bc68347b38f6649ba7a7c6892db13d26a1e816496ef07ec106811096770aec15e80130cae4ff255bcb77156e2cea7a2c02308dd3cd65c782769e53205c1e1836e9e475b3418a4ecd8fb23b32790c10d020a084278ec7810c793c6e40b83c306d53c5e20a82dd05be019c770477f80321dfa789c53f1add3c1e9219223065a45c277fc83f12353bde06b94649dc31ef413e4a2ba8d228aa76ec56d1665354659985712a512e3667a8b8d1645280636287ad0ce11dfe0088a008def1bdc3bf86709a9f353c6a885b315bd148e29185bf0b5a355a76cd58707aa3b4e3d886709d9f0124b754eb39d6653b2766c7e50c793b06b7791de9d7f43bc87a84ad21e1238e2b385690ac64ec23c0c7810efa19c212ec25d11c53ae6367863c9d6b02040664eb38cae5072757cc3315fe172c68747958f1e1e5431e4eab8a320b72754c6c90ce10f161e280a91c693a961e282109d3f1f5c3f1863c808b010ca068045141e0b8400d95529d3745fc1704e958d0e53b2748d0b309024d52746c119041a5c8a743c765030e02ba405c80b02993a06214842b03f256a273ed6e32d9139e633383149cef505c8ab4e7381424d0c15d4e718d4e4532736d525216539ae14c81589ccb094c120821113962772731c83f0fe1398613e89fd1cbb272c1084a0180362802479c03f11e5396610081f903c534460e981c70421204e05088132b1129f653e8d109ca737348bc4e498d021b2472448138142204c0e5806b1055393e9ad8341235d39263718e43882a0b5434f8e429a1334249c64e438d5e38ce3ba86b49c5f20fc3cd4e278fb62782710ce1f22fe570270fc04b0191386648c86e69c1708b408b4e058856210c3574dff8672493a6fdc6812f7e1aba6fcca39019137b636495be938f04ac01342318462271a66bc68f0af23ad24f6c2290326078245ec8bd19ad07f635580210a6e10444f687b103fa0f4a6f3d1eb1861378619a83392441376e19a921a861b30cca4d8aec85730c3415c80269bb3403cb294cd3833a17aa65ac1fb041a045a27cccb506f60e1427c8cd29baf1af47d94dd1825e05ca6e6c335067249b26e2d697048533ce176950084630d0411844598cfa00e422c4cd799e62c041be8cd6934f1bac2cf40838106269a05cc035017136fe29b84669b0748f49688283251d3606144828f23f934261a091c49a0f1cbc18a44fb9a0e13ec7e04d079a12143c6834d77806a270a6baca050bd906863d381a09ad7025410245958b2a162a6b3c33b067a467a692cd25066a0c748d54d25a36e0ca498e419b8336065c0134d158d023bc2682c57913e1304e609847526d605fc8ec4c13a6c205fc8e74c0d917e587a254d11b25de12a49764113830e044a601c229110d2e068b18b8122e5021ebf780869803124c3d797f709dd2fde15a819b2b360b7a5cfc68b0cb52e663409760972b0efca3e4b918c7a008cbab48af8cfe22ba5c7c06b00ce08425c4c1370e6a0bea5b8c1bf04212dae2d0816b02b52d0e7d6832b1e8d2cde020864096672ccc59b91ed0ad6474259bc5530aaa475a599d6fd23e12caeb4d96a7074250f258dc0a904211c1e3838c6a8937127424d86cf0bd5260e34089832b092a5654a818102fa45c254ad06902fe411a011c0231529286e0118a1a8d43008c3504ab1804630324e4c02313912a6e01197a2951f008c7b04a8d8046304a545c0231fe5220e011888294df008c7554a5180463a1a521c02316d528f601193869477008cbbd4a39804651fa508c0232f3d2786011979293bb008c9e749d58046398a48dc0232f5922fe01194ee9147008caf240ef804603ba397c0230e5d221e011961a9057008c4f04131804604c2412c02313b9208601194b89027008ca2447bd8046544a3cec02329791ad601189d48d23008ca1046418046506231fc023282918f6011882a8423008c108459580465e7c3de45239646169c590446d88da148c60185b31801148e2df8bf688db2b2456585a71599119e3ba879a88bf008c0df941888bb008c54a846c83fb008c36689c88047008c23e802308ea07f4320906b1fbe190428b406380c60a7cabf440587d22552011c0231dbe07f2185d45b289d0816a2880351db1008e0fe80230c7e19041858fb7040a0c962d785c91601083e33086590d6507f6192820f1bc2119c0fe8b2b1bcd083e22184750809082e0c58b9883fb083c0fe864104150c9610781fd0c8211ec241840508ce3f7c105d55b15350816011863f0c82341c22b8d148047082cbcb845d0046119c759402380461174233845f1ce20d047f44023840a11741928023117e5cf42c0840488bb11741028023117e2ccc23d94f30b02117c6ff83411b7d11761028dec880b119c6f384811f6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d745db48d3aa0e542c3fc476fa596445c01b92d70cee022c078974b210a484c2a4824b0ede226496788630006068c73d918d158a15c40d892d901324b52291c52318c9195e32f86570d6511b623688d29683022c0789117259600dc2d68475259916b688b92d720d63584266894b259d081697a911b242e4bdc8c8820502fe002c7dc4523a04a30e41c08ad888db1524291846d05e616b45a08b488b5b16b469342c38c7a10e416148d391a6353c179846c808b01140de4be3a19e096422392212db648425e5d1970ade4c32589cc7b0a2a31f22d1c21f266505ae2d1859d02d6026255fc8190e6e27aa1bec2ed17960df455f4ac7958e2f8c1be8bec897f12fc5898d2307022b7a883c58d0b22151c30f8f3aa1ff08a44124ac5a59646342ad92d286f70dec56250fda1fa5dfa396cbcf08da1cb42d385bf0a462bc61728af0a1fb15942b092f2a1e31a0435486b2a1df12a4adf50d593d613b2837c9df05c100ce88d803323213fb634487db1ee91aa632a97be845f047c11740ffad361aa407f4b2fae1e31aa29fcf130a7e35e42d68b2e9fd70c946174f8796aa30d41f18c209ee307dc0ef4813ad4a204a5cfcd97173d0ae611d82b89ccf157473342b3864e0aca32dcd970cb5129627884a49ea708247a94ceb8c1a33aa514c5ff1451283eb2b8a0e8edb15c43b64b4d806e2d324ebcd9713ad30067f58f708e671ccc7f64bf78df23002072c0e517ed256e1cf895a9b2f41bc00e4c778bb215cc32b849f003e19642a247bd84a61ef221bcda7270108be21b822e96f315745bc463387ea18ca4eac2f318ed1da617b94ac83db00e40f646c38c1a1da2254c6c313a9128e25184a9260212bc88f4bc586760cf48de438d871a2f126bacc871b2e3212471c55f1f0d22a647188a8963b35d458e4f878aca3e1a869c58d0b2218842a350cfa5ee4b0c90b89c52321301660296549a434d848db857126e90dee690837a929b21f44a6508f8312580a5f9c33d064e48ba57acaf5164633d41c58bf295eb2bd4566c387070a2b3257acb0507222f6a47fcd6f0b922ca2322c36b250e272a1b3caf504720d9a265c4cb11fe1912593c4a5276e457425793a2894b12945934edd8aae3b749d65089a112448ca95911ea113422497784c72615422626084bb25e942169658259242541d685d8291247935d683a84b7097a4d9a2eec6310c5a17742c6426184c2321a513c5ef144e35d24fdd28713f541fe1c78d54967b0e241c38b3ca0fb11ec9ae5075a6e64d842619370a00728442d04b8d971a2c5e66d8b0506e62c5a66dc37d070e336a7f4ce33142e3baa7efc4ad26d92c769bc936509724dc2564c133042112fe25f8ac896232c447ef831d265e11d499c4b119fd211f423c831d26550dee58e837b16213fae120828505123a627d8cf3d098e3852589c39106f62c4a7b8d00304813d7685a84c7217d20be04480651fd51e2e417873f0f15355e851848125ed16de59185b71aad38e66078d6e99c716dc6ca492ba632338a0b0c161125535ae37585a08edf12d46b546098c121dbc2c84d519f62427c93e828724392a36a948d512a622cca1d3c40f074d26b60988a8c906720cc4d64cf99ee238e24d6c9ad0c892c9e5938cf91eb9315e62b91408def1bdc31e501f9896322a74bcc4d1d2d08c609d823096cf2d9c86a8c5ea00b1ddc5704dc195b22b946e0901e90f721ec188499d918a484c834828b23ed0e0e90a838324ed0c2e256830a918b23144ce8291051e41fa801cf1905063a827f6c3c30625360e7f690049b03360c6c09002a0bb030406180269f633ec4842828320e924064808c5ea0af0f0c51e50319b822b62601c40318060fea4f1d5f715c1266e0c6899a84ab095460f440b8816278a808cff7185d24be0b789fe829324bc23a814895c32b848088ae4a04b0e441bd8ad4a03f403456d850312a940661f18c42a0232b84844500f90321fd2806caeb0c162b6a6e0caeb07d22a9a5b3c3e707ca2d9a570c5af0b922b824cbc99708050a36120900d051a0a146e0500d8482374c1438ea0a01752dc85a4e7b80825d2c0ab4c65976a2af41be8bb097cf094c13c87bd84821ef22cac41317ce16524f6c9ed07f52fbe1108ad897cf39ec1304be595b631942d98c68964f4e8c67c914a833b06742f4494d8826272c013821102660dba3adcacd17e60df45f344bf97de0df45f244a5897e129425b91468c1316442c681c90bba18b22fec3971afe35bc2fe8b92872f2534304439393c21d6a1c6d0cf07260e141c68b26872730cc1cb839315f5401e88f92ef261a465c96289772611401697c847525dd400e90d927b050a4b427fed21725ee0cac9614ff3882208427f8d279212d3fb623e847925d535ce31f81310b192be657c8d729fd724d49c04e67805a399a7e3c6eb13963f1a7f4c47908fa49427efd25f24a93f76368863c9fb34b6c24090949fa73914929845c9f9344fc25a93e29b0b321c6c2975904c13f1e34d87849f8318942c84fbfa31e0d049744fbda5c24b6c23992dc9f6f1f5cac244a3895212ec251911c9ca719e4b9b436186c20ea25b4c10916d137360bf8181209930167298dcd066e479a57ac78106d52bbe103941b05c102a6054974894c32984240955b02910c361868aef071e3012577caef15e93ece2cb863c9ef73dec1544fb18522) (ReplayFast.packedGroup 6 0x14c635b808b00c6041c01987b5126a145c32b87971e061fec27742e585ca2f22236c7950a6d0e469f4928517fe12ac89a429b9d7e3b0425a84c7239908d63448a8f1f2100ce49a803284572e2c26f81db045500ce031803300825d2c0ad808900ca0a6c35b8b8b00c25e0432b8edf0116041c0878517072208d45f2439180ca3dac77584ef27ce208214dc0332e962e2c031808b021e010404493d50536103c41081c1085e203c421882e853700ccba58b8b00c6022c083810f00820224030888702b64f541d783a50ef221f414d8db51afa51f40e186592cf2161a11ac5830eae1d542548ef1046900ce76f839121e200cc35b808b0a625e3c23643918d6e104c1c890f10066018c28b8caf087e12a426a81990d2114c635b8797072112feb1786671ec50e461c890f100661adc04580632e1214c4bc784bf168114c6b84839121e200cc35b8063074a103c56f85170a6210fc254819909aa1e721c8c0332e120e44a5786cf1a1e172457f4391ae12022c35b8e3d21e200cc03184f106e2195c3cc839111fe10fc254819909aa246a298c5c91add0e4624e843f1ae2359459485a31a890dee6118ad307222eba019c6b727aa288c32b80330eaa14dc341942714321adc04587972f1e1e4c32b837b087e12a40cc8fb90d210deeba593d506f6353c913943129ca0f0c8898c6f184a313c1f392c88067163432b94d51446152401986b70f0e022c781843f0ede2f94b42974b00c6043c08380f10a620c5c18a95f702e2444c10880652eae16b41e5879c8edf00cc5f1437bacbe5d2cb72837b1b261dba511d74b27aa1adc34086571aba1acc3ba913f0cc2441c2c88f6104122a2c49f49b1adca1cac426c133025e3fcc189472d871a3c62367ccf7242646341a092d88d9751f42c345e19d72127a196d18d25b20cb495f44f584621752254c4a9223626c497944a98952130c262912289534c4c263912089432d3494f446d88da148cba9446d86f643fc631438587160e1456c443f9982292a031cedf095210fc207846d0116018c2f084a11499018e21f808b29b6288c03144a18d961b3c3ce97a480c7022c21f8bdd00c64bbc835847525f111b6045843f1c1603745ee872c85cb0b9417982e9194110fe236843f0f6a12846938b2e89435ad421f446d89521b1c340843f13161adc3ba87b51e7613d493084a12f02591c23644a1895210fc27a86c724c21a044c5877509420e9227acebd2282327a250c4130d0224d4ba58d5d17ae1acc3ce84a10d3e378221fd4af152e4224031921b109a10fc34184f4887f4bbc986843f066e096254bc68109e92136a57806325a23ccc42690ef2111213603192ef243619fc96883af074a1de40459261109a59dc88f80370f2e4c3421f844711d2226c49a974b053625848cb44f5aec2360a031cedf00c508163638eee80c713d4102914717d242240318d27149b5e3cbd285e080c708145f49089095213d4a6a8ab1228e293454b8289051e585c83d806324012fa6a3c84a8956351e4ba744f98fd25ed2115c40f171608ac5589508840b08146308bdd0115081627a808b09f208143da97ef103e20445f49426840b022c65a92612cee13e44d782292e962e2c07884f522aa53548a68d832ec21a0cb848cf708fa08128aac08b09f22f5e3408d5d2ec25fba27ccb2f0116498427a91551b0613e4bac8bd6a2ab13d48a6c47d259543fe96585672319364e909918d06524afa396cc9f095113d687f808b196a59dc930872d1dbe13d2396c22d135e364a27ac08b24c259dcba5893527aa43fc25483af074a1de427a829b0f2e195c78191472bee585cbf78d5d0e5a42228a3c7b52ec21a0484444f5a82e582464f956909ea42228a0c7b52c2e0b9a89fc755264943fe04590ff081e4984b3b822d135e314288ac40f0ff6445275cc6cb1d712ac60e08ab097bb038c7054a4994922f7428a8bda9bb7376c87150ffa27e1ed487f513f874a0ebc3bc808b27aa24d4ba5967724c20a6c32b879709523b7c78197091ade143c6b84929ac1224a287fcbcd2c2e3142874c7fb2ad206f26f0d43106dd0a6e209829a9bb71764a7b4033806600ec01b90e8949f45242599398949b29342858509149d33de6f0916d066e467a653c33f24412f3e3f493249643519c55e477f8ff61dfc0de487f864e0cf491642e599ee0b9465344f990fe13e427e475b9bb6465a14dc29b0eb60dba578c81b257d12a676f84a895973bfc1d244a9811643fc25491571596536c5114acb8952455c59790fe8953022c35b8cb50d0212a489f808b24c21adc87f87b52f02357421c8bcf0b5e17245658af1164144fe3408b2c89535e3c25486e4a24b1ad474f8020a1ff128c804475b808243fc73f44fd91de2b1c27e875a9f7f3efc90a511d825a2e2a88ace9f1231444e6128bb707162b6a867d19706824c323cac6d10d9a1e52589cb1314bd42b6421899e9a93340c53c85151a012f8ea458be3046308c46a45085a23e4c04259930897ff4fa489844f38a0a13cc5ff50258cae3cea7dccfb10c5d3c76bc08ae09cf7134cb5e96c09cef20fc3f94d4f88263c72693c7fb037a55a4b0b8e768bc317847054a7194e227ba660ccc12b5a448a494c9290c7933062568d2693ab42b4b0b44f78ff655a227acbcf09ee21fc4ea84f51981349e25a911a98cb5bb418c4bed95b6)) (q (ReplayFast.packedGroup 6 0x272c1b7430780360c1a302ca110a85107e996841e8bfb34342fa8cfc8be7181467f85f31a010b361cb82cd0bf91cc64078b2e879f50ac2d5425f84be2a841e7441f936e4ec42a693c8879f0f3c1e68731083d18463798bf88bf717f42fd861117452cc67188d1c965f205c40f86f68c0b18142fd8d16964f2c9c9934b29a1da12bc8e1487f90fe362a593cbf324e20c8c9a84a81902e207c41186f6909b213418a477f8efe3522279cbfb0c520df2252c4f309491dfe3bf8a8089e713cc936833f22f12c8e0e58df8834309e43de87a904a6090413c82771e6a1ef400c801b03412be657c8377071e31021bfca050bdd0de61bc837f07120dcc698437986fe348c1bc8d549643299405a8b62963b03cc4a5437f986633c41bf8cd4962f2c5c19c832123452c5e58b91ca9637006c7734b17863e4ca258ac9cd0fe11176011821108ba039c0134afd814a2c6a391c18d14dd11a60958a3c84b711a4235865f04b503aea07872301d611ba09ac1351a8d2bde1a28af695f32b54574837915a52b8e15481bc959f3a4c7ee941c952f3d7481d4a7f952e2b3c53f8b22959f0e3c1c38d5e949b293456784c5098e4de2567d13b098644e2564c7a907f12b1e32c93fc95630c9c19f91a0952f30cc67a8395160929fe1c48b4a949f29fc52784c31fbd2a360a881bf0046009a53fd36726f212ac9b745b78b6e17247ac45af962e0c942e485af06e62c522decaf929be16fc2de8b30949f4d94258935e949b4d9c9b284c92261280e7b086711406400a525d0c106824142511d31b246e0cac9b449c9818a3a0a179c2f320fa42d214ac28f052a41ca4d1cc330b7a171458249a18ff65c924ced6731785262e85d817d236d003681b800d2139224e1cd8893049126266e68cde929b12ac982493581120c5247fc60d176d231611d88c48b632f6461985b117b5238e34e8f44870b4f64471838525d123164e48374905f486c84d829325a10316062899d118a41823c0c6852a591d2e3c0836c8e8b16342c885971fa91a9e36686d10d21198e3a5864b0e8917de463839a885b0cf49ab4381a7ea2fd4bc043758f261e3435a89e1196d06f6433970b18e62b843bb9647037a17c439d837522ea3dac3cd83810cae210c79d842d15ca2b642878662885b172403d811b217d0dd63ab85752ec218520dec1bd10cd09cea1593f50b3a167c3538bf4837b06f434182732b8a1acc34f869d2e162b8463986150af2402c179c48108ea42da139c1bd0d062b8480883751b660d5413986b2837b219c7758f6b037a10b48ba978d105e06f4b858ae118e61ddc3cd8843080656c447f8ad915ca2b9c5758ae30a1e0bcc2fb840691ff172403d8c95218242f43df90be90fb1a14bb0482fa2ea3dac1c0438b864248421c0c37b1086246c1c08375905e0e2c1ba8ad4905f2af41bb8bb08f2b42b4570442d8cae1a0437186b30d363a7a1c0cad3175e0e0460f43919c9e48d21c2c337242906f60de886684e3022418b41bd87225294775955b070a0dec10786572b7e1fdc0de8b1d165e23fa0ded4a506f61e5443e810d020a3a440de8ad300f62eba0ded4a500424f5c4718b6701120c5417281bd04e241721c2c42d105e032a1bdc37b070a2c8247fc8e315fa172468048e3a7b24b22417c84321b10e460ac882f10ce195cadf87f7085a238c1c88685089e079c6e08e6d083b2d9c80843918cae56fc107901115c231cc9eb8533062a278c1aa90092e9e10741c848e3885a195cadf8bed0a46238c34286b30d3e57cc94e48e3930e11cc28b84d313c522a618a9469198510b611688430859221eb9f8c30905f20bc215884310cd21f61558794905f0aac29096b51526426a3cad0692166430419e90108eff14342848a7e8edf0f7c1f58d408e4727ac27345a3a2d6168c1948341255d13f647188a889e70cf465d44a59a124922239c98913421c8c9d784c122950df62528b2706fa293a166c2cd17350f061ac83c1042111c64d18b8088af1c04238437d898a454a0e4c1ff1ee1021e0ea81c90421011665c8d86806700cc01f93d51c021dbc2078087008a1dbc019907900ca022c0858f331e5611cc76f862e810f00cc83c80650116042c01f876f104e021c120841310461054207806109fa2f343bf8c0109e63f6c7c08acf158e0df422b8bdf17e20d142d296851ead13f6019907900ca022c085803f0ede209c0438413081e3ccc3bf8c0109fa3c623bfd66b0edf3b7c04580330216042483c88210ede1adc4218f9d085d1dbe019907900ca022c3bf810b1b051b2e01081d72fc90b9617281bc832f065c76c422b83a2071410841498caa5542097cca722d9043e9358ae6811304bc56440639fda1b9a019c06300661ed40a48089081e08acb148a1d01164f5449a974b00c2236408788250382167c2178843190d08ae044840f02920104031808b27aa24d4ba58e01020e043c11588251716056c0e181c1032610bc4078843075625346da86ca8b5b18fc0ad408980660524020877f0111052676f81488a632a34599856f1db905260a48c7285cb1fec21c41498d6e018c0458107006614c4bc7898b0b5a05243ab874f268a1dba0a4c5ad0d6e022c298978f00661ed4a6a879505ca1634a3481488f2b16b49a280632bd6145a3b7d06f037916b601987b513c50a6e43a90ab066a0a6a2d1d3bb241d) (q (ReplayFast.packedGroup 6 0x32a2624c7fb08721dbe627975118d50f867c38c490ede0fac1f04725858e016c3924e73a072003c8574c7d8ff6314c63e843905da30526aecde718a21292545c6b70cae06143408d5d204a1dd45454e6daac233ba732c81110321fc2730c3bf1981393e2a5856127810a2e145908296cb19e4ab9975e874f104c1d346a18d4211ba279c62909e611ca29cc53915312d4e5a98b6499cf4b8c97292db19ce4b7a721d20b18f92b1e1888313002a2b1a71ecec31ce6199c4264d419f2a52d2164c2c928512d4611c806f004d12765d78d4116a102ae055849c9c631a0428b947922fe13ba710c021139a39da49ac089126911ae2358bd69c0307741158c03102a20743f746df8cea1b7ca2194329a6f3b9c3dd4d3589862142692d0df20e60cac8544d1fabd63e2a49ac9351daa309a67dcd252751310e62183df16b12e167e490e096f7380408a4235902e203411a46038c060dcc5c246039a6e2dec3018d34995332a468f82ed19f5382e857907706564392300cc8b0c0231a268dd6492a160b043d785e6994b103cb7181e91e691bbe6528cf51a361bbc5ba4e01ac0204426ffc96310e23c02377c6f30ddd37e627d80da9bc312e48214c4996c632541f18c489b9b3fc493c906d05064202685c4c3095a4772515d5f714552bfe6858afe97531a245d448558ff621544814dc584ce57aa6c7cd8f14d137063fd8903082a18f26c7d5f5192d2f565ea8c929a0f40345724c61a20a45841a090f2984f318468340db984e30946058c2d01b63082591c0cb008e2c8a2a9c56b0aa64c4268ccb5b1af931c60e0815497532d6c3b043938d120e4a598d2ef0ace465a2fac5f516612e8e31a86390c76363a417c82f052b0a5483a46b18f2e1ac25b0c04702b51fe63de827e8beb31c471885f51a3117fe3fc8b6117262ea42ff8ba296df2dbc6194cffa61e156498a4cf799fe33dc199832f24e12ca659491be99d70c749aa4c0d981a3b9222fc20308bd3006b0a839097e305a460047f999d62fc2033c7f900cd36766cb906e9a9320346a44197804a065a366c5831b390636366818c938f08f44e34db384763aa26c5c69d1fa5361e0128f669ae308e47304a27940a289a6b2c2391c85357e0408e86937f26fc7734d558fbe3e3a6a7c68b1c41353611c8e6488bf07d422f4beb81462faa37ac3e70de9352640c90569937317c64d8c989a8f0e4473f93d69a8b0e4469493d694032804b0c4a6b983a29ac1778c989a8700d46e24d4187be2eca0f2c9fd03c934e640795489a635a2c6184a87861a34e41778a868c0318045b14d278ff63aac4814d238d924a6cacc4d1d8ff60b744814d0f94ca2df664882f718b117f60bf818120b504ce18a83130266543a16bcb7d1811063616b818c8be717cc2fe8d0e9a2f188c2a24327864e48424d1c9a31d5d34364ef82de884310849704cf7a4960cdc9c84391872233dc6868dff22e53436199833122f50e461c88bc5978a490c19f9170885b10b48228333066e4922684d52d018910b6822842d247933fe9ef935899fb50f42ea4cd58a3a4f4c6024cc799aa331a67bc335065e0cdc8e54b17962e58d2302c5770c09337e96492d9064e4afa66accd5233e0cc49744cd586660ce48c74b6f96de0e545554cc7a5924b6419f918c998302241884bf1a5622fc20a7c803029d32ee1068827281d1bf6b0c93f289d3503c27486fd08dd2ace55993068cdb19b41fe46a3a7ea1fe43514bcb97964c2265cca3313d6503a033c4e709d2019caa34ca7a8fa162a2aed30f2336157498a4ca1854e00ca544c1cd038220820b3c01502cd087610e821f15110be601a82f8993f0d6c1e1863c98eb46fc1a09384955b016c5564ba58a1e2e921a6d15d24d20d3495e4c63a43a21449794c6188220c42579c0652ead05760ae95571ad50976579825d05de498a620ca3305c613a2600c01d2e1a0b8a5ffc5650c5d2aee0328a82955b0b1c0c143e195760f842e58aac960f00bc03e49d793ae5a9a576cbff0902426251bcb07146e0bbc5764bffa12e11ec9754bf9853a2cb24ebd50713ad11aeb1d80e901da11aa5facf4b07a61eb418a49d793ae5d6432a972097e7434419590a6850f488493f828721452a360e58a8c97e336243008dac95e72bcc6638c7485170a2c141907297db0414b114be98f9e1f6c51d4be3a8e616425efd2e1261a0cf490d487b96fa5aba16cd6cf15360b6443d4bab83fe0dfa55dc5cb15752dfe1ec82da8edf1dbc5d583e116fd2f766b990d2942351f42c74605942218125edc7290e561d3c6a14bd9a5e24bdc2aa92f297af541c4f787f8954b5d942ab976c8bf75194552812702523c821cbc16528565a9a166c3970bf60b325e8d17d035e442a4ebd5072eb2275cbb882da96db0134ae3495d92ba5514984495d92ba446c25b911e84f709fc1d0827a8cb7196c10081f903bd269600d82fa86df2cbc0ad89cb02560dba1e5c35906b60f2c4dd82109257103c208816192562db44d281608d475a6c13b86a300ce13ba495c9a512562db2519c0e714652f3654787030c792f26ab286629763019c2764b8190224aaa5b3c80f22b10fbea9783ee95032a042d04b4d96863a9a5a5d347095e44ba43fc87f1a992d060e781c304212cce19d833d23ad2cbe0098bd08d371a6c5454605af9e176c7d98604879708441e58270936f) (ReplayFast.packedGroup 6 0x17b42f98df8822f219c3c9878d010641ac01986ad0d560a7c15282a702060304019808113f631440849645136203340ab896907f607744948cfb0e2617d49da8475274503360608033010200849e892991fd5020e019886700fe0a9404080e3010602c408481170f1a033400f80251b0e35ac27284ed0ff6360a066c867022e020c08480330d5a5914355807f010205743b282e31882417404f97cb2bc2028424b8cbb197226fc40c89f90ff65094a7d85370e5622dc0b080cd19cd0576041802128be05720cbc9d913ce276c9c98cf282bb00cc11e82a5054e285467d89d282af02c404b81d72cc9045e4338033054e3bac01982a710ce59143558083022e0574040807f0212055c013866b0d5a3dac8ba97ef06a613947d5879b107e065c4df85e52901065e010866f0cd608ec2d081ff07aa065c0ee95a51411065e1fe802082bb08f43b281579ed65f2a08bc033054a038c03f80830212007c0588d8710ce02043568025022e5fbc66184e4822f207c4fa8abe8107038c0198867054e59dc9308cb5022e08a404181571ed600cc433967724c232d407181170452020c0ab8025003e0a9404097ef09ca3eac299815d0a76330a0aeccb50d5a1aac35a835301c6045c114828101e22834a9184930c6213cc2ff850302ba50bc1a64157804a1ab43c6879302ae0d4c4f08eb91419055e0128bdb13d5020e07181170452084c4338033054e0a7c930929d196a1ab4b2286ab054a020414080830eca125c50681970a7e26644b585370e5218c40ab837511de11cc3fd8ac51b0925ae4338033054e591414f9261253a038c08b821301061d9424b8a0d24c200cc43382a71ed65fbc272896b18e514fe01982a710ce5914356829f24c24a7407181170426020c3b28497196a1aac4c68033054e0a9443386ab2c8a1ab414f95eb24c24a7407181170426020c3b28497141a065c11489f70a6e1e4c3948631150211cc29f49f780661d940718117045259143398403083a0e44b9f8bcc933300cc3b28497196a26367198a171ed5065e24b95be8107263401081970dae384467987e9010627da0cbc0d113b6065c844498d9332282a041c083131933ce01083d701a21bcc6794d85a59621449094d5ba5ae4b2c9099117259e00f44a54d378d3a435257ccaf91fc5347e965921325aa4b642b588508e4b1a5c3924cf5a74a4e6425893a2981b130c8884c03a5ee21449104bb1a6c64d942a69376973b20448074b858d0238ccb8a4a6d8d3a3f0a447c88f14d92c162b684c30bf129ce31e835b1535204e169881294a35a9c5d8827e946329cc2e68bb8937b0194afd49af86be09e2471cb8f1ce122fe06f8a308e8b1ab4710405390ce014c35687910f323dd2029c86700a6093c3c88745022a53f46ac804711c6008477b8229117e03044d78a51138e314443f8fea91c73e5c08a474580a6219c356844f0f321aac14e9645160a008458a88e30e8a107428b95eb137a3f642698b851891238e010844f008e04342fd80c1037e3c8428b86eb2bd6238c4de4b0580a62bec3a2805310ce1ab4227964511b2100c1fc87a90f3a1fecbab8aec95f7075c2fd4a61901e356a10fcafb160a087c67a474584522dea161cb53027e2372029c8670d5a1e443cc8f7510ce1e641d086ad0d5659140298021053a0a8c1b88b150586045473e95f3083a145caf58bcd02363fdc71e84708587008435686ab162a5914aad8a6129fa356460682c31ab210745ce87bb2e4a34dc3a28c7c979b40ac6f392e694c313c4082810d0a2e57ac5308dd108e2379c6544a618a2e57ac20e80d71fb21fec6f38c2708e126f657689ad8f9a26862e488dc933743b425a91c28f9b31643e68c908f6727640cbc2ed13cd014e0cb8053086f08b45bd405380a6065c08a95f316f6145c11483f90f52219c3ce84d91e39014e0cb82a3086e08b4b2281111b4e1ecc0298187190e23c464247b3abe639da21bc1972be6300c130c1f916f5065e0cb964510cd065eaad829d032e098435586ad0f221e6421b87b3058708a416147b3853a065c13086ab0d5a1e443cc84372ab65c044d086b4886f556c082810d0a2e57ac21b81dd0f6638c43eb8bcc8f671644bc68f6528161e9c4d689bc886f145cb8086b50ff60ffe26c8aec84c3065c7b7826129fa35641ff8229018603040ee89af1b16549c21b43ff87520a741fc83ff077e347c6c243ff87f20984a7e83a9032e556ca11835b190a16444d08ecc84c30ea47b78da7020a098406180c113963802130c29d021a04141d483f9078209820cbc29d07f6100c06180c1032e0e846d38dbb1396300c79480e11335065e20182292ab60a8c14e83a90d561ab43c88799032e0b0e74687ba832f100c06082292ab6531c2c883fb0326145c79095eb0586065c3998f5317221fec5764197832e3b4c3d98ea50a8a366c53089f28587499416140cd87fe5c0406680a11da539de34286af1ec2321a71ec86715c20e84a3484349ba3330442681930f5a38f41e94c7598ea4912281cdd10a0614146484dd198d2143c635417380da05ca57dc221044e2bea654cc2f1846309476d8c349933172c08d4a2b94563742621c58b0b5524ee40c893b2ad1307660e8c5f05da32625eec2ed18b12d66306860087c30f84b834b578b2234443758bdc96a72d4c5ac43ed96ae310c1f64b7396e6)))) (q (q (ReplayFast.packedGroup 6 0x4b2a24dcc571a3d125e010892f27d510de40f882717023fb45ce43e1806a5a6448e418dac0e063431e43d594a601dc56943cb9dc656ccb8d43ab8a16309203cca5300f22eba1c9c90d03c90d4e7728a82860f0f2c42642fb8cb2195418382fa869b1f9c1c940438102010c1529766864b1fdcb03978c85170a2ca47430fa5aa463488b92cb257e25dc96c42cf8ff6545457642cd8c7a09863d187a5141907960f28aa684ab1de4aec41fd8e32047c40541e58b922d8a0cec033037905563638f0c81bb00840ab822d081e037432081e5022201fc01940dd82aa00840ab822d0402037406f80e3030e4f844e3812d033a58041308c512e9610bc48c9645101a17fc1e883e1271505560108157045a103c5bd803300fe07940aa86410ce6447409480e30935065e0198118830b07642fd4113820a117c790410798e6055c11681850d6e210c21781970066055c1168151020e075c08941978d6e05542998e82820f00cc0ab822d081e041c0a883ab030e210c0888afb085d05762e48aea82af01040238436804b005c012815a820f05440a9822d081e061c088845f01823972041cc0b04aa2eba040c0330102219c35688fb0105036e17694f51365020e0418be50106036c01988672c8a0a7c15383551ff204d2041c083020e00cc03f8a6d01b6219cb22815d02ae089c5f7415dac8a2b9462c89e319b5055e019829f0106145caf58867054e055c5708c730b921ddcb238ad115ce26d4575415780660a7c04185172bd6219cb2289a0822f30441768d7a820f00cc14f80830a2e57ac08588672c8a041c4d6843e820f1b9c08b8083020e219c41f95bf1c623eac5474117a706055c0418517104e26e42728107022e042c10180af006618bc10488671abe14cc0ae85390c520b3467c415d90ce020c085803300fe5e2c080843482af020c28b8827137213941018117021600cc43382a71c223cec6af853309c63baa08bc0330106042c43386ad0d560a9c11d81170c5e5b140ab8db30d923b244138fe882af3f3c71f8e2a822f08ec019829f0106145c43386ad0d5601fc04082a7061e045c0ab89f91ed5055e08592910ff610fa08bc033010201fc14f88670d561ab40418517061e08ecaf580db0216591415282cf118a3eac35a8197087e453c85583371bcd036e041810b0066219c35686ab053e01fc04082a702ae036c08b815d03fa0c3e5369203059d07f60ae823b10ea36cc3b98ec90e9a3dac35a415d8c5e386cb6284af1ef9045e06d8083021600cc03f82a5054e0a0408b82410c5e386c7508efd1e320b1c25787271efa016c5368f76822f036c041815700660a7caf582a710ce042cb228117135a5d4a08bc6e701b6020c0ab8033054e219c35586ad0216401408b8875149a135476680210d69045e41f8fa481b7020c0ab84cd00660a9c152829f10ce1aac356810b2c8a01fc14080f101b6045cbab8fab1ac205743c981fd061e4494665430f81e231246ad41fd8c5e386c75097111df90576041886701b600cc14f82a7054a042cb22828101e231249099117253e522c0dd411781b6020c019829f054e0a94085828101e2045a06dc15703fa036c41396c51371036e019828102ba0a9c14f88670d561ab4041808100fe042c0ab81fd01b621442a4823b059e20644f584d51ed627e439488b71761036e11d84cd01e218bc8988035059e1be426a935f129602e49b3886313a2226406d8246859f08ec4dc88c5015a1b4ca91887b13de009c3ba87ad061e14f20fec15d0476020c0ab8033099a0a9c43386ab0d5a042c03f80f12eae3eac6b081fd0c5e44c49af86b5006a252c0cb936683fb00cc1408c0f10a1057611d808302ae133401982a7054a219c35586ad021601fc0788ea121f648dc01b815d2eae3eac6b086b52476252c92081979d9236ca0aec033054e0a94baa41578a2e020a08bc157022e4ad423a92b2822f045c324867f22624a349ae92cb01261c920abd23908ea48da08bc1bb222e44c48869133007a1a5c55640db8cfa19fc9b440cda8f20df2041c0cd0106219c83592611e390336639803310ce033406d96451ea2040c01988670d5a0a7c06d874f1b3a1d5415280b1054e03343c68117012e0424041906b2c8a07f41388e971f7a379c5888cac822f042408180332c8a01fc040867328ca023459b911d13f600943aa8583082a20740ab892b19a63e9c7b68f9f1e3e2dcc5d2860281b70334041803310ce0a7c15282a718a200ccb2281030212036c08b8eb50065045e1eb80b1013e588405086730806265c04b8c05107e379c49a86ef06aa0c9206dc0332c8a036c0519621014219cc6288d5d254a3014986921b24f6465c9808bfd18622d546178c25059e1b0a06dc0210066035c3b240cd8212040c041803310ce1ab4b2286ab053e01fc15282a70502030462880cd01b6045c216815d082a379c799415d804227fc7f5411798a203044b481dd038a5974602821f032e040c0608109016200cc03f876513fe361c298858f093631f49818f1281b71edc3c380db12d207741fa8c052b22379c871930d2436465c5e4845881b720fc0108e21162a10b4a9b85f116b636cc74d8a0101b503360418c5102060304084906b0066219c35686ab053e0a9404082a70f1a1e4c4fd81170e9a36744d880cd0f421d540ab896903ba07143e9892919f6) (q (ReplayFast.packedGroup 6 0x1abc34d893e8b6f2a0cb4f805f00c234421c9c1e7072516d61a085f88a4b07943008b592929032602380c885cf130c4a642cba5824ba419092c8856707643fb428d99be0c6c199800a82eb3cfc2ac8f3682c32c2c173828d0412208c20a840f02c205d4b4385a1169e093c775417585ce5a1c12081612ab618bc05882cb0166225c4a1889911ce2244482867f007a0b9c0ec82fd051a207440a8203056614940058fad02ea0ecc78796f92d8a40b43f88fff0bde18ac22a45258cfe00f42ac8525067a2d0a292c7172e56598c3db862d0ba216d429242b3aab618bc05882cb05ce076417e828d20363d6c19582b3090232846f742b39f463d6c1208f85068a2c3a0b0c28d1e7e0584aad8bfe82c302c4aad82fd02c20b2c74985b71e2a3c7c77c82b308a23cf22dbc28d1e7d05861468f3f0162556c17e8f1505ce0764aad862f007a08fc208840f074e3c7c55188971286206c3db816085cf02c4aad82fd0c5e0a342db8e95059600f41738f3f1e2a3ce42b5832b154617e444b84ab12863cbc40d95410f863c7a173cb0b051a0b9caad8fa701620bf47af9027102a20743f98e930dce3c2481087c10e590b9e20a840f0f9a556c31785b701623a541658815051a20743f982fd0c160b9c61a460b8c0e182c428472d8482104420a82c7076632c22dbc28129760e9e140803313210b9e208840f189a2d32146d67d0b6e104c2078cbd051a02042db81bc851b16dc20993ed0482105420783a70f2e1cb414682e71e323c546e4834503022b0a396c5b700650e9e2db83a7082a103c173872c8b6f392c749841327da090440e8411102a208c20787310b6e370478c8ef91e2a3c7c1d98345186d16de725824104a6020415445af8b5e16da398ce930406103c0eb8996829b00ec0a694e9088d1c9e3448be88def39b4680418d814a0632094c12918e11bbe02983ae8dbb430419590a48d8705f45bc46499502082437b43078e5e0c1a323c7550c4a162a301c817101e1ef44d745a3901e0d6c613452d90860e7c915445f8e2e3e32158d61714a10a0e398859c84c71fec507425b8d3e0312121c29d0a7902e60b889d680df0d0c1cc400f8cfa00bc19b82930491002e007845f001611f49a6400fa1621dbc005d2c700de4a2432492330506090c9a9800b112202ccbaf93372ab644ba005c0b9268e003c324923304864d4c33c806f25120a0c485889d120a02ec99f82ad2d2a134c99b92af007a1afcb1c82b1225e001c00594a30306174412d864f0b2614b49a785d926a2157c69a40b9817244bc324923300de4a2413180b30d85098e05c912f001e01bc944864924660a0c448889d01764cfcaad93370c0608ce0858aba8173090c9a98649246601bc9448283006a5d7c448889911d6218c4c0400f8c9248cc12193530cf201bc944828304c644bc007975f11322254431894704664d1c6eb80b8846701bc94482c7255e5a5499f823308ea4cda185c679061602ca131c06f25120b1c95780a104c65b848584263aab64cdc1318477267d098e324923300de4a24aad9337016622544a382c7255e0b1412193530cf20a0cb4a93470dba12b417782ed14b604347618c4f176e590c6dd424380de4a241218263058a0b1cb0892ae84c701bc94485a30c9248cc13193370166224444e82831ed202ec99f8b990552014c29045a38c9248cc037928904c64cdc0598891113a242c1218283021600fcb7592af058e02ec4b9933f1ac24d1a131cebb0487090c2d193372f7201bc94497452162015c3249233050646b40be94cb160e191c42b889d28061ae41318013255e0b14aee45a380de4a2432492330166120444c84752162218c99f8d610e4d090e078852080df1c9485886ef225e4b1c3249233006a0a4403788990486168c99b8685089e46b419a8bf9264101be39290b100de11ec99f406f90c61c94858806f0edf120c9a6406f80de1a7c2d1933708de5d6496386ef225e1c9485880f30c9248cc7b482ad2eb6136c9a38a2f01724d4c259971513064d443bb8b2b2f3218f45308b9e8e4f44bc3249233268e2d2c05c4725853e00ca377c5a30d87556c99b45a38b460a7c30145a38902168a324c8b5266e5354301c4812161168e01990b0893b17644f7445f9dbe4cda1fbc8d900be004422f81cb10410a861508052878b2104b5a412f9f7e359c097435f971e5e52172c40f0ff62104172835f093a27943d4872f06ae2694770435f85ca210420787fb06be1b2428c83f313ca1ea4313863d057e0d6c00f8c2685cb24641f982e486bf1fec16e8bbc85cb1fec55e835f1d5614641728bad081e24648c294d910822ebcabd87e90fae041c0f2813f14e6168c16383f686bf00cc5d987fb033a0dc41af8bb521d21b24a0e93f12d6e07945e083db0c0604521afc2530482246488a822d10821f5c1af88e3078a2f9a301c4f1176a23fc4aa449d97865ad45238bc110722ecca6c81e5031212746668bb6878b0f1478b45f5812a133cad995a68be72ac4b1b91bc872b2b7c1ca8b3d20fd0e56619839519e117b61e783a88bcb008441f86ab0d5a2c522a9c80f22cd14fe5998c748a7b1a145964533a83a14ca29dd1d51a16474c25891cc80e30ea403883ae8a7309843f745338152078227bc4f70edd14c6b36951b0f461fba279d519088d138e5ec855319fd128696b91170942) (ReplayFast.packedGroup 6 0x36e74c80931e325c0c78a81611c2a016c04b87870f2e3cfc1958719127215242264097812659c478c4093adce024c1b88eea8127104c207852301263a64b73837100b609041298413081e0aa4ae595590afe1d54b558e571e722e3419a817f1605024e02d86850412104c411840f00a23b7cb5c8dc91e2a0604aac84531cae15e418f85a11179016e02d80931e3e207478f80b102c20bf404b8f470866036c7b64093812609041298411104e03d428c814705fa053440a8117110226920a6c2fd048210442098ef91c2a3c540b083b3012e395c21994d51e3237241a2817b1619051e31780b1095e269440a94791e5d03d6208841501ea02c40b0940105fa025c08bc2410822104c21981171df2051c78a41178866045c77d80db1df9045e1208411082a5b2c16385291e8503d6049862f103a3ec2049c0930482094c2078c4901e9024e049805b0c5e090420881fb0406104c20a8f1f1df25abc79795991d260af415d8f3d1c2a1aec333801f0cee0c6478a814d068a3c640b181df022e07920b1c411081e093c1d38e9907c22d941f49018829b1044209840f186e30e41ed83dd0be9024e049814d02c6395c2198f1929aa37240bd8ada829b024c02d824103f6080c20a80970162077c0f293e5022d024e02d862f081e05840a683a702c63a6470a89950126226443195a7034626420b1c16304810536120805b029a058e1638d3e829b5c0c120841108263c7c78a8433028f0ecc78c83450636333a08bc98d1cad03d620a840f1831016e02d84cf082a103c07a80970162269448140f580b62074219805b099e02c417e94d501ea397c06d8e5a81eb103c20a88dd01ea05ec06d8dce81eb103c20a88dd02fa374a06dc40f082a23741208413068a045c61c405b899e18bc72b803b00b6036c70a82fd012e3c5444684331e7e535478c867b0ae2383476b8dc881b718bc05888951f61016e2678e5707ae090420981630162269402d81471e2a05342198f1929aa0c7c1a28dc901b603d453a414d9cae051c78a86130c5d051e3178411081e5a14b5c8f3702ea3cfc090867b286623944a18147029a5574b95414786820ce474c84331e31016e0b180b1134a395c317840f00b63cf40d581792d0a3cdc10e814682f3395c3178f1502f2184e74c83290e9209620bccf151cae090420984331e320c7c0bc8af688670a8cb35405b80b6058e70a8e95012d016e72b81ab082a07ec10486c91df21a04317803b086609040b1885d10ca218c474889928663cfcb5c8f15023e211402d80571e563724bb080430502265474c44cf82c226bc70a84cf1e7a184c44ac62f098a12bc79c8f2f0fda3452309c9af082a07ec10484cf1e7a1b2477c81611c2a18bc54e8e990cfe0e9c01b82471132218c0b181a32d01133e31789af153a3a6433f83a702c2385401b8247112a251c09d8411082a103c26386131df25abc79783e12aba133a309c67f006e091c44c88e7130a131c44a894710c6224448581bb0c26058a4d7c161103b269440ac81d102a208c2078dc0934b02045bb41b383660792440c161012d184e10b84c7289658e41de81632e36184c4188a2d1102593a06dc413082a103c64e8cd101b633724d0c57920c506ce0d991c921ea06d48f742738746240a07fc27301fd2666538950a932f0a8cade41b3932e06cc0d79164932f45140d8938e8593048416447498ace18ba36fc7490ca21b7a4c8c411273a3c7a4c6c1af1e3d1d2633a87492a9626124c1c02b1a6525de15194a492d7401443349558ce2273454787f4929b1cac703494b8cea095c4b044bf98ee15cc2298013002a12fa125c679121e226c12549358a9231ca497c0a128b924ae19a82931dd924a644c8871000a068cb4f490d8c4a188c55047dd8fba18c21fbc3f72bf514aebe9852a91ff15ccac94257912e250c44c803906821c5c12b845e91c705845b4418d841a06322c2c04f0b0906160b0818487ef05841fb48c58972303245bc161164520ae0b0882a8b47207c2d148b1903a352213ec27d0cc208e432a8d0d04ed223e0e5816116e103ae4f580ea86eb1a0c1ba487b850234221b7c04715190096012836e90eb08a44ff485784763922405c023137d0b66b6882d88bf705842fd47f18d062312166c83f0eee0b323e1c3a11aa51dbe3aa978c85830af41608aef15f91cc6027857b2aad1c8e02983a48e434c3490d92ef25a20cdc2fc46c98d923944391448d891a1cc48eb460b821616da266c6e716b6378c39080ca891b1a1447d8011116a1234aad903321ee417c3b7847b0906476c8f38e4514da182c26691e1129647ca29ac535140d1dbe07880f50a42479a398c48d0902417a370c79d03791ae61408032891b3b7c8eb848d08fa479a246c48d1dbe475a246c08100660a04152829f054e45ec8cf9183237a02cc448889d02ce50e424691db00b61a5c05d8a770d720b141a183452312002c63283bf150e46a4447448d80660a948bd919f053e460c059889111d6020400e8e8f00ca2bcc6b0906b0d3a2a0c8f084cd21ee025418184af091a47cc35d8681170a1b82396c03f24cd1a6e18e800a8c57134cb6f460b80e63a3c3059403116a5ce477786e7002200543628dbb1dfe1e7441f91bd133e06046138ee72f422b4a305c48123ad18066a588b109de205cbfc45ef88ca18522e8c6812c66))) (q (ReplayFast.packedGroup 6 0x24fc8008423055a3f9c4c0847b1bf924fe358902f0c6e25f47eb97b90d1655f445a848d0a923b4480484b320525e6480e852703da24247d788f71a5624fa4c0c971084525f6257900892e30204290493f81363c4249cd43701351ac649c893f1da2108c31d80431bfa1ac47eb955b055a391c800802b163a3d0249ccfe7127e3b4434389391c8e507c7eb847729aa37f249ccfe7127e3b4449c8dfd08ee22d47eb495588ee3f9a49fc93f1fae1ac624086b0891312b424449478522091a49fc93f2ab6391a49fc6b1127e11ec7f3493f8d62108c1569001145e3d02358cdfd0d62391c49ccedf1fae239e26390088d631ac480088e7205212c480448e780b6108a358c42302161cb212cc6b10fbe0962462c7bf0ac2206a460d0bf2176130481d421d8c3e087245ec31112e20c4a011c0231c89110659c84411735228e0198aec8d231a44b5b4895930e4022441c42f11825dbc440c5310be91fe6826919d293a26723dec5ad0082011c088455d8102014c35b43df87be423a2abc7bd0ff219c44ef86d48aab15742ab91990aaa123243ac7fb05be240a42ec7f715921fba0cfc19f23d21232422cf07108a1234194800a908b0cac4d543bb83120eea413d09324264b64017867d143e0924969889728d2250c5784825903a581a2abc55d0aae15bc988460ba1364c348cb921b260e19f4733405b80b6182a391c05b0e450b0602d82c09047016c4aa45ad80b616b2377c05b0ddd1c9e02d87268b6f016c2db45d180b61742410c05b1511207602d8afc8543016c150434d80b60d32089c05b02250a0e02d828286bf016c1af449780b6125a029c05b00a5205602d8afa9017016c5c247f180b629ca350c05b0d410c1e02d83068783016c1e047b580b62a2a3cec05b1cc11d2602d8f648e5f016c7bd472580b62d5a236c05b08d91c7e02d8cc08e33016c64f436f80b60dba302c05b0c091c1e02d8b4088d3016c234470580b6280a370c05b1a21117602d845c8dbf016c665437580b60dd2138c05b04e11b2602d87f08d4f016c35345e180b6178235ac05b1ae5022602d8088810f016c043469180b621d211ac05b046908ae02d822a8c83016c75c406380b6018a31fc05b1d3d18f602d8ecc8c5f016c6aa461380b63c82307c05b1edd17d602d8ee08b87016c79a45a980b6389a298c05b171d14a602d8b908a33016c6b8402380b6008a27bc05b1435133e02d8a9a896f016c40544a780b62a3a219c05b1105105602d8a428827016c51e441180b628ea207c05b1471101602d89e087bb016c4ee40ef80b603ba1edc05b0e5d04c602d81308797016c41243b780b620821d9c05b0f390eb602d86b4874f016c4e7431b80b61a4218cc05b0c810c3602d863e8617016c31e421180b6084217ec2fd0b86338a17ecb3f0b522ce216ac05b05aa286a175c33523490b3619b848c85730ae4ad142cba5ce446426392da857b5d843dd42bb80b61b82146c8e300650a265db807b15b5096602d8cc50fa61ac2120c05b053a43ba10ecbd70a2d08363568dbe84131e1c35b42038c1e10120fdc83f0eaa016c3bb879b0102014a0efc05b114506ee3f787a70a6106ae261825882f3016c17582e114dd05d619f84c70f821b7a0b1c05b0d021e4c3c686ab151e285c7aa414d80b61a0c26b87e7252224fc36286912e2904d646293b909564f0a07bc0f708f611d486140f7a6fa12048624009801246fcaad8009237e43b407b8edf20a503de09a917301ee47240a6972f231d05360a684832389053600491bf1132218c44888eb01ee472409a9173006a11ec8e082ad1302470a09ac009116a46fa004c00909021c948294009a31e12048298009054e1ed409a4009801204d623a91c0801312048299181231e46bc144813522e602cc448889d029a002407b91c909ca1ed434e835502c60b1c8c381751c0a534c604830b238505d63568a8682c7463c24090530f6a46bc0b186ad0619058e34e8e05231e0024481414da3020b14af580bb20d6470209ac48129aa414a048c2992a590026040905300e604d402d809101ee47248e281151ab253f425384b9238646fcb2c897d001104d607b91c9012211ec8e08481237e0ab4aad899a812302448df80810902414a048cc6b231e03dc8e48081029a556c73e81e521da414c34287050ff603c456d88b511f601ec8b980132ebe2edc33c8a2f113206ec8e18863230e0b5c4cc89ef18121b4c4c182430d3e432468d8aa904ce02448d785f1076e04d20a6d18f01ee1c1c8e440f7a31e05340b18179238a463c0a68a5b01ee43b40ba80ca82f305348c781630a4105d663586e705ee536462741639bda386427b4161810204520a6c14d20a65d148df8161238e131425b90ed238a042c2904161829a414cba294791652016c0a69053010216da0a6c05b231e05343fd868b11f60044010847b238243c4adf8ee70dce0b346dd414d890246fa0a3c0350cf20f2a08bc7972c8103d69688d211c85036e14682ca81270aec56782d52c59016e207841500b6240c049405b8102016c10681fb0d0a1c7a04bc0810231024e0498f190866036c3c3809681b7036c72b8e9901263c6407a8f3f2d723c541948797186503d674c80db1cae0d0433e80931e32104c2078569074e116444c889704ae21c44a18f372d0a3c5408f9675287e1e1c6e482a70759) (q (ReplayFast.packedGroup 6 0x51740f84035884604f4385883b059200d442984c3279a248c47288af28661d9c54e8884806b00acaad8710805700ac211813d0e1600d441d807b0ece1efc2eb88b510a501ee03d85010ac20be44938923124a226c4a48963131e4f2c46281f10f722e5441b40358056108c09e870b006a214c19f820984121d9a19fc03510a6159401b8675098e111c474889b01621aec2dc807b0a022584a288885065615dc49c4209890211d441e8043081900d603d8501097e15cc2dc80350d261d9a01ac63b060623f444d8865096a01ec280803512c25a3430b888480f701ec429820910760cfc2c08885129622d43b3433f80f6214c104883b0a9e3954487889b0d261d9c4b0898f110a5cf40f8420989924dfa03dc0370af500ae01588e700f506b62ec8d7e80f7108c01581ad0dca01ec45a83bd0d7a287419f8209055a3f8476f847b1be508260d6820900550cfe75b8ff51cea0be419f8960877b01ec37281ad0056108c1de8fef1caa243c484889b12420be47fa9543116a39d44b08eb6877b01ec01586390c6a0ab424e94f30a2e12542248d79077a5a842c543bd8c7218d430f83bc8893145c5fb94f30c2a369c1418449134d127631b863919020ab422dc6370c6a1854c0043bd9b4a1b646d04209899218d43718d6e816f18ec31a8ba30a5e363203dc07b0dca3eec28b84d31f6a11eca6a8dde80f71b947dd81ad0056108c756900909923f2c03d8fc5093a176478280b71122242c1de83b104123d3477a845b2bee1cc626985168413108c756802b035a1b947dd900900f63f142648fcb016e225c4a185d90c6e18d440d86d91b5102de4b094511cd20cac2bb80b71e9901ee2648fcb006a18dc72a852b121e241c1258e6911362444195833d2ebe3d347c982810256076c10486390c6a173c03d8b8b1bbd1b9601584b520111b8e31b86390c6a35e42978d7e8d7b15cca79461783461cc20d6c4230a920b240d685651d1211347e541ad8a9200ac21186170aca1b8caa1812d035a3eecbe48667165e58ba0d6c5490c761af425a830311d625140d68ead2c3a53347c941ad860623f444d867503591b8e2a485650ad253cc7344617acf6159449f457b898e53c2268c6390c6a35e2248c63b0c721342245c4b5098e3eea164c5610845025604a863b0c6e12ccbe0898c805704f42488fd1059204f42488fd1091600ac23d8fe4891704f421185690ac23a2caa19022805704f42488fd1055a3fec01582c99bee1a1409e84912cf23f42015c095027a12447e884230c7618dc342802b091623e442589231caa405c2bd86171d1500ae09e86850056108c31b84b3116a112c22790231d963a2c2b9817d06820b2480b4617931a5f84811457b8af65fb2248c13d084619ec2b2871d1ff611d47f28d61090237da17cc4c927990b96782809b1f7504f64c8891705f204f4211868105ca124433d85650e3a38ec2558605090222bc6db94d51c11181631b863511c2239447589230136260430b44918d0218dc31a8e251cd23f2c25985612f8e23f447c889b1246185c3db84511d5a19f4371865705022472172c423027a0be44c886bb28f2124430286e51c4a11ec6ef94d528ae37b41728eac8dcb11d430246bb8e22265442946059f6a2654714449193361a048bf8991122e0be409e84230c7618dc4ce8605133238947e280950a9e395448488f709221aec3724999884626444ca8998933b39a44ca8e0293371f843734999827a12044b88db6932b19ec2b2871c93230be4a3c85b91f7625c42408de8922f0be4a3c813d122e108a4c6c6370c6a12ccbe149178c7218d42b489171c5a1a04adf8ce122fe1b146dd8e1307661e1c04d8e1d11f2244e0bf89130b9d260670987b72c99245e2b48981122e3eea4c3c98711c9245e34086e72b7e45fc3db86c51b76175c1d987871fea3dfca2b8339122e3e6a4c0c9810cf61c724c0c0951301261e0d897dc93031a0431d86370dce56fc8bf87b70d761b146dd84910f0e0ecc47c8f7312860ce433142f9884604f4a3c82f902761a2c31c97392cf222d44c095bf0dce36ec36283b3107e267c54a8ea306722c024c0c3411302116414090f09303225c4a1957d0a923bbc37387b70cc61e1c6dd42f985f25ee470142f98d1618ec31b88b5089e39d472695bf21e2025433e86bb0502124417c88fc8baf18dc31a85d7098a15acb58471d895e5f1c47a871c92fb11d47f049598e2220ec2628852927f153c7e24939816e20da38ac7152f91245e31c8635035e05fc2e7891700091ac633e825685cb00d4172433f9136249a172cf051f763e4c49c8958827b51e43738ebb05ca21ac19f813d16be39a219fc6370c7218d46418ce919150b96358833f021637b437386350a2e541c49f87cd1922305c8c282e900a60b9249fc4811b950cfe75d85b910a6108c19f856b0ab215c441d85012d0e221219fcded0f72026c47c89231096250c21186e70f6e3954280893f1076515cb4381f1110a0cfc33187870ba124fe31b86350956185a358cded0d621b9c49f96df2a0e032c4aad4d9120524fe065886b8c6e18d480f46b18a4221aa211c6b1205e24fc7238ded1e225f3421186b1205e24fc7238f411d763f5c4c08dfd052211dc4ca8fe7112218ac475809b200124fe49f9001130237f44be8fd712aa1ac481784231876134c00c8e4492fb) (ReplayFast.packedGroup 6 0xa8428b8852854300d415082c909164022164c85309a63ed423d80811bbd0a862908852852f36ac2e28b4483a7132480441adaab23ed202cc6c71de2135c3e787e90fb600840ef85df0d820fbc26a85a880971b1c786802a808755640154035805600d470180432ab23892021c4751c52012c0218e3a8097016423a8e29006a380c388802b0c7618d42c1804b1c120134046815b039e0c3426d8d8c809700d4701802b0b06016423a8e29088600f414b804a80b311d471480351c061c44015863b0c6a15242af854d1c7638dcb6b87290b325f247168829011a390402c87068087157c2408db70542010c01e8e0880b312b426d8d68806b016471680351c4a06b43884059806a389401d80590a9200ac0848e4103a6053471d41d3806a38942559008806b01642a4802b0c7618e431a857f0af21a3c71d8e370a4e241c484891111ee00d4716897f1c8259e46db817d0b9e1e1c3938f4e806b00ac3478711055a59e401a4059826e389401d80591c76158c16482a103a50b2609b804b1c490a8601586830e2235840218e2d1c1212ac08488af0c0a390209bc9f1005501660158059084e389202cc56700b2389401d81371b6e0a5c0e942858d124a4414242979c4a1c44579863b0c6a0a5c72081091c5a134c6c6429780561f9c142c75f1e7604f6362831a826f01642408e2480b3109c01540359b6e11ec714402b80b253cc0158137027a390402c8035084615241428e370ae638ec14b8e2d055a38a423d8edf1b6d0a160158137050a380c2118637054214ac70442a1916a0162142d6a100b104deaad805880f75a1c7f04059884601ec02c81372fbd07c6023926680b3016409bc481026d01660f8807b005604f421186370c6a38947e88fcb0f7e016448f828480b300ac7128423027a3f4403d8fcb0f7e07c431b863500b20a16bec861a80b3108c09e8fd100f63f2c14b8fbb0056389409b81f1124e249444d896300b22a7486581d7077901662118847006a04f47e8807b1f960a5c7dd81370c7618d473480591f6a134c2c88d8c80b318ec31c805908c61a54327942d0e860d0419c87871d5a265c7b9413783e201ec015813d084604dc7128fd11f96377c14282970e5a3eea14bc4b1299d0a1609b807b076d04de2118565026d017e030805f111d04de09b81f1003a01ec09e8423050a408c6f982971d0a2a74762803d02123fd405190cb03ae06fc0e587f71f520f2c3e0833d02a2344a14bc13d00f6408c01a803b02123fd40518e7b12f90a1609b8035027a108c142803b05c637dc01f84751fca358402197bb1ff63b2c14084ab0b690a1609b8035027a108c14b8e8b1bee2a7476588f3194211d47798f891fca0a1419b8d610bf212ac7fd4297884600d419f82e3123e00f4475848908ea0a5c6de8a9d1b850a5e14b8eb71ac23ac214bca9d008639ba09bc42303e201ec01a802b027a390471d8db7098615ac9e682f9123e00f442388eb1c12122471682971c1e124409b41f180f607c41508319006a04f41644319805602046db41f183e201ec01a802b027a108c31c84811c4a3f447e58e69021a04143df8047061a056c18c945f0226497424b8c88877b1d0475643b7afbe108a171c67b05c50cfe26193cc8593042c164900885f3108c33d802b027a390471d82e3898613cc9e641f1827601ec09e863509fa16440f8817d1ade0a8404082c99be6130c6fb42a1806a00ac712810b1bbd07c631a8b3880f700d421186370c7218d403d81f105420b8c73485690592042c6ef817d16722d142978b3e85930b24065807a85cb028c05082e485c70a84b43807a854301ec0f882a11cd2061401a42a1884607c449f8fc51caa24144af890f10e604f47e8867500f600d4090943b1f260a8422f943f0f12377c7b982a702163af44d442a183e201ec211834106723ab47b9925705425292164c423027a07c47e8807b03ba3e4c3e086370c6a322c3118c9483e307c401a82c9090237a423a87311bc90b26240813d1bee092e256900883e300d402d807b806a00ac09e84231c82389403d8e03007615c40848e2d035b12040d68db683a711d47144109891223d422a407b805601ec704802b009600ac2118565021238dc09e8e410cea328470e8789066e074c47088e511d6250c24487470e2a38b20e9c02b084600f42b2813d1c8200d422a8e2d035b11d409bcd611c51042601e802b027a390421185591caa092c19b8e1d090232846db407b80565354025c4811b6d00d6211804b0ad222140158711009600d4211854f2d0e1402025c03500561c4409e870b084601ec429804b0212140472a8909120a23dc4af95930b022214a1d81f1125e07743dc809b2cb216e2084c03500561c4403d88ff10a501ee01a8423027a1c2c33a802b0e2218dc31a807b0ece00f409b85010212111c47088eb091206b42dc4109826e140408484810b6e20f2084c4ad0b725a4c335865f0bb2528c17a80e32f061b842408109107904de01e86371caa14ac125888506560cf441b946103e101ee03d8481107901ee0158711009208dc01a8423027a1c2c33a8637153a221403d85010592068c0e981c703ba0edc0f887c10eda20dc09b802705c602842dc87b9095a358a164c2372012042625685b901462fc40818109006604c43b2407b809218dc72a8905091e257c2dc943b0146))))) (q (q (q (ReplayFast.packedGroup 6 0x6b202ec05d012a000c015857d025a01a404d81cb21cd01a6001802b0afa1ca42a18099003a04b4b368047006e02745198027016e01a42af807a8137000c015857d0e52150c04c80470136027c0df80c68137000c015857d0e52150c01b863504221664b438fe10abe31ea04cc12d008e555c36581bf039641740c3816f0421025600188850132025401b8e6f1576000a02ec03700060174737809b1576017404a409b80ba22140018099821602562408dbc80db1a0c02f405d8902017202fc69d0d5d017604c823f00be026c02e405f8102000c0238037005620f46f28683021a041434e830d0d5e1acc3cb82a92eb60e5cae08b5080bb00f401b80030056007402f883d1bca1a740368a6d2eae37a40848df7012a3b2402e406d803201b202fc0372bf6019402f840c80db0074ac4806d0036011c0df81cb08b9017e00194352c1e017cafd409b800615342af85011be2404c04094352fad026601580992cfa1d9a04cc099013604de2408dc2813700dc001810b013226f47584099acfa00aa04ac7270f9e0c6a02ec9e90d065c5409e867080971a0c8bf86a9046a0c6cb8a4037806a00dc23a8852806f00dc04094392dc2000a022c003111a00aa01bc03508ea11ec6ef403580561a3ca0f8003800618dc31a8045036218dc31a80451b3218dc31a8045000600d46bf84c5006e01740254037806e18dc31a863b008a364426986391b3e000c015897d0aea116a02ec04500ba00ac31b86351afe2d1c0b5404b8c6e18d431d8045050a3642022c63b0c6a02646b486391af2025402585f100ba00dc0158739100a1ffc09b804509b2026cac5942b1a7a34b40d7861f1b120f8c3e4897511920eec1808d00835f00ac01b805d009618e431a80991af2011431d8d6909b2026c09b8d6f0c621f7454c87a7035e26ea04dc5750bb6165c3ee830a808b18ec31a80991ad2284c025805d0056026c2ba85db1ade18c43ee81b513f201120dac6350c7235e418581af8eee011204dc1370c7618d404c8d690c7235e46a584ef040e5e0404d41378c6a026431d8d690c7235e402580370bb2134c30a8c7e813718d463f4099806e145c01a8003098e012c01b802b0132124c26984d70135026601a8003098e12bc015814d1ff50256025805d006e000c015863b0c7218d45c98ba1172e270455a8445173615d42e68ba70eae185421a85ef09a62eaa025c05d03ca012c09b9009000600d401584c502d602547d48493179d012e02e804b000600d431d8635172e35a459a8099098a05047424137809600d40d781b51d0902660258003088618ec31a80b70b12363202ec05d013202548044099809601740f3802b0c6e18d434487e90dd23edc36395790411017601581370fce1b5c2f8873900ba202440286370ffe18d404c8dad0f8a25ec4ab87091b51026601581370c42026209bc1370c6a0a143108e39006e000c0f68034850b00dc00180350c6e18d46bf81ed895e131c7fd84d3013711d47f2404b806e145c142804b052e05ac0158035000612bc2638ffb0fce234431881ed0136076c010868919ca0dfc2328600852f18d471c828583da012c01586390c6a160c2be816b0bce17a440b81ff2c1a35e20f6c04b005618dc31a81ed0b0608260b58d7e83db18dc31a8d99000606c62228d7e82d7000c01a84af098a3fd204cc7e70509012e0b5804b012a18ec31a8d69006e13540b5804b012a026401581b12cda178c18d85bc836300dc269816b0096025426880990c6e18d42ce86150b3e205c0ff85eb052e366204cc16b0096025401b802b0c6e18d42be84d10132134c2ce859f102e07fc2f58d7e813305ac0258095013105de3f38e9c82d700ac2c18003013600dc09b84d309aa00ac7938583000600d40b58615101e205c366834d004205dc26385bc82ef00dc26a8003005618dc31a90170d06153432484931b3104de28b8036813718e431a8d79088a365204cc63b0c6a35a204ac003006a131c2629022806f00dc4428003090211d441e840d00b302044de4037806a000c01b86370c6a025438584c700b220ec2b689872e3101660018567005601642808575006a000c04a870b098e19dc31b871d0b7217646b64095805601642808729000600d431c8635013215d404a96dd0b721e1c3cb84af2f8e20d447c85671225026601a8003088618dc31a8959107615b40d88619124623944578208812b1b1cb17801f0131016601a80030056156c293884b11ca2614385868900b21f9c80484af1de216e202cc0030ab6149c4848921088600d431b863512b25f0c41d400380560164001868f0896500cb3c8017012a1e5c3c9878d0e9e190450681bc812b0164a01801700561a3c68286390c6a1abc6dd869d0506320a001c02b00b21a3c01a81ed012a3cc40018ffb0fd205dc94886c5063636ea001c02b2ab239d42138ff5036218dc31a84c91dbe37a4079800310c2218c49188990c325cbc2a486931d6d02560159559012a109c1648e84812b00ac31d8427026e15242bc80952026149c48488f70606026c81185071e1507b601580590d1e556401a8427116a112c682854905420b2431b8e751f363adc0f68fee854318dc7628e851f5207b4809405980561a0c1508fcb10a600d41719009099201647e842e3806a0a847e58fbb059312cc80442a180560a840a68fd08543) (ReplayFast.packedGroup 6 0xdc403194d924ba025403894bb00c65364b5a8a930a422f7a04acc2314a630bc1788c25069e30a2049c2d30a3101fe1fa881d05a638d404387ee80e3018c03f809300e20564118407180e20fd4a3e80950a9253dc45e942b17c1025603883f528fa0254a6c809b0c8e314a04dd4d900c601c41eb83f505fe51f49fb809b012a024c11180b111aa2324323809e8163106cab38acc813729645328a5714c64404ab34095812602c404d809518f502c603883f50a9202c4a3e8231116a52a412690e3002a196468b40b1a9b253dc45a83af0d9d026ea6c809b18a60256049862500e20fd4a6c838d075e025204dd4d9071a024c03883d72ace2354464809b013e0ebc196409f87ea311c1eb82ff28fa51b49fb8c78813701c404983f50c4a3f0445a8ca704610256367832d116a2842049c06329b2294c5d7837b012600cc56983af2a99024e03883d729b2308c0318a5300f62ebc3db8787012655ec0198ad300ea41348519065213e15bc331956512c1024e41f807107ae5364611806314a601ec617956711b624cc3f787a7185a30c486d8c2480f730bc2f883ab2ac101c603d957b00c653641bd80710162024c0978c2314a62ebc6178ad328e201d446d8869152603ea049c06300ff5364b5a4071a9b201ecabd806303ce1894b5a807080f749746394071825e06a2032d21b232e2acc986406380ca01ec08280c1021608a4a6c807f012622343aa806303ae06fc186802120ba0dbc298807115c5018e03f80930ea21d54031809500ca01ec08280c1018608a4a6c8c0704e2026c1d483af013e0844115818f004256d482e826d136d027e03f80930eaa025431791028137019403d807f01261d643aa810b037a223408597788127018c03f809500ca01ec08280c10186042c11494d90fee502c03483f5038a08ac04d80931d6653b4a5295690caa3534ae9409ba816041408580530e461bbc1ac89cb1dfe20fc6cb87a70b29024e03d8065020a018c04a87f7045607141fa80692816549c06080c3021608a4a6c80930cc2199c32c866f283a1d2437589cb2ad22c2443d871f0e5e21142d8409380f6019408580930379026601c81fc812701ec060806301860194082822900d201fc08593ff2ab61c92031c07f0a920254032807b29b21edc6f6967f0d522d6c0318ebb0a2e541c2c881050182030c085822903ae06fc08980211a9a272c3918d450e5e03146f38523104d018e032807b16b601fc04a80c101861fa403181550eaa1d6401084371896507c0498fc70225024e11495b700c6024c3c1908c812705540318b5b0d521e142c4859717d901fe04a806500f6041411494d90f7a18cc03f967f2ba22d6c13880930fd208d45d4868900420262049cded01361fecab484fd1c8501fea6c809300ca01ec06080c3020a02543fb822b04521ef403f86eb17c1026e11890e3185101fe32e8237047a01fc229823121c627ca049c22900ca01ec08287bd0216536444680930cba08f4337807f0ec236e404d8523074a364c4e9409b804208f411c8259244d024e03d80c32b2e223404a82290c66019408287bd01825364642883f0ea61d3404d8195031e07144fe8beb0a8a56d441187f5012609d4657853b017e2e0c19d97731bce2a9204dc74d0ea6019403d8105045202543de81e30fa6026628b809793d60c6a04ac06500f6041406080c303ba189437080210dd616aca6c806500f6042c0ee81d90c4a030c01080c1020a1b8437589cb0452071c04a80970fa21e5c44681c7037a1cbc923831a812f1c8c2a98e2f0b5502560108105021637b43ea87e72cfe1bf43548b5b02661c8c23889e92ad235343978de7018a148c70b8bd28117390c3e685bf11b9021678e886680ff1ecc068407b845202045bd406580ca0582036c4a308423112034c1d70565019603480c300ca040c06f94031c8a1eea034c229012d019611480e3032e04642058069038a077403f80e30182030c1148765074e04c4274815f00c901a603f80e30182030c114802111c606441d38ca309d2188c032d48105ea197cb48405d8fd21f8c3f683f516b62a4c02284510d1a59fc45a95c3200e45fc00a8412808b199490d8d7d219d010e3bf8a791a061da46774037a6f648fc195931e806b0e84613402b8d06101433840038056000c01a8045026d00ae001805d1b96010c02e800300ca375419a817f006e00ac01a85670c7218d41479653113224542e7878700d9019601b869d00561a0c3cb86ae800700dc0328003007e02040424037808600d42b380370006103402e8de5021623cc774806900f63de404582a51e5a3ac419a8929016501ee01b805d19423792034c03700ba3794021817f19423de202ec481006b00dc001802b006a59447da4035800600d4429805d0466377a02ec035008a3ab4015804302fa01743cb8f7305260cd43c386390c6a594c44c8915126a173a02ec06d0055010e001802b00ba010cb288e68808701740218003039601ec015404380ba000c058802b0c6e07bc02180a3013e028433981d9018201a42f4955905ca3eec78288fd1156319c4358a63191e32341da8972808700ac021807baab2214c2fd8002808701ec0018047005618ec31a81d703b200841b796690b5a010c7e288531f96136c2a58d8c80f700dc0d6802a80d300ac394857d0a8600dc001840f0b32)) (q (ReplayFast.packedGroup 6 0x74a6c87f72a4e01fc45a83f51676240c74a806080d3312c2a34061a1c6068caba84a1072a28441b5404580c201140348063003a01c4021807f00ba5364481851d27a64c2c9689309223e13246fa4061808a1fdc03d8041039a0704031801d00c2059c519406180c2084203dc0450fee07340e083f500d2018c00e8071008601fc02e94d91206068c03d80e7010e22d4ad58b3b0952195432c95d3015e35f41ee8495287a194c6fa84e30941021e0098281280612a424d407b808a1fdc0e681c107ea01a4a93806300ba5364481804300e201ec027804d0952023c397407b839a070404d95ab010e01ec397409b8caa1964ae98d7d0c8a0f72047c0710086017402287f72a4e021c031801d00fe5364481828100f6013c24d407b938e1912022c07b0fae1f8c0228063003a1a040ef860f22fe18fc40587770ee61b1c29080ea810f07340e0882102da1cba03dcb81008a018c043807b0d021a747108dfa80f713b427381f127c10116031805d29b2240c02180710502068c02295b907ea1144b0895dd18120e14047851f27a6421490d8d43223d011602e806329b2240c03882810f6e2d6c28e93d3261a01ec2a484511afa011490d92c50cfa206c4b2889b048901ee031851d00ba536448193d326124c345ad8dc725de15ac22880451851017602e804300e201ec40f881128161bec5c0809d0136575c4b382670a6634641b4409b80f6010c3fd870100c653647b58b092df64f4c968407b813601ea04ec7a920b1026e02e804300e25764133952716ce0fd4755407b90ce01ec1fa805d00e2018c00e883f099e01fc31f8eab0eee0594469979d07ea3aac02e807100c653643db81a30532215c34082df040207e404d81e11a9e03ea04dc0630a42075c227809a80ff20fc29c407b80ba1fdc354805d0fee01c43a2971480bb021c03d84eb00ba1894311804300c653649e9807f0d26027403286a916b61144346865a813b01246f1967f1d9e0f6473282de80ff10b4b939301090e309203dc6232992541c182405d80c60174b7d863d03aa1f643f286230a2e541caf58bd708d6166c03f405d8fda07741fa86250c4657a4182805d0d2601968ab900880bb018c0ed83d70086536466a972700f5010e03194d90162030c07683f500ba021caf480430fca1f649e980652e4e1fec3f88a66808701740768043013a02dc058807129b2502c08481f910be0b82084c1e1053a5812043c0630a41019602180ed07ea0f5c06180b100e20a0403194d90f6e068c032921b28fa433c099807b94a601ec611405d80c6536448180c3016e02c402e8a932436433c7f1405d81da02dca6c83a900c6240c1fa80c301620174118947d06b60d642d08c430c7a021c26e851c80bb02dc7f1404381da0fd406180b7016253643f187d70086207c3f8805d04620ea43c185d480bb03b41fa807100c6536414e8d268087018c29080ed013a18fc37687d700c653643f18dc10fda1b5c1eb973900ba257402140ed813a02c40f38625016e321204ec0b100c6536408983f503ba04c404e80ed28fa042409b819f2ee904de70f858e8213044c1fa80ed28fa04c408481dd2a4e030c05b80b100c61edc0d1813724b204f428e947d040e136c2d285aa827b51f42aa8b1300c904de04e8e1e81db04c404e80631c3e03b2099c23124364b148cb8bcb1ca6419a076c0c3016203b4118811303ba0424038828100c61dfc290921b2612465c9778b05261503b609880c30162018ca6c89032e4e03b49e98b5c8263044c06180b7016201c403194d904560ea40b8835910aa13d2089c1090fee497406180b7016253641d489a308e224341e74109818602dc058807100c6536408981090fc63964098812f1fc504c642a83a88227018ca6c80c301621edc0d186230c4a1fb46f18b5b0a8a148454984a52e4e0192084c06329b2030c0588071050204245b38e590fe654dc25387a92d460abc43a812f1dde438c290877f2606040a084c0b700c6536406180b10f6e068c1fa87d703a2042418587f1022603ee2908a9301f6299cb9341139c3e0d842074109ae72018c3fd80b10f6e068c07d4103a61a465c97785b5243503ee29084cd1526031e962930d232e1db497740c3854601c205bc071016e018c00e86ad0d561e448bf83ac816f01c4031801d054e1ab435587910e920eb431285210ff6112cb9240b1816201c4031801d016e179435686ab0f22076c3a440b7816202dc92e8c84816f5a84038829d0162076ca0581cd07ea01a403194d9016e36ec16040b785ba240c2548d3a816301c405887d71bf61ab48bf83b2816302c40388dfb107e0e8405b80bf894e56fa030c0612bf502de5b387770c4a073c0e196d5086502c6bdc80b081674214986921b223e4c0433e83e0816351e40318a930a42081c45b845129b2026c0ed87d50fc202c4b938dc110fe04ac2d140b197be128c612409b86fa402204ac2ab1b5d01c687880710136076ca05819d006601a4a5d806329b202542a48151074a0ebc77f878711620aacb5a90a320ca42446bb9036812b01c404d81db00c6536404a83c5144a06ec04fc44d083d025604a807101360f5c01994bb00c653640588bbb18f6314c52f956711aa232404f8daf00ea2b7a058c071033a026c0ed94d9075e20fc0dd844d09c502560ce837100c6536404a409b833a) (q (ReplayFast.packedGroup 6 0x32054c281003205540ac8797084a043c054815702330a04107884d015708c480840a98a42018204ac281006602540a8406180aa0a04019801902aa05643cb8425021e0464145828100660564212820f0efe21342418dae80ab018400c82810066043c421953502aa10940af81370152057440c86fb0bea220427d80ab00220154bb7812903d25bec90d92c5232e4c0488f87970482394c117415d8502210c00c8155084a04dc1af815d076502a609b93f50152234a09bc137008606820aec20103fe206441282de82ab0a040ce4061850200cc0de82812a6a00640878843084a01841f8815f02d208040aa815c82d30a0400c842506bd057e39995df1101018600c8425050254d4087884305b201840aec797046101861408019084a210c087806103820d7a030c2d92a6a08e420081a100c208c446c979480c31e3c030874d0ea6277a0aac8d90ce617d4b03827c803300648d488432a920a04087879702b20a040aa869f2f2a0e0446c812f1fd50556140803307060a1c808812f2bf2020a0a8ca53183e30bc60582d11861020e19e83268033210c21781f500320f345fa946919862b8200cc2810066043c8d4815902a20e0c3cb88432a92006415d862702aa4d0404140198502043c00c8033235205640a883830f2e210caa4815d2b024994041c673025e07940418bd082bb210c21781f703ea20641e89469086a0a0408784572e620a04451401982a246a40ac8797108610bc11682132a92006446c8169025e055437695812bd629ec1c985f118625c7461741558066210c15d86271f9905468d481590f2e210caa4979511b204bc80840a98d460fcc0549507026f09e42e183c917cd02a636980a9078e2202015c78d0c8200aa087c1370a4205440fc8137003a043c140803302aa083c54982950d0e34dc3594155826e043c1408033073e2754456828115260a2c34394e705790546421842f291204dc087828100661fec15d8bbd2a0e2bbc4124137821e0a04019884301c65e3c116811902221e5c2178109294a0c1c40a8137202104f609e80b1149504f68349577208d04de7c1887d2f41043e14080331086043cb8f813527a6056414a410f826e0a043fd813d0a3610e408785c9182e0ba4648413d826e0a0428d8843027a10941cf87fb006632940828151061624ec13b85c3038a22fa0a8c8170c0639c40088882827b10bc116851e826f0e7c140803318a205643cb828b115a2cb4a4982fb2ed60aac6924135ae3e147a099c3b103461edc1f183fd212904c697a88ed25d904b66f69568822f0a3c19a96528227014c15441098ff603d404083ff0a2d03ee04682290f7903d6040963f2e6203ec08b8db92e62145c37c80f481f70204b98963f1022207c029879a81eb1a64408963f041a53ca076c9b7074900fe01f976681d7057464a40e7902e1ddc35040d181a2410423c903e81a3120c23d9150818f100c1c940b7a4324bfc97e80b72325030e1858a050bc102de4a592fa8167079c0d940b1866a0b32057c13519e9027633d974081371d54639409986b60d94154408f8fd61f4c3f488670ede31ca043cab9155e0e24555407f87420aa203dc2c501a2277a038d21d065e4b52036c7770759000e001893c80d3000c0f9406380062502030c7df0fa60c2a021c04300bb31cc3aa8866808b46448ca84ad2339010e02e806329b2240c02180450c4a01a46144043808a01840ed862500860e145b680da80d301a461785a7185501a6034804500c217c4021806329b201b4038943d185e294c6118c250a16101c43c8ad280e350ac694406d80d20114030862500ba199c3d1877b0e6e01b4adc8b2f057d01b6a1595f880d3011403081c3039e189431185f100ba010c0388063003a5f3c096890d0a8219643d0943d2b561cbc6fc804114661052030c0450c4a188c02e804300c6536448180610fda2d6c663877f185201a448685450f42348c00a801f1bc610ec5fd852100d901a6abe94f680c30184022862500c60174a6c890300861b3c3498521152603d49868339232d0186022806103ba0f5c031805d29b2240c2f8877f0dee1894031852129e64222030c06300e2010c02e80450c4a53644818cc70bca268a022c061008a010c031805d29b2240c367806900e20a040d1807b040a3aec3bf8521016501ee03080450086018c02e94d912061b3c034807b21c601fca3e9259185101fe022806300ba5364481806100861b3c3db81a30efe1484063406980c2011402e804300e2018c00e94d90fee01fc1fa89030d9e01a4043947d19f9021e0218061008a018c02e94d912061b3c2aa858b185101a6031801d00e21fdc1fa807f00d2048c189406980c20114021806300ba536400e807112061b3c03f87b703462c2496a92d92426463495f867d0ade0262030c04500ba010c0388063003a53643db81a300c201a43fb807f116a0fd4563890321c6021c2c88378810f4b2c96c918d0eda4afa034c8b500ba011403d80610086018ca6c80692cfe2b1c1878b8d11de143c290900680d30174031895480c3011402e806329b2018445a807b120601a203dd5b907ea58440f34069808a0184346804300c60074a6c967f2b8655d400a806924b201ec18b86671cd61d2a03dd0e31b620e541874069a8fa50f41b583670efa1b1c0344061808a0174021807100c6) (ReplayFast.packedGroup 6 0x2a4342800124f61a7c90d909b02f64b1418f811f050200b41a181251dda15a4986847b25f205745484125a58a000493d8239213602a41b8869f005a0d0c90d86790cfa4c2c98681630dce13e4584402da43605ec016831f023e0a0444f930d024a0924b8b864b26160c240a688bb261221c42b18f00824b1a141408897118e0e643c386ae8153000414c927a80034b1418f8371023e0a0412983450002426c154802d02f602a4436814b0a921a4cb924001a58a0d1418f811f05020a9490d8039113e4c3400095cb0af24c1c09294c31f3100061a2831f023e04ec97781a51122226444e88b310e20c243278265166205fc00041118bfa262a05ac0b503c903d60468b1f00b503be3f087d501de1a0420840ef8fc21f9c4b5879a81732d7c046805a81570dc409b9108803f0ccc198848c803702e4055868300361a7c9a2801f002a08e4357878d02ba4a6404440b980d602ac341801b2f2a1a7c13f801504721abc22987930f1a1d3c16a85790a6e01ec253864113be080436a81390f625a0a055c01528064d1449a82f302ca23c4838406b80d64042044cee705e501de05c816480d701dc14c80ab283607fc0fb829f06c61cbc035869f040e022451580ef062a19643338311136208e435789d72c863dac7f483bf056a0e440138c731d22054c20e40ef83ee081c0448363062226c4035941b0472275c1df82b50722013c01340ab80ee07dc07786830d3e081ca0d8299053e02ac07a86af2c8604440998d93024e161417941338ff613dc43a40f58d0601ac34f86af1dce5e0ca15815c81df506c03b8299053e02ac6f580f503ee081c08880ee81eb02dc89e80f3224e0cac87d40ef946a031e2e48a64816f1b7483440ab80ee0a64a0d80b7108a049c05540b780ee0a64a0d820703ee07fc34f8683016e005400f81271a9a364c3fd82df05aa1aba05bc68300ee0a7c14c806b2836081c0fb81ff0d3e08e43579643018e364c3fd837500f602dc1ee40c796c21614a2f946510561d549028c4d1d2102de02d8d9310aa417416140ab908a517c9eb4077806601da03dc68305aa1d3c03d82de80ef506c0de402983820734108400d8052003434288fb002e004c2908517021201dc43e8657165a26e43ba80ab093d02ce41f88d68157112c45a96792c4a272203bc0290a425914355851701c6042400680ef0d0a23ec00b8011089622d4b3c844f2ab613c422180772a0e3324af996e32d6e1b2410980ab0be215cc21a846f08d626e410e8493090a100c6df8391105a221c61284cb185d02ae47d80170026112c45a844f0a6a0c942ff840319ee221c059407795c200a42908685089659e4227955b0eee07ec03b85732be6168203bc5212c8a26b406389ed03cd01b62e487cc8053057c006c00d0d0a01b435786610eba1574290400d8f2e1a14b3c800d00a61482006c68517f200343cb806d01de23ec0148015089622d4b3c844f2ab65cc403082bb0ff201dc05b839280ef01843cb87870a9222c403b82312e51003634296790f2e23ec008975707663914009800d2c0e541c07a88b511f60054458844f015501de83290a313864242006c68511f60044bab83b31c8a3b9c34e87990f221e5c0368017089622d4b3c844f2ab60034338870507b61eb40fb8aef2be607242388c35184210bc07a8a5303ca2b4c03b8132801b1b44a8380f5072604bc2b985a1001a57cc1ea40f580c2014c139406d8d0a23ec00b801101ea1a74bab8ee700da1aba07ac68511f6005c07a8d050f2e1abc32f8283190d03d607a8685089623ec00980ef10ce20fc1d98a2111ae1e9424f40f581ea1482077c169017f02fc077416982d21a1447d801716b627a422586e702be591c3ba86c7144105a634288fb002e2d6c4f480110d3a3b9c3578777075a1b9a05fcdfb107e1e4405f415f916a1a14b3c8a9082bb5a9c16a89d682b30c2c1e1841282ab0cec19e848c82a32b2c1d74137866e1a6a094c0430dcd046672793bf0a9e4f1206fc165055102a644e88b31a5e582a04ad0f3239e131c8f2405b815246ec06f9171231a016c8d8811920a2556c04a90ea8233016c76f91b081bf016c45a91b08153016c8d880a90d16037c828811911f6004423d91b31dce17444cd899e8233016c8d884270151016e02d91bb01be046202dc05b02331204828405b91ce43ac08c91b700b602a609490eb237205448dd80a9201212cc10291b4815304dc054905082a304a487581d3237104de09490eb2372037c0e991ba8253556c8d891b9023246dc0949009095646d431591b301be11dc8284129a372556c8d891bb0986402208cc119236204a4aad90ea8253120c82880df237613048044119823246ec25c90088233037c23f905081bf5d1406f8971236d037e23e91b0815312048d84095945e11ec8da91b3055a402426091b680c30d4435b810f2e15015615b83f880330a0400c803300aa05543c8884300c20634087879701520aec16e8733012a081c07180df1c8a0212054c2812e6202a426e81090a3d02a614080332e49018602a82810032055408787970f22109403080a9023204a416d820f0212213404a4129908605e40ff8819006614a45764119803201541708155084a210c183810f0f2e0184140803302b2109404a8111102a046204ac28102b20252054c0a9280502de2b980b708f6)))) (q (q (ReplayFast.packedGroup 6 0x8c01d8ca11526008e012800101261fec0114093aab61eea011c1d7004206fc0e5836f2f96008a012c171004a075c33440258396011c08c81710f22011c0e5809f0066075c010840f01da599cb6a83a5004a09ec04980ff089a1eea076c7912b8e1a7c0764119840e16b204fc1710f2e2cbc0eb8021013e0a34029409f82e2011cb33815b1986075c54e95c703b2046404f8a7d164e190c17e409f808e599c0ec809e823305c4023966702b6330c0eb8a9d2b8e076443f811915fd05c602396670bda16ac0eb80471a722daa013c02704d2283a01ec3e503c900c6018803d20c9020e04193dc80e7057c039401f803e17ca0b7c01f178902ce3aa80b282d700bc4a34169811e422a048c6870121057e02a88dc82b3309c1b2815882af0c8419c916e82a71234005831f108904e605a8a6881cf1484000408b801a0002044c3fb00860fe2037cab9070e2e1a026c51f27a60002020cf49244d005e6f5813707164882008c041009e005c00880610ff6039c045804d00e65c9c09c86ad0d5601b464d8755029a273441f806f0766267c1bb80888273039c09c804d80c2039c02a804111ba1fec0268017002201b40a482a90d3e09fc60e814d10ee0154b9682ed1836171c3e6414d8ef21ab41d6414980a604ee3cb843d00ba0522045c0e702760154045414b870e317a09dc0e71a1e16ecbba41399632173403940e78ff6039c09688668267205c78d846906d504b6421899321ae246c1e1846881cf01040268061025a0aa434f87fb009e011c00b8013002209fc43386ad108646a4b2181f905be581c27b86db0616119c07386d309de04d4032412d81c201841d1815701f3363c07c972c824b2a4c00040aba2ea1aac1ba4037815600da08ac4732011025e3a7809680db01b4433410380da1edc038cc9716323174038974c80db1edc030806d111217245be8a65018f01c43e6406d818e01b42e48b7c80db01b400e80610ff61edc1d18843235210044b587b10615031e063806d80c21edc038964500d9038603080e10746219a070c055015301cc2e48d0e80df01bc52a4073ae662b9a02ac0610ff610e414e8071008601843fd84392ad204b48c2886709ee179435680551ac901c643380811b2e01843fd8439020655a40398aeb04d2038403882292dee02a4b5b407180c201c4b228ad915ca0794281820306e62b4a081c0612c8a01cc3fd843904d203846cb907117c202045758ad92012589c572860715ce089c3b5893112ae14244188691206253ac401870880e7316c03087fb087209acab48d97010201cc236805280e7020462d80610ff610e4134956901c2365c0399491199202a641584f72ab61ad42c8858d20ba19342ee84b7144101ce039810d045207dc3fd84392ad204b4006808502ca5a543bb8fd5112901ce04082290a06045477b811080e31fec0308a8515aa172461e406f98720bdc61f405980e24b92028c6d910621cfc02c896f0e12200402840598e7e201c40189370f150146a6e87c6807f219cb22839f00325c2a01dc4f12b06314201cc72b011e1d8a000c03b00023b7c84d400180de01648cb803f25a200e4986803b0d1e01cc9ff80010e560144154869f0ce202a498385790d1e268466b947d0d4e023c12f40a980e601bc01f805105521a7c968805924364ffc8cb817f00724c342a88121125619e498581632e29014601c930d00760144128406f80763b7c0de803f80763b7c84d8039261a1e5c347847b029900ee02c91972e4a00ec0bf8033054e4b4201dc0a9243600e498686832e4a01648cb92ef00762cc409292d10eb600fc437814b1f32047c98392c528d2360c35284e50b3228641b6403f912e04e40d2403980de5c9435c803900de4bbc02c9197026615a439c81030902426c6c18081054e00fc84487b512b900e603792ef0266486c33e8059232e0d0401c85690e724b443c4817f0902426c09d872108b2224c44c88971b0621c448a894309ca5f54331859307d2443c2e7413b80de4bbc24086b9213501be76f8133243619f402c919706821ce484d817d02764b44417884f0f122b0444b860b0002231c0379468827701648cb81332436426c342817d0cfa0d042b4813b051611ec22c8eed25f2095c08f869d260e4b143579469219201fc32b413b853a04ec3c38780827701648cb817d0266486c33e8341007215a4361930717124b1408f8dff2ce904ce45a80a9a9aa5c9202cc02d116a0162016c133260e00b42a6854b01524bba016c133260e486c016930902a64b440af8169261a1c5c33e878902761d1c84d89650082020476f889b25de06946c182812ecd05a60b48059a5de11d497c848100b2426a0b4c02d2612160c34197ec82bf0cdc18e832f261a4b1497086830b0625320a9cca12e4a00b4054d543261100b6b5080a90059053602f92f8805b5a84b9292d1029a5a84099921b005a0c7496293ed285613946c1402d81025a849778133260e486c2f8802d2f65053690d96a125de17c40999307261a1c5c0a692d1066e1e2409d84992136257498180410102499a0a6cca12d425c9209dc67d066e1e24b30800e82672874b928081026504e61408b2d1b0104ceb9289bd1b0504969778ca10902426a054cca12e4900b61fb895c80034b1418f811f02760a0484d817b0152486c00092ef0cfe2cc4776400186e2) (q (ReplayFast.packedGroup 6 0x161c6fd8b5b0d524e0ca3c81fb04c2194c0a28e20807702fc64290f101024ffc08480ab007602fc084804b2f1e1b9c41f8eff133e16ba01dc5171bda02fc071950701f6016c09480bf190a5e3c36b84f1042a054c07a803b05da184203cc00d0be202b2032c6d90986101c62f405780f23264049402f8ff60002003c07d000e260a016c6852eed0076b50800e8033003c14094e71dbe0a2c140853c801f00640008061053a1cec00e802d274a402436c8057001e010c5358c1d02c2077426f400f80ae17c401693a50002018439d9009005e4aec35f801d00320a6492a829d26c20a7c866800f1122242c0f28065229205840798b212a0632ac4968d3129320f7c51a406580ca0004804802d274a018400c829d26c20a7c0658d59230a589c26f822d02ce103c4b44065803a00640008061053e433414e80dd26c1015e0009009005a00740308019053a4e8c08a805700860794065860d230a1f3202bc02d0002045405780a3274a018439d90090db2007400c829d26c20a7c5358c1d2c4e137c4b48166805b00b49d1802f2576000403080190532495414e9361053e4334007889112161cec80486e728f2010c9cc81e5019225cc306918517b900b6000806100320a74016402f9bda007460480af003a000460480651d86028400c8061053249549cc829f219a4e94517829d26c200bc0c0806102be59146dd402f8be20074000806100320a749b0873b053e5f5c0b38a4515a203f451a400f82d6003c33c93a700964e9200ec001003a0064030829f219a0a749b0818100021fec0fc82df00aa0064030829f219a0a749b0829924aa28d407991491026473c19a8ad2803b0064000806104ce0a7c866829d26c20604000806100e6590c57c40198002018414087fb252e027c92a8085058a57ac16e82e103f2081c07480a5003202fc09d82a72962433402b802f03061a5c7229394803357ac16280df003a495494b828100024d84154906b272a02ec450889d1172224408b91cf00220064080932f19b24e82042c00100c2027c06f801d0ff6240c08782a9022603e4b2188430d5607dc0fc80850056503cb6041138002018439d809f01be240c0878a4526c2105c92a8281274e0cdc33e8245112e231c3c485c90735043e0008061013e037c48183a301f1037e040811302760aa204fc2a50d0e037c04f8ce12749037e8668687252e00043fd92bb05ba0b1ca768001229205842e9409f85321b5c74a809e81bb240c0c0815e813f0b5c032409180aa307203cd62715b500b607786e680471cc4179401f80aa379a00cc12b138e20745bf4015829a0182009c0190d0e0244bcb93fd2b5610ac2148e8100260054407880d03ea07dc1b6801f114a39e415f401f87a60c4400f8fe2803346a41d18019005a0184bcb812f073e006401680df18e61634a34803f19420e8c00c802d01be1e1c03c8c730a92008c0879014804702fc82690a12146424484a9097138a05d48328977206d006642180192a92023200cd1a9005a006429683a31086552404f8022803346a401680df17c6041c06e85210031041e01094648033006412791a880330064016c13b235100668d48107073e0e8c6768061003229240164107820e46a406f83a3073e19a4a34808d0b0e00640114107a7ae21fc4ad8a930746027c08340dfa35200341d1803f01bd05a60b497b52115021e0008111177101be5b78087071e01ba0b9c48308f64daa0a1c6ab0f2604ec11d86a704190506a8f814102862dd20b8c0a90001059e866817b239d055e804804b217e059c00690b5098612b485e81572171059e85d90bf118212f425c90bd2d1242d20abc177001a1a0c8048f5d20765b0c0518199063622345484153811a2adc02d414d874603320a2c7132af20fe2098c3ed0f52107202fc68500bd04962e58ada81bf018409240cd81c203e2061c4e501bd02b6098925a814f029c0408352814f0514804897101023b7c019829f0002029c35686ab015a455c06182d71a39030e76f91570102007442194390ff625ac06140ad8066029c35586ad12e2051400082a7053e0a948048081003a3b7c02580cd108646a44449643015a1fb4695862d03ea07e47788ec90dbe267c51382db1f5630146098a36819b00cc05386ad12e20514000829f0102338468e40a792e2402476f80a70ba20332056d47706f9029e4b8814500660004153829f2012020476f9157014e2c94ba7825d06aa2a1a053d1570102029c05682db01f105160408a9282630b9c09841278df63dac37f8536815f02bc8044119823214442898b48823329042878a3e82171eac3d78a0c800706243cf800281ff059cafd8821171503c681e8de121b903b6355814c8183030442240c981960df2060c153066e055a00fc01f162d024e7118c6c8077051460a4025807e5e3a011c023004a2f1c5d78bc11786079403083eb290a2eda012cbc1157a187c824402383ca2f0410d85f1177e062c3168023148e2af45e18bb70a123b1c4969499004a2ebcb0183d7123100960308bb506f6101a011cbc1176e142c078806101cd00860118521004a008c0eb8021037e011c06086130216014c02181270dd6272c0b987971aea25b2012c02303ae00840df8047004a00ec30989cb1f42024c04fc0190749024e08383a480770324012c02301821482011c1cb1942) (ReplayFast.packedGroup 6 0x15c021806f201202ec2818095803e32cc04a83392e9d036e00c85030176032600f8c0481770054054407d81be01f4064801880fb037c02197b5017601f41c2846101b502ee663807d80e601f42e580ba81df187c07780570fed03be02b80ef0f4e187cb2485eb011207d44209489017e235a077c52f0166321a076c057011503ae1438dcd088e03ac4728651114d03ae33b944512f101b6055806d00e5002e11f8083267a0c8c005408b814e428424092f50906022a056d21f242a1f0491040918906014a024c34100b5008e28190bb0046003485a40238046015c85f4023809203ac85e8023153a41a4048805301da06ac19e80ad218103b6075855f217903ae02480232f6e092c85c4049888603aa011c44301d6110c0248022812340242618071217901260249009095a024485c4023a0d202b486090b500b651d425684b92172008c85d40eb8dae2a5c80440e78df21b5206fc0df0136015c2f240e38742095204fc80d013d02b609d815681435d4c6c2409f903204ca04bc09f0571024e341809680571e4c0154025826e009202bc6e70086015c281801f00de402400280930b8e02b202bc83f01be010c05f86d701421a043558503003e45fca3c806f20121cec002899f03ca024c05a9769043618340f5805681bf018400c40dd8e02551a06bc0d71195015602a93708187030c24080f10976437201dc03b01a302a400c403b802a006600c803a819b006408c40cb803205c200ac0190029032600c80cc810f006404340c78816049a054c0190151030e00c80fe817b102c08540278816009a05dc0191a1d013600c804c816f006407c40af803228c2056c0190271025e20580968157006464d40a588161ec2015c40b0055028e20585568143102c0b1409f8816066a04ec01914d5024e00c8b2081230064933408588162832040c40b0a6d01f600c8b1880f3102c4f540718032495a037c0190195019600c8a6480bf006451a405d881619c202bca5d0033140c00c40318062027202ad269066a478a029c01f00a6430c23e90c680a7431caad8161152500ee54980e6803f007c2904019803e00ea002c005014e4102002c48122920074879800502fa3b7c8204005a29200143c38edf00be0342002c05722be0074879805322c2006402a910508b222644388c610ad200140d1889712861ac48ad91490cc61edc3df915d0ae618c202bc01d21e6014c8b0801900aa441422c86b122b622644388c610ad23c0408f912d0e6a047444b88c7017e44dc3c4839906860c5202ac8b52291014e8a488b5229200748799105027644dc19a80532cf6015a029d1490d1e0064090811f00a601548ad912d0a5e00e402e9041228605f409d91370002106408b8adf112e17042fb405d817a452202bc0191bb205fc09d913680ab048408f915b225a15e4550403b80760002029c11d024225448ad4045870a1b3c00b812b02b100fe330826f1a5100f618a88a9163500ee02a89ad007e5e3c43340259446120405b401f803e011401e8d3a803f011402e8071003e015c012803b09e220fc02984070be201e2029c045007a31a2022c05d00e2007c02b8025007613c4021806f107e21742f880452ac22e3457a84ff021203b2022c3d70262398a01ec05d003e015c01d800d010a00f4029806500863c9403e86291bb60112032c03d010a31ea01ec08500ba01c400f8057004a00ec006808100ca00f402985910b1a187c61780910e461bbc41f9797012610fc165823111861c641fc4093804a020402e8723003e04140868231025e0f04a3e4091810a007c040898915c9014e038808500ca00f400f803b001a3bdc16580651dee007c02b8025007600341fc87a92ea60194012821500ba01c400f8057010213c402981510dda1c6c39d408580ba01c400f8057007600342788407197e17c43fb907117c61644a2f84a880bb017402b403d807a30ba037c071003e015c012804314fe377403796ff269600f47f1407d8282110203cc04310b901c60128c59004a172456c40658086015a00fc025003e1cec03980550f9a015c0218b53201201942d98c5500c2172c2df8c5d03f6390a032c38711bd015e02b90088043008477b4057804a00ec02b8065003e221c96b802500ca087c00f873b184630bc5698c3506f61c3c43c86ed0de62a146054065804a019402a89ac80cb0094278873b00ca01e4038873900fa021456c8ae51a0e0f9cab04085870e316448082211066200c387407d98be0e1c57540798e76589c36c814a80e30094032873b0076003404084f10a2e01c40db870d0666134c4a98079129e03ac6398ae1145201f45c695d5191501f62e4821880e300ec98b406580ae00ec96b873b00ae009400684f102360194965405780ae1e1c1b880250076003404084f10a2e01c4654979702762bb426980ad087e531c0c2812e80e30094048810300e5015e1b8802509e21cec02b807119525c1c03e8c931db6317203ec7cb0dea0f9c0a74071804a01c406385cb00e5009601286b7190a02040a4807d0d061a1cb8f8811101a461426f822d001a02145bd88150b2220540408149001a0774424860901862fb2042c081029201f434184df045a00345bd88150b1901f61168081007e5de4a768b7a807702fc878803b2c8a183c26f403b817e1b9c07790f100961a0401d800d0b22))) (q (ReplayFast.packedGroup 6 0xc00590a7266a44a41dc975f000e2262008c6830002000c053806b2eee0bcc6d8815c800f218c42d931b2252060407980068017000c961831d2595002601d80012022002c240800900060bac98d400d801a4042007c0a700a60cbc011400d8006029c11f80248017002400180a700460cd48274009863a0ca402d40038002000c09d800d0012018400790108013000c808800b001a0a74004812b001e00441314009a022029c0044003814e06f411f800d2022002c05382a904ce004c9f696e50006006a009c01f070a300409580110ff6009a005c00b00c24044009800d0276003e0538fd9067a355a005c013003204ec0959011017e003411f800f020e002a007c00d014e014c240800d0032029c04880f71fb2004c14e812b001e0074694866702461c0c3cc8034803b029c11f807f073a02ba00cd01100260034053813b00130554004848100a5004e006823f202200748088013001a08fc0219509003226b41c2872b12da36d465b80850326050cad14013801a08fc8088013003b018401c838480274044006823f002646a400e801f070a00446a3401d8d0605a2009c23f001a029c02b82a90d3e0a0480880130e561a0c791805d013205b400c8db5012e26b40388047011a08fc2a48583014201641978d3525b500660538003003a12040114013847e003480889ad07090036006801927da51a400981db0b0e107c8384013801a00649f680128033003402b823f005204ec6a083570032029c030808b0056068c0eb81db2e16069c02790fd1aa2373414380310f7e23940758923013900ae014800d0276004e00990108053067400cc00d014e08fc01580430032421c6e2826705520d64014888b01d20b3c16e4019814e003401581d7034e076c02181a30502404402b823f003204ec1ce8d41048e225c4a18071135a222c87e804f18c6214460180692546051c88d4019801a00ac0e6801908620fc442c8c8680570034053823f005a0aa4133802a805b40441ce8095080500ae433800d011a08fc053800d05520d8c04f803f00ae1f0c201852d025a160c04980cf28c22252006c00d02760034395808f005600e4016896d00a244ac06b4039814e08fcb85825b005f1a0c359402d801a1cac0478057014e08fc154868312da32dc042878d0f26050c320802d2bae09a439980a2805b0034047872b12da02143c9878d0c8232dc2a482810056404402b801d10a200b452783350a7500b6395808f196e07742ba866c803b029c00e88dd23220cd4965402b814e06f4015800d20221cac0478057047e0a044b68cb7010a210c895878d0a92190414d85030802214400783c3012604d2015c0a7001a06f402b808f0e5625b465b808502861e343c9864100da022402683c301cd003601d80a7047e404409e848100190076a5f802302fe415200ac0a705220a3c011400d847e02c40249034801308fc29f4003865e0022000c003001a0002001c8b500063b7c57140018a06032c00a80008007000c0b2802d1cd6090cb50801d00de007c0158435285607dc103879d00ed00ae00e96a1048639ac0378003005a1cd401e868504860074016800302ca267c4218b2d04ce00664d68018803b000c0b297590d0a2cb4016824302ba0104a15872b0af201e455080bd0635000e0068685165a00b4121869f2d423b7c00e8003005e0c6c01580bd09ce314400081110d0a2cb4133802d013639ac121869f2d4223748958e0521ae033406c80390afe0154808402f8ff601f2001c01d0006019c628802e80cf2064016868501ba024c82540038d0a2cb400e802d04861a7c76f831b005602a40528067005a026cb5082431dbe1a1434f873b18a20004088807300be2b5456e8aeb15ae58f48958e050de20354418821303ca0f5c001401d848600b47b596a11dbe1a14596801d0a5a038c2818086803b090c0168f6b0d3e00741588c50803b090c7358443003a4042054c173004501c64d6808a803b00746024009866a0022037c0c1202101a639f873d0e8501461f8806e803f0e44808400595b61cec572800500d2007c03980e100c2010c44490872a122ba47f18af907ae014200fc057003e01c4575406980be00141128ad10de60bbc387804315d5007e021800580be143403780b5003e0012031c2ef0de61ff2001c79f03121024001834b069201a446640038f3e10240318003119e0d1c3b84003842e000a04ec1250c390256021813b006e023203dc07b0f35020e4cf807b8e9e1d5c03d8d9c809f013c254407d8a060002038c6d90115013e07680a7001a0004260955b090640da005c00b009e04bc009c0130119013e05d8d47002205ba005c0430016025403087fb009e54249ed816f135a3a5c0958011004f0394013404f8016025403880608017010c005809d01560384a84400b811604bc009804f244201f4005404f80860cf404190f92b8e013cb829216812b04bc04580ad0f82002c009807d8256056c54f804f1aad014639d97070a0a0142009c03b002501c605480e1111202da009c01900e200dc281801f085a004c03640718a0601f403888b5019101c603e809500e2164204ac07d0a06402402b809480fb140c7cb96a1018500de02180ef00fa036c00c80110176149473f80df116a160401b40df8086140c03780c3a012015c00f80c30039036e00c80db116a) (q (ReplayFast.packedGroup 4 0x319a002c0d107462224001901115ca325404d803701720ddc2968c3c8007034439d8057000602ec1d180048007000c433400581161b6469d400381a21cec41887b71112210c8d4964303ca10040fc80a500161454ace893300c600143fd80030616001c3b98084800b034439d800b0a2a20c444481e52b3a24cc03187b7202246a4200800929aa006c002400981a2590c0fc88430d5631cc00680090006011400380808017034444490112c8607e4421801700160064046896b001d005e068873b1112005a00dca9d131100660688ae5187a0ddc02d813f03ca44aca8483f117a9005e0f293fb18d1005603a800480271e54068401181060d72007c07b06b90036063835c8017421c1ae400985c20d72003c2b706b90006000906480070b7c1ae400180ae001cb8590110002001c00180a7047e0054062800b002d0006003970b202200348048003014e08fc14880090276008470584e10002131c5f9400d800e000c053823f001a022c8088009027600840698daf00023ff42638288801b001cb85400b8d3e00ba004c13b0006029c11f8231052206e2003d01100760004003800f090200241918cea8013000c991832f2635001e0048281202200ec11f80a705520004006804b1f2e000400180a700220c7400384811ce64022003c0a7034e) (ReplayFast.packedGroup 2 0x2017c2e480648003000c019970b000a00540309797000100160ce800390ce03441d18003000a2bac04d8012800b0344002964303f20e8c42180032022001c63985b30022322404d8036800f034439d80050a2a0e8c421842b07ae22240f28839202204fc105800300ae368c6398c6f0166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37087 : (runProg 6 (evenMask 217) (s37087,get4 s37087 0) p37087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3237 63),Z6627,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4462,Z7186,(R u79 Z748 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5292,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2357,Z6030,Z2357,Z2357⟩⟩,⟨⟨Z179,Z3455,Z6769,Z179⟩,⟨Z970,(R (R Z4823 u90 90) u120 120),Z7320,Z970⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5403 u22 22) u86 86),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6148,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z379,Z3682,Z6908,Z379⟩,⟨Z1236,(R (R Z4973 u76 76) u90 90),(R Z7539 u88 88),Z1236⟩,⟨Z2040,(R (R (R Z5555 u90 90) u102 102) u112 112),Z2040,Z2040⟩,⟨(R u127 Z2852 127),Z6306,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u44 Z585 44),Z3881,Z7057,(R u44 Z585 44)⟩,⟨Z1402,Z5137,Z7693,Z1402⟩,⟨Z2180,(R (R Z5808 u102 102) u120 120),Z2180,Z2180⟩,⟨(R u127 Z3062 127),Z6466,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3258 127),Z6694,(R u65 Z29 65)⟩,⟨(R u15 Z765 15),(R Z4680 u112 112),(R Z7214 u88 88),(R u15 Z765 15)⟩,⟨Z1630,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1630,Z1630⟩,⟨Z2381,Z6058,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R Z6804 u88 88),(R u65 Z226 65)⟩,⟨Z1010,(R (R Z4898 u112 112) u120 120),(R Z7400 u88 88),Z1010⟩,⟨Z1923,(R Z5420 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6186,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R Z6955 u88 88),(R u1 Z415 1)⟩,⟨Z1292,(R Z5006 u76 76),Z7577,Z1292⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z5599 u102 102),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u49 Z2930 49),(R Z6359 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z669,(R (R (R Z4058 u22 22) u76 76) u86 86),Z7095,Z669⟩,⟨Z1429,(R Z5179 u112 112),Z7748,Z1429⟩,⟨(R Z2238 u108 108),(R (R Z5857 u112 112) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6507,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3294 127),Z6724,(R u65 Z63 65)⟩,⟨Z879,(R (R Z4748 u76 76) u120 120),Z7236,Z879⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5350 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6095,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z275,Z3575,Z6828,Z275⟩,⟨(R Z1074 u86 86),(R (R Z4923 u76 76) u90 90),(R Z7490 u88 88),(R Z1074 u86 86)⟩,⟨Z1940,(R Z5485 u120 120),Z1940,Z1940⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z472,Z3773,Z6984,Z472⟩,⟨Z1308,(R (R Z5044 u76 76) u120 120),Z7605,Z1308⟩,⟨Z2131,Z5707,Z2131,Z2131⟩,⟨Z2984,(R Z6399 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z703,(R Z4174 u112 112),Z7119,Z703⟩,⟨Z1479,(R (R (R Z5204 u22 22) u86 86) u112 112),Z7822,Z1479⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5962,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3195,Z6544,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,Z6748,(R u65 Z116 65)⟩,⟨Z939,(R (R Z4793 u22 22) u86 86),Z7263,Z939⟩,⟨Z1785,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1785,Z1785⟩,⟨(R u113 Z2531 113),Z6124,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3632,Z6879,(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z7515 u88 88),(R Z1180 u88 88)⟩,⟨Z2016,(R Z5520 u90 90),Z2016,Z2016⟩,⟨(R (R Z2800 u102 102) u120 120),Z6252,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z512,Z3847,Z7021,Z512⟩,⟨Z1377,(R (R Z5083 u22 22) u86 86),Z7645,Z1377⟩,⟨(R u44 Z2148 44),(R Z5749 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3015 u90 90),Z6435,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z719,(R (R Z4294 u22 22) u86 86),Z7151,Z719⟩,⟨Z1507,(R Z5238 u102 102),Z1507,Z1507⟩,⟨Z2330,Z5992,Z2330,Z2330⟩,⟨Z3217,Z6587,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3244 63),Z6640,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4506,Z7191,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5307 u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2361,Z6035,Z2361,Z2361⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3462,Z6778,(R (R Z191 u76 76) u100 100)⟩,⟨Z975,(R Z4850 u102 102),Z7331,Z975⟩,⟨Z1892,(R (R Z5407 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2572 113),Z6162,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z390,Z3701,Z6916,Z390⟩,⟨Z1259,(R (R Z4977 u76 76) u90 90),(R Z7548 u88 88),Z1259⟩,⟨Z2044,(R (R Z5563 u90 90) u120 120),Z2044,Z2044⟩,⟨(R Z2880 u52 52),Z6334,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z621 15),Z3886,Z7081,(R u15 Z621 15)⟩,⟨Z1407,Z5147,Z7710,Z1407⟩,⟨(R Z2184 u108 108),(R (R Z5813 u102 102) u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3087 44),Z6487,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3262 127),Z6699,Z35⟩,⟨(R u79 Z786 79),(R (R Z4710 u112 112) u120 120),Z7218,(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5333 u22 22) u86 86) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6067,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3524,Z6811,(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),(R Z4906 u76 76),Z7412,(R Z1017 u88 88)⟩,⟨Z1928,(R Z5430 u90 90),Z1928,Z1928⟩,⟨(R u113 Z2636 113),Z6192,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,Z6961,(R u65 Z437 65)⟩,⟨Z1296,(R (R Z5022 u76 76) u102 102),Z7587,Z1296⟩,⟨Z2107,Z5606,Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R Z6364 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z680,(R Z4074 u76 76),Z7099,Z680⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5189 u112 112),Z7755,(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z5863 u112 112) u120 120),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3154 127),Z6519,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z6732,(R u65 Z67 65)⟩,⟨Z888,(R Z4770 u90 90),Z7241,Z888⟩,⟨Z1758,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1758,Z1758⟩,⟨(R u49 Z2510 49),Z6100,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3589,Z6838,(R (R Z296 u86 86) u102 102)⟩,⟨Z1135,(R Z4930 u76 76),(R Z7501 u88 88),Z1135⟩,⟨Z1944,(R (R Z5503 u112 112) u120 120),Z1944,Z1944⟩,⟨(R u113 Z2733 113),Z6226,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z482,Z3814,Z6994,Z482⟩,⟨Z1345,(R (R (R Z5051 u76 76) u112 112) u120 120),Z7612,Z1345⟩,⟨Z2136,(R (R Z5722 u102 102) u120 120),Z2136,Z2136⟩,⟨Z2990,Z6408,Z2990,Z2990⟩⟩,⟨⟨Z707,(R Z4198 u90 90),Z7126,Z707⟩,⟨Z1483,(R Z5208 u90 90),Z7839,Z1483⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5974 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3200,Z6554,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,Z6752,(R u65 Z127 65)⟩,⟨Z949,(R (R Z4797 u22 22) u86 86),Z7274,Z949⟩,⟨(R Z1812 u100 100),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3641,(R Z6887 u88 88),(R u79 Z343 79)⟩,⟨Z1189,(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z7521 u88 88),Z1189⟩,⟨Z2025,(R Z5526 u90 90),Z2025,Z2025⟩,⟨(R (R Z2804 u86 86) u102 102),Z6259,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z550 79),Z3858,Z7037,(R u79 Z550 79)⟩,⟨Z1389,(R Z5088 u90 90),Z7651,Z1389⟩,⟨(R u44 Z2152 44),(R (R Z5792 u102 102) u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3023 63),Z6446,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z723,(R (R Z4306 u22 22) u86 86),Z7159,Z723⟩,⟨Z1516,(R Z5244 u120 120),Z1516,Z1516⟩,⟨Z2343,Z5999,Z2343,Z2343⟩,⟨Z3221,Z6600,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3250 127),Z6651,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4597 u102 102),(R Z7202 u88 88),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5316 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,Z6042,Z2366,Z2366⟩⟩,⟨⟨(R u1 Z199 1),Z3488,(R Z6793 u88 88),(R u1 Z199 1)⟩,⟨Z982,Z4857,Z7339,Z982⟩,⟨Z1897,(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2576 113),Z6168,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3726,Z6930,(R Z400 u88 88)⟩,⟨(R Z1282 u90 90),(R (R Z4982 u76 76) u102 102),(R Z7556 u88 88),(R Z1282 u90 90)⟩,⟨(R u36 Z2048 36),(R (R Z5569 u90 90) u120 120),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2884 u52 52),Z6347,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z646 79),Z3998,(R Z7085 u88 88),(R u79 Z646 79)⟩,⟨Z1411,(R Z5160 u102 102),Z7729,Z1411⟩,⟨(R Z2188 u108 108),(R Z5828 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u116 Z3106 116),Z6494,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3266 63),Z6712,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4722 u120 120),Z7225,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6075,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨Z247,Z3547,Z6817,Z247⟩,⟨(R Z1046 u22 22),(R (R Z4912 u76 76) u102 102),Z7423,(R Z1046 u22 22)⟩,⟨Z1932,Z5453,Z1932,Z1932⟩,⟨(R (R u116 Z2695 116) u120 120),Z6199,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z6972,(R u65 Z447 65)⟩,⟨Z1300,(R (R Z5027 u76 76) u102 102),Z7591,Z1300⟩,⟨Z2112,Z5636,Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z6371 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z689,(R (R Z4106 u76 76) u112 112),Z7108,Z689⟩,⟨Z1447,(R (R Z5195 u22 22) u86 86),Z7765,Z1447⟩,⟨(R u44 Z2248 44),Z5915,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3165 127),Z6532,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z6736,(R u65 Z71 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4784 u22 22) u86 86),Z7248,(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1762 u100 100),(R (R Z5365 u22 22) u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2518 49),Z6106,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z300,Z3602,Z6847,Z300⟩,⟨Z1154,(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7505 u88 88),Z1154⟩,⟨Z2002,(R Z5510 u90 90),Z2002,Z2002⟩,⟨(R u113 Z2744 113),Z6231,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z492,Z3826,Z7002,Z492⟩,⟨Z1362,(R (R Z5057 u22 22) u86 86),Z7629,Z1362⟩,⟨(R u44 Z2140 44),(R Z5734 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2997,Z6414,Z2997,Z2997⟩⟩,⟨⟨Z711,(R (R Z4254 u22 22) u86 86),Z7131,Z711⟩,⟨Z1496,(R Z5222 u90 90),Z1496,Z1496⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3209,Z6563,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3418,Z6756,Z139⟩,⟨Z960,(R Z4809 u112 112),Z7289,Z960⟩,⟨Z1817,(R (R Z5390 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2540 113),Z6136,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z353,Z3649,Z6893,Z353⟩,⟨Z1199,(R Z4960 u76 76),(R Z7525 u88 88),Z1199⟩,⟨Z2030,(R Z5535 u90 90),Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z6286,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3866,Z7041,(R u79 Z557 79)⟩,⟨Z1394,(R (R Z5106 u90 90) u102 102),Z7669,Z1394⟩,⟨Z2156,(R (R Z5799 u102 102) u120 120),Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6454,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4354 u112 112),Z7169,(R u15 Z731 15)⟩,⟨Z1529,Z5262,Z1529,Z1529⟩,⟨Z2348,Z6007,Z2348,Z2348⟩,⟨Z3225,Z6608,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3254 127),Z6668,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4634 u112 112),(R Z7206 u88 88),(R u15 Z761 15)⟩,⟨Z1617,(R (R (R Z5324 u22 22) u86 86) u120 120),Z1617,Z1617⟩,⟨Z2370,Z6052,Z2370,Z2370⟩⟩,⟨⟨(R u1 Z211 1),Z3495,(R Z6797 u88 88),(R u1 Z211 1)⟩,⟨(R u116 Z1000 116),(R Z4886 u120 120),Z7360,(R u116 Z1000 116)⟩,⟨(R Z1918 u102 102),(R (R (R Z5416 u22 22) u86 86) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6178 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z404 u88 88),Z3735,(R Z6948 u88 88),(R Z404 u88 88)⟩,⟨Z1287,(R (R Z4988 u76 76) u120 120),Z7567,Z1287⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5580 u90 90),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R Z6354 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4034 u112 112),(R Z7089 u88 88),(R u79 Z657 79)⟩,⟨Z1418,Z5173,Z7741,Z1418⟩,⟨Z2230,(R Z5843 u112 112),Z2230,Z2230⟩,⟨(R u116 Z3115 116),Z6502,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3272 63),Z6718,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4738 u76 76),Z7229,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5341 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6086,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3559,Z6821,(R Z270 u22 22)⟩,⟨Z1069,(R Z4919 u76 76),Z7443,Z1069⟩,⟨Z1936,(R Z5460 u112 112),Z1936,Z1936⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6204,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z455,Z3765,Z6978,Z455⟩,⟨Z1304,(R (R Z5038 u76 76) u112 112),Z7598,Z1304⟩,⟨Z2122,(R Z5650 u120 120),Z2122,Z2122⟩,⟨Z2965,(R Z6386 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z695,(R Z4116 u76 76),Z7114,Z695⟩,⟨Z1467,(R (R Z5200 u22 22) u86 86),Z7801,Z1467⟩,⟨(R u44 Z2252 44),Z5957,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3186,Z6538,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z6740,(R u1 Z92 1)⟩,⟨Z934,(R (R Z4788 u22 22) u86 86),Z7255,Z934⟩,⟨(R u36 Z1771 36),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2527 113),(R Z6116 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3617,Z6855,(R u15 Z317 15)⟩,⟨Z1174,(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z7511 u88 88),Z1174⟩,⟨Z2009,(R Z5516 u90 90),Z2009,Z2009⟩,⟨Z2767,Z6242,Z2767,Z2767⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3830,Z7015,(R (R Z508 u76 76) u90 90)⟩,⟨Z1370,(R (R Z5077 u22 22) u86 86),Z7639,Z1370⟩,⟨Z2144,Z5741,Z2144,Z2144⟩,⟨Z3008,Z6423,Z3008,Z3008⟩⟩,⟨⟨Z715,(R (R Z4270 u22 22) u86 86),Z7138,Z715⟩,⟨Z1501,(R Z5229 u90 90),Z1501,Z1501⟩,⟨Z2326,Z5986,Z2326,Z2326⟩,⟨Z3213,Z6568,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3434,Z6763,(R u36 Z160 36)⟩,⟨Z965,(R (R Z4817 u90 90) u102 102),(R Z7310 u88 88),Z965⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5398 u22 22) u86 86),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2548 49),Z6142,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z375,Z3666,(R Z6903 u88 88),Z375⟩,⟨(R Z1203 u22 22),(R (R Z4967 u76 76) u90 90),(R Z7532 u88 88),(R Z1203 u22 22)⟩,⟨(R u36 Z2035 36),(R Z5540 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2846 127),(R Z6294 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z577,Z3875,Z7046,Z577⟩,⟨Z1398,(R Z5114 u90 90),Z7683,Z1398⟩,⟨Z2170,(R (R Z5803 u102 102) u112 112),Z2170,Z2170⟩,⟨(R u127 Z3051 127),Z6459,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4426,Z7177,(R u79 Z744 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5281 u102 102) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2352,Z6025,Z2352,Z2352⟩,⟨Z3229,Z6622,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3238 63),Z6628,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4482,Z7187,(R u79 Z749 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5294 u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2358,Z6031,Z2358,Z2358⟩⟩,⟨⟨(R Z188 u76 76),Z3456,Z6772,(R Z188 u76 76)⟩,⟨Z971,Z4827,Z7321,Z971⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6154,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z380,Z3686,Z6909,Z380⟩,⟨Z1247,(R (R Z4974 u76 76) u90 90),(R Z7542 u88 88),Z1247⟩,⟨(R u36 Z2041 36),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2855 u120 120),Z6310,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z586,Z3882,Z7067,Z586⟩,⟨Z1404,Z5141,Z7695,Z1404⟩,⟨Z2181,(R Z5810 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3063 127),Z6467,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3259 127),Z6695,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R Z4694 u112 112),Z7215,(R u15 Z766 15)⟩,⟨Z1631,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1631,Z1631⟩,⟨Z2384,Z6062,Z2384,Z2384⟩⟩,⟨⟨(R u65 Z227 65),Z3517,(R Z6805 u88 88),(R u65 Z227 65)⟩,⟨(R u116 Z1011 116),(R Z4899 u112 112),(R Z7401 u88 88),(R u116 Z1011 116)⟩,⟨Z1925,(R Z5424 u90 90),Z1925,Z1925⟩,⟨(R u113 Z2633 113),Z6187,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R Z6957 u88 88),(R u1 Z424 1)⟩,⟨Z1293,(R (R Z5008 u76 76) u112 112),Z7578,Z1293⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6360 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7096,Z671⟩,⟨Z1438,(R Z5183 u112 112),Z7750,Z1438⟩,⟨(R Z2240 u108 108),(R Z5858 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6510,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3297 127),Z6729,(R u65 Z64 65)⟩,⟨(R Z885 u22 22),(R Z4749 u76 76),Z7237,(R Z885 u22 22)⟩,⟨Z1712,(R (R Z5352 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u44 Z2465 44),Z6096,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨Z284,Z3579,Z6829,Z284⟩,⟨Z1075,(R Z4924 u76 76),(R Z7491 u88 88),Z1075⟩,⟨Z1941,(R Z5491 u120 120),Z1941,Z1941⟩,⟨(R u113 Z2727 113),Z6218,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z475,Z3774,Z6985,Z475⟩,⟨Z1341,(R Z5045 u76 76),Z7606,Z1341⟩,⟨Z2133,(R Z5717 u102 102),Z2133,Z2133⟩,⟨Z2986,Z6402,Z2986,Z2986⟩⟩,⟨⟨Z704,(R Z4178 u120 120),Z7120,Z704⟩,⟨Z1480,(R (R (R Z5205 u22 22) u86 86) u120 120),Z7828,Z1480⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5963,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3196,Z6546,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,Z6749,(R u65 Z117 65)⟩,⟨Z940,(R (R Z4794 u22 22) u86 86),Z7264,Z940⟩,⟨Z1791,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2532 113),Z6126,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3635,Z6880,(R u79 Z335 79)⟩,⟨Z1181,(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z7516 u88 88),Z1181⟩,⟨Z2019,(R Z5521 u90 90),Z2019,Z2019⟩,⟨(R (R Z2801 u86 86) u120 120),Z6254,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z3848,Z7026,(R u15 Z518 15)⟩,⟨Z1381,(R (R (R Z5084 u22 22) u86 86) u112 112),Z7646,Z1381⟩,⟨(R u44 Z2149 44),(R Z5750 u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3016 u90 90),Z6436,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z720,(R (R (R Z4298 u22 22) u86 86) u112 112),Z7154,Z720⟩,⟨Z1510,Z5239,Z1510,Z1510⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨Z3218,Z6588,Z3218,Z3218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3247 63),Z6647,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4538 u112 112),Z7192,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2362,Z6036,Z2362,Z2362⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3463,Z6784,(R (R Z192 u76 76) u100 100)⟩,⟨Z976,Z4852,Z7332,Z976⟩,⟨Z1893,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1893,Z1893⟩,⟨(R u113 Z2573 113),Z6163,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z392,Z3703,(R Z6918 u88 88),Z392⟩,⟨Z1260,(R (R Z4978 u76 76) u90 90),(R Z7550 u88 88),Z1260⟩,⟨Z2045,(R Z5566 u90 90),Z2045,Z2045⟩,⟨(R Z2881 u52 52),Z6335,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),Z3978,(R Z7082 u88 88),(R u15 Z622 15)⟩,⟨Z1408,(R Z5157 u102 102),Z7714,Z1408⟩,⟨(R Z2185 u108 108),(R (R Z5815 u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3093 u52 52),Z6488,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3263 127),Z6700,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R Z4714 u112 112),Z7219,(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5334 u22 22) u86 86) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2397 u112 112),Z6070,(R Z2397 u112 112),(R Z2397 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3525,Z6812,(R u65 Z238 65)⟩,⟨Z1037,(R (R Z4907 u76 76) u90 90),Z7413,Z1037⟩,⟨Z1929,Z5432,Z1929,Z1929⟩,⟨(R u116 Z2682 116),Z6194,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,Z6963,(R u65 Z440 65)⟩,⟨Z1297,(R (R Z5023 u76 76) u102 102),Z7588,Z1297⟩,⟨Z2108,Z5607,Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6366 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z682,(R Z4078 u76 76),Z7100,Z682⟩,⟨(R (R Z1444 u76 76) u90 90),Z5192,Z7757,(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 Z2245 44),(R Z5864 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3162 127),Z6526,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,Z6733,(R u65 Z68 65)⟩,⟨(R Z889 u22 22),Z4777,Z7244,(R Z889 u22 22)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5360 u22 22) u86 86) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),Z6102,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3591,Z6839,(R (R Z297 u86 86) u102 102)⟩,⟨Z1136,(R Z4931 u76 76),(R Z7502 u88 88),Z1136⟩,⟨Z1945,(R Z5504 u112 112),Z1945,Z1945⟩,⟨(R u113 Z2738 113),Z6227,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z483,Z3816,Z6997,Z483⟩,⟨Z1351,(R (R Z5052 u76 76) u112 112),Z7614,Z1351⟩,⟨(R u44 Z2137 44),(R Z5728 u112 112),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2991,Z6410,Z2991,Z2991⟩⟩,⟨⟨Z708,Z4202,Z7127,Z708⟩,⟨Z1492,Z5209,Z1492,Z1492⟩,⟨(R u44 Z2261 44),(R Z5975 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3201,Z6555,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,Z6753,(R u65 Z128 65)⟩,⟨Z950,(R (R Z4798 u22 22) u86 86),Z7276,Z950⟩,⟨(R Z1813 u100 100),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2536 113),Z6132,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3642,Z6889,(R u79 Z344 79)⟩,⟨Z1190,(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z7522 u88 88),Z1190⟩,⟨Z2027,(R (R Z5528 u90 90) u112 112),Z2027,Z2027⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6270,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3859,Z7038,(R u79 Z551 79)⟩,⟨Z1390,(R Z5102 u90 90),Z7653,Z1390⟩,⟨Z2153,(R Z5796 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6448,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4308 u22 22) u86 86),Z7161,(R u15 Z726 15)⟩,⟨Z1519,(R Z5259 u102 102),Z1519,Z1519⟩,⟨Z2344,Z6003,Z2344,Z2344⟩,⟨Z3222,Z6603,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3251 127),Z6659,(R u65 Z20 65)⟩,⟨Z758,(R (R Z4606 u102 102) u112 112),(R Z7203 u88 88),Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,Z6043,Z2367,Z2367⟩⟩,⟨⟨(R u1 Z200 1),Z3489,(R Z6794 u88 88),(R u1 Z200 1)⟩,⟨Z984,(R (R Z4872 u102 102) u112 112),Z7342,Z984⟩,⟨Z1911,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1911,Z1911⟩,⟨(R u113 Z2577 113),Z6170,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z401,Z3729,(R Z6932 u88 88),Z401⟩,⟨(R Z1283 u90 90),(R Z4984 u76 76),(R Z7562 u88 88),(R Z1283 u90 90)⟩,⟨(R u36 Z2049 36),(R Z5571 u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2885 u52 52),Z6348,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z647 79),Z4002,(R Z7086 u88 88),(R u79 Z647 79)⟩,⟨Z1412,(R (R Z5161 u102 102) u112 112),Z7732,Z1412⟩,⟨Z2189,(R (R Z5832 u112 112) u120 120),Z2189,Z2189⟩,⟨(R u116 Z3108 116),Z6495,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3267 63),Z6713,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4730,Z7226,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,Z6076,Z2401,Z2401⟩⟩,⟨⟨Z256,Z3553,Z6818,Z256⟩,⟨(R Z1048 u22 22),(R Z4916 u76 76),Z7424,(R Z1048 u22 22)⟩,⟨Z1933,(R Z5455 u102 102),Z1933,Z1933⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6200,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,Z6973,(R u65 Z449 65)⟩,⟨Z1301,(R (R Z5028 u76 76) u102 102),Z7593,Z1301⟩,⟨Z2113,(R Z5639 u112 112),Z2113,Z2113⟩,⟨(R u113 Z2956 113),(R Z6374 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z690,(R (R Z4108 u76 76) u112 112),Z7109,Z690⟩,⟨Z1452,(R (R Z5196 u22 22) u86 86),Z7768,Z1452⟩,⟨(R u44 Z2249 44),Z5947,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3166 127),Z6534,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z87,Z3342,Z6737,Z87⟩,⟨Z917,(R (R (R Z4785 u22 22) u86 86) u90 90),Z7249,Z917⟩,⟨(R Z1763 u102 102),(R (R Z5366 u22 22) u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3613,Z6848,(R u15 Z308 15)⟩,⟨Z1167,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R Z7506 u88 88),Z1167⟩,⟨Z2004,(R Z5513 u90 90),Z2004,Z2004⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z503,Z3827,Z7009,Z503⟩,⟨Z1364,(R (R Z5073 u22 22) u86 86),Z7632,Z1364⟩,⟨Z2141,(R Z5735 u120 120),Z2141,Z2141⟩,⟨Z3002,Z6416,Z3002,Z3002⟩⟩,⟨⟨Z712,(R (R (R Z4258 u22 22) u86 86) u90 90),Z7133,Z712⟩,⟨Z1497,(R Z5223 u90 90),Z1497,Z1497⟩,⟨Z2300,Z5982,Z2300,Z2300⟩,⟨Z3210,Z6564,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z141,Z3420,Z6757,Z141⟩,⟨Z961,Z4811,Z7292,Z961⟩,⟨(R u36 Z1819 36),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2541,Z6138,Z2541,Z2541⟩⟩,⟨⟨Z365,Z3651,Z6894,Z365⟩,⟨Z1200,(R (R Z4962 u76 76) u112 112),(R Z7527 u88 88),Z1200⟩,⟨(R u36 Z2031 36),(R Z5536 u90 90),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2815 63),Z6287,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z562 u76 76),Z3868,Z7042,(R Z562 u76 76)⟩,⟨Z1395,(R Z5110 u90 90),Z7671,Z1395⟩,⟨Z2167,(R Z5800 u102 102),Z2167,Z2167⟩,⟨(R u127 Z3045 127),Z6455,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4394 u90 90),Z7172,(R u15 Z741 15)⟩,⟨Z1530,(R Z5264 u112 112),Z1530,Z1530⟩,⟨Z2349,Z6015,Z2349,Z2349⟩,⟨Z3226,Z6614,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3255 127),Z6670,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4638 u120 120),(R Z7208 u88 88),(R u15 Z762 15)⟩,⟨Z1627,(R (R Z5325 u22 22) u86 86),Z1627,Z1627⟩,⟨Z2371,Z6054,Z2371,Z2371⟩⟩,⟨⟨(R u1 Z213 1),Z3496,(R Z6799 u88 88),(R u1 Z213 1)⟩,⟨Z1004,(R Z4890 u112 112),Z7368,Z1004⟩,⟨(R Z1919 u102 102),(R (R Z5417 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6180 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z405 u88 88),Z3739,(R Z6949 u88 88),(R Z405 u88 88)⟩,⟨Z1289,(R Z4989 u76 76),Z7568,Z1289⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z5581 u90 90) u112 112) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u49 Z2926 49),(R Z6355 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4038 u120 120),(R Z7091 u88 88),(R u79 Z658 79)⟩,⟨Z1420,(R Z5174 u112 112),Z7744,Z1420⟩,⟨Z2235,(R (R Z5847 u112 112) u120 120),Z2235,Z2235⟩,⟨(R Z3120 u108 108),Z6503,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3273 63),Z6719,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4740 u76 76),Z7230,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5345 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3560,Z6822,(R Z271 u22 22)⟩,⟨(R Z1070 u86 86),(R Z4920 u76 76),Z7446,(R Z1070 u86 86)⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2700,Z6206,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3767,Z6980,Z459⟩,⟨Z1305,(R (R Z5039 u76 76) u120 120),Z7599,Z1305⟩,⟨Z2125,Z5662,Z2125,Z2125⟩,⟨Z2969,(R Z6388 u88 88),Z2969,Z2969⟩⟩,⟨⟨Z696,(R Z4118 u76 76),Z7116,Z696⟩,⟨Z1470,(R (R Z5201 u22 22) u86 86),Z7813,Z1470⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5958,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3188,Z6539,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,Z6741,(R u1 Z104 1)⟩,⟨Z935,(R (R (R Z4790 u22 22) u86 86) u102 102),Z7256,Z935⟩,⟨(R u36 Z1772 36),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2528 113),Z6118,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3618,Z6862,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z7512 u88 88),(R Z1176 u88 88)⟩,⟨Z2010,(R (R Z5517 u90 90) u112 112),Z2010,Z2010⟩,⟨(R Z2775 u22 22),Z6246,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3831,Z7016,(R (R Z509 u76 76) u90 90)⟩,⟨Z1371,(R (R (R Z5079 u22 22) u86 86) u102 102),Z7642,Z1371⟩,⟨Z2145,(R Z5743 u112 112),Z2145,Z2145⟩,⟨Z3012,Z6426,Z3012,Z3012⟩⟩,⟨⟨Z716,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7144,Z716⟩,⟨Z1503,(R (R Z5231 u90 90) u112 112),Z1503,Z1503⟩,⟨Z2327,Z5988,Z2327,Z2327⟩,⟨Z3214,Z6574,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3436,(R Z6765 u88 88),(R u36 Z161 36)⟩,⟨Z966,(R Z4818 u90 90),(R Z7313 u88 88),Z966⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R (R Z5399 u22 22) u86 86) u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2549 49),Z6143,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z376,Z3668,Z6905,Z376⟩,⟨(R Z1204 u22 22),(R (R Z4968 u76 76) u90 90),(R Z7533 u88 88),(R Z1204 u22 22)⟩,⟨(R u36 Z2036 36),(R Z5541 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2847 127),Z6298,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z579,Z3877,Z7052,Z579⟩,⟨Z1399,(R Z5123 u112 112),Z7684,Z1399⟩,⟨Z2171,(R Z5805 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z6460,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4438,Z7178,(R u79 Z745 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5282 u102 102) u120 120),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2353,Z6026,Z2353,Z2353⟩,⟨(R u63 Z3233 63),Z6623,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3239 63),Z6631,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4498 u112 112),Z7189,(R u79 Z750 79)⟩,⟨Z1553,(R Z5295 u120 120),Z1553,Z1553⟩,⟨Z2359,Z6032,Z2359,Z2359⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3458,Z6775,(R (R Z189 u76 76) u100 100)⟩,⟨Z972,(R Z4835 u120 120),Z7322,Z972⟩,⟨Z1871,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6155,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z383,Z3697,Z6910,Z383⟩,⟨Z1248,(R (R (R Z4975 u76 76) u90 90) u112 112),(R Z7544 u88 88),Z1248⟩,⟨(R u36 Z2042 36),(R (R Z5558 u90 90) u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2874,Z6311,Z2874,Z2874⟩⟩,⟨⟨Z618,Z3884,Z7069,Z618⟩,⟨Z1405,(R Z5144 u112 112),Z7696,Z1405⟩,⟨Z2182,(R (R (R Z5811 u102 102) u112 112) u120 120),Z2182,Z2182⟩,⟨Z3068,Z6470,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3260 127),Z6696,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z4696 u112 112),Z7216,(R u15 Z767 15)⟩,⟨Z1644,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1644,Z1644⟩,⟨Z2393,Z6063,Z2393,Z2393⟩⟩,⟨⟨(R u65 Z232 65),Z3519,Z6806,(R u65 Z232 65)⟩,⟨(R u116 Z1012 116),(R Z4901 u120 120),(R Z7404 u88 88),(R u116 Z1012 116)⟩,⟨Z1926,(R (R Z5427 u90 90) u112 112),Z1926,Z1926⟩,⟨(R u113 Z2634 113),Z6188,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3747,(R Z6958 u88 88),(R u1 Z426 1)⟩,⟨Z1294,(R (R Z5009 u76 76) u120 120),Z7581,Z1294⟩,⟨Z2104,(R Z5604 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z6362 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z676,(R (R Z4066 u76 76) u90 90),Z7097,Z676⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5184 u120 120),Z7752,(R (R Z1441 u76 76) u90 90)⟩,⟨Z2241,(R Z5859 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6512,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z6730,(R u65 Z65 65)⟩,⟨(R Z886 u22 22),(R (R Z4752 u22 22) u86 86),Z7238,(R Z886 u22 22)⟩,⟨(R u36 Z1723 36),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2478,Z6098,Z2478,Z2478⟩⟩,⟨⟨(R Z294 u86 86),Z3582,Z6830,(R Z294 u86 86)⟩,⟨Z1129,(R (R Z4928 u76 76) u102 102),(R Z7494 u88 88),Z1129⟩,⟨Z1942,(R Z5495 u112 112),Z1942,Z1942⟩,⟨(R u113 Z2731 113),Z6219,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z478,Z3810,Z6990,Z478⟩,⟨Z1343,(R (R Z5047 u76 76) u112 112),Z7608,Z1343⟩,⟨Z2134,(R Z5718 u102 102),Z2134,Z2134⟩,⟨Z2988,Z6404,Z2988,Z2988⟩⟩,⟨⟨Z705,Z4182,Z7121,Z705⟩,⟨Z1481,(R (R Z5206 u22 22) u86 86),Z7829,Z1481⟩,⟨(R u44 Z2258 44),Z5964,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3198,Z6547,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,(R Z6750 u88 88),(R u65 Z118 65)⟩,⟨Z941,(R (R (R Z4795 u22 22) u86 86) u112 112),Z7268,Z941⟩,⟨Z1808,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2533 113),Z6128,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3637,Z6883,(R u79 Z340 79)⟩,⟨Z1187,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R Z7518 u88 88),Z1187⟩,⟨Z2022,(R (R Z5523 u90 90) u102 102),Z2022,Z2022⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6255,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z530 15),Z3849,Z7032,(R u15 Z530 15)⟩,⟨Z1382,(R (R (R Z5085 u22 22) u86 86) u120 120),Z7648,Z1382⟩,⟨(R u44 Z2150 44),(R Z5789 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3017 u90 90),Z6442,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z721,(R (R (R Z4300 u22 22) u86 86) u112 112),Z7156,Z721⟩,⟨Z1512,Z5240,Z1512,Z1512⟩,⟨Z2339,Z5995,Z2339,Z2339⟩,⟨Z3219,Z6595,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3248 127),Z6648,(R u1 Z15 1)⟩,⟨(R u79 Z754 79),(R Z4542 u120 120),Z7200,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5314 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2363,Z6038,Z2363,Z2363⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3465,Z6791,(R (R Z193 u76 76) u100 100)⟩,⟨Z978,Z4853,Z7333,Z978⟩,⟨Z1894,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2574 113),Z6164,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z394,Z3704,Z6920,Z394⟩,⟨Z1273,(R Z4979 u76 76),(R Z7551 u88 88),Z1273⟩,⟨Z2046,(R Z5567 u90 90),Z2046,Z2046⟩,⟨(R Z2882 u52 52),Z6336,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3986 u22 22) u86 86),(R Z7083 u88 88),(R u15 Z634 15)⟩,⟨Z1409,(R Z5158 u102 102),Z7717,Z1409⟩,⟨(R Z2186 u108 108),(R Z5819 u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u116 Z3099 116),Z6490,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3264,Z6710,(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4716 u112 112),Z7220,(R u79 Z792 79)⟩,⟨Z1655,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1655,Z1655⟩,⟨(R (R Z2398 u102 102) u112 112),Z6071,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3536,Z6814,(R u65 Z239 65)⟩,⟨Z1038,(R Z4909 u76 76),Z7416,Z1038⟩,⟨Z1930,(R Z5440 u120 120),Z1930,Z1930⟩,⟨(R u116 Z2688 116),Z6195,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,Z6964,(R u65 Z441 65)⟩,⟨Z1298,(R (R Z5024 u76 76) u102 102),Z7589,Z1298⟩,⟨Z2109,(R (R Z5621 u102 102) u112 112),Z2109,Z2109⟩,⟨(R u113 Z2952 113),(R Z6367 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z683,(R Z4098 u76 76),Z7106,Z683⟩,⟨(R Z1445 u76 76),(R (R Z5193 u22 22) u86 86),Z7758,(R Z1445 u76 76)⟩,⟨(R u44 Z2246 44),(R Z5865 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3163 127),Z6530,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R Z6734 u88 88),(R u65 Z69 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4780 u112 112),Z7246,(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5362 u22 22) u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),Z6103,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3595,Z6841,(R (R Z298 u86 86) u102 102)⟩,⟨Z1141,(R (R Z4933 u76 76) u112 112),(R Z7503 u88 88),Z1141⟩,⟨Z1977,(R Z5506 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6228,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z484,Z3817,Z6999,Z484⟩,⟨Z1355,(R (R Z5053 u76 76) u112 112),Z7617,Z1355⟩,⟨(R u44 Z2138 44),(R Z5729 u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2992,Z6411,Z2992,Z2992⟩⟩,⟨⟨Z709,Z4206,Z7129,Z709⟩,⟨Z1494,(R Z5213 u102 102),Z1494,Z1494⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5976 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3203,Z6556,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,Z6754,(R u65 Z129 65)⟩,⟨Z951,(R Z4799 u90 90),Z7277,Z951⟩,⟨(R Z1814 u100 100),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2537 113),Z6134,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3644,Z6890,(R u79 Z346 79)⟩,⟨Z1191,(R (R Z4952 u76 76) u90 90),(R Z7523 u88 88),Z1191⟩,⟨Z2028,(R Z5531 u90 90),Z2028,Z2028⟩,⟨Z2806,Z6278,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z555 79),Z3861,(R Z7039 u88 88),(R u79 Z555 79)⟩,⟨Z1392,(R Z5103 u90 90),Z7663,Z1392⟩,⟨Z2154,(R Z5797 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3035 63),Z6450,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4310 u22 22) u86 86),Z7162,(R u15 Z728 15)⟩,⟨(R Z1522 u22 22),Z5260,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2345,Z6004,Z2345,Z2345⟩,⟨Z3223,Z6604,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3252 127),Z6660,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R Z4610 u102 102) u120 120),(R Z7204 u88 88),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5320 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,(R Z6046 u88 88),Z2368,Z2368⟩⟩,⟨⟨(R u1 Z201 1),Z3491,(R Z6795 u88 88),(R u1 Z201 1)⟩,⟨Z987,(R (R Z4873 u102 102) u120 120),Z7352,Z987⟩,⟨Z1912,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1912,Z1912⟩,⟨Z2594,Z6172,Z2594,Z2594⟩⟩,⟨⟨(R Z402 u88 88),Z3730,(R Z6946 u88 88),(R Z402 u88 88)⟩,⟨(R Z1285 u90 90),(R Z4985 u76 76),(R Z7563 u88 88),(R Z1285 u90 90)⟩,⟨Z2050,(R (R Z5573 u90 90) u112 112),Z2050,Z2050⟩,⟨Z2912,(R Z6350 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),Z4006,(R Z7087 u88 88),(R u79 Z648 79)⟩,⟨Z1413,(R (R Z5162 u102 102) u120 120),Z7734,Z1413⟩,⟨(R u44 Z2191 44),(R Z5839 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3110,Z6496,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3268 63),Z6714,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7227,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6078,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z262,Z3555,Z6819,Z262⟩,⟨Z1063,(R (R Z4917 u76 76) u112 112),Z7425,Z1063⟩,⟨Z1934,Z5456,Z1934,Z1934⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6202,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,Z6974,(R u65 Z450 65)⟩,⟨Z1302,(R (R Z5032 u76 76) u112 112),Z7595,Z1302⟩,⟨Z2115,(R Z5643 u112 112),Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R Z6375 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z691,(R (R Z4110 u76 76) u120 120),Z7110,Z691⟩,⟨Z1464,(R (R Z5197 u22 22) u86 86),Z7778,Z1464⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5951,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3175,Z6535,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3345,Z6738,Z88⟩,⟨Z922,(R (R Z4786 u22 22) u86 86),Z7250,Z922⟩,⟨Z1765,(R (R Z5367 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3614,Z6849,(R u15 Z309 15)⟩,⟨Z1168,(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z7508 u88 88),Z1168⟩,⟨Z2006,(R Z5514 u90 90),Z2006,Z2006⟩,⟨Z2750,Z6234,Z2750,Z2750⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3828,Z7012,(R (R Z506 u76 76) u90 90)⟩,⟨Z1366,(R (R (R Z5074 u22 22) u86 86) u90 90),Z7633,Z1366⟩,⟨Z2142,Z5736,Z2142,Z2142⟩,⟨Z3003,Z6418,Z3003,Z3003⟩⟩,⟨⟨Z713,(R (R Z4262 u22 22) u86 86),Z7135,Z713⟩,⟨Z1499,(R Z5224 u90 90),Z1499,Z1499⟩,⟨Z2312,Z5983,Z2312,Z2312⟩,⟨Z3211,Z6566,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3432,Z6760,Z158⟩,⟨Z962,(R Z4813 u90 90),(R Z7308 u88 88),Z962⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2546 49),Z6139,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z366,Z3661,Z6899,Z366⟩,⟨Z1201,(R Z4964 u76 76),(R Z7529 u88 88),Z1201⟩,⟨Z2032,(R (R Z5538 u90 90) u112 112),Z2032,Z2032⟩,⟨(R u63 Z2824 63),Z6290,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z567,Z3873,Z7043,Z567⟩,⟨Z1396,(R (R Z5111 u90 90) u112 112),Z7672,Z1396⟩,⟨Z2168,(R Z5801 u102 102),Z2168,Z2168⟩,⟨(R u127 Z3049 127),Z6456,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4406 u90 90) u112 112),(R Z7174 u88 88),(R u79 Z742 79)⟩,⟨Z1536,(R Z5265 u120 120),Z1536,Z1536⟩,⟨Z2350,Z6016,Z2350,Z2350⟩,⟨Z3227,Z6615,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3256 127),Z6671,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4646,(R Z7211 u88 88),(R u15 Z763 15)⟩,⟨Z1628,(R (R Z5326 u22 22) u86 86),Z1628,Z1628⟩,⟨Z2374,Z6055,Z2374,Z2374⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R Z6800 u88 88),(R u65 Z221 65)⟩,⟨(R u116 Z1005 116),Z4892,Z7375,(R u116 Z1005 116)⟩,⟨(R Z1920 u102 102),(R Z5418 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6182,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z406,Z3741,(R Z6951 u88 88),Z406⟩,⟨Z1290,(R (R Z5003 u76 76) u102 102),Z7571,Z1290⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z5583 u90 90) u112 112),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u49 Z2927 49),(R Z6356 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z659 79),Z4042,(R Z7093 u88 88),(R u79 Z659 79)⟩,⟨Z1425,(R Z5175 u120 120),Z7746,Z1425⟩,⟨(R Z2236 u108 108),(R Z5848 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6504,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3274 63),Z6721,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4745 u76 76),Z7231,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6088,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3561,Z6825,(R Z272 u22 22)⟩,⟨(R Z1071 u86 86),(R (R (R Z4921 u22 22) u76 76) u86 86),Z7470,(R Z1071 u86 86)⟩,⟨Z1938,Z5463,Z1938,Z1938⟩,⟨(R u49 Z2706 49),Z6207,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z460,Z3769,Z6981,Z460⟩,⟨Z1306,(R Z5040 u76 76),Z7601,Z1306⟩,⟨Z2128,(R (R Z5676 u102 102) u112 112),Z2128,Z2128⟩,⟨Z2972,(R Z6394 u88 88),Z2972,Z2972⟩⟩,⟨⟨Z697,(R (R Z4126 u22 22) u86 86),Z7117,Z697⟩,⟨Z1471,(R (R Z5202 u22 22) u86 86),Z7817,Z1471⟩,⟨(R u44 Z2254 44),Z5959,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3190,Z6540,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z113,Z3372,Z6746,Z113⟩,⟨Z936,(R (R Z4791 u22 22) u86 86),Z7257,Z936⟩,⟨(R u36 Z1773 36),(R (R Z5371 u22 22) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2529 113),Z6120,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3619,Z6867,(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z7513 u88 88),(R Z1177 u88 88)⟩,⟨Z2013,(R (R Z5518 u90 90) u120 120),Z2013,Z2013⟩,⟨(R Z2776 u22 22),Z6248,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z510 u90 90),Z3832,Z7018,(R Z510 u90 90)⟩,⟨Z1375,(R (R Z5080 u22 22) u86 86),Z7643,Z1375⟩,⟨Z2146,(R (R Z5747 u112 112) u120 120),Z2146,Z2146⟩,⟨(R Z3013 u90 90),Z6428,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z717,(R (R Z4286 u22 22) u86 86),Z7148,Z717⟩,⟨Z1504,(R (R Z5232 u90 90) u120 120),Z1504,Z1504⟩,⟨Z2328,Z5990,Z2328,Z2328⟩,⟨Z3215,Z6575,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z162,Z3451,Z6766,Z162⟩,⟨Z967,(R Z4819 u90 90),(R Z7316 u88 88),Z967⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R (R Z5400 u22 22) u86 86) u120 120),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2550 49),Z6144,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z377,Z3670,Z6906,Z377⟩,⟨(R Z1205 u22 22),(R (R (R Z4970 u76 76) u90 90) u102 102),(R Z7537 u88 88),(R Z1205 u22 22)⟩,⟨Z2038,(R (R Z5552 u90 90) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z6302,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u44 Z580 44),Z3878,(R Z7054 u88 88),(R u44 Z580 44)⟩,⟨Z1400,Z5127,Z7688,Z1400⟩,⟨Z2172,(R Z5806 u102 102),Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z6462,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4454 u112 112),Z7181,(R u79 Z746 79)⟩,⟨(R Z1549 u90 90),(R Z5288 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2355,Z6027,Z2355,Z2355⟩,⟨(R u63 Z3234 63),Z6624,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3241 63),Z6639,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4502 u120 120),Z7190,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5299 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2360,Z6034,Z2360,Z2360⟩⟩,⟨⟨(R Z190 u100 100),Z3460,Z6777,(R Z190 u100 100)⟩,⟨Z973,Z4836,Z7330,Z973⟩,⟨Z1873,(R (R Z5406 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6156,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z386,Z3699,Z6915,Z386⟩,⟨Z1256,(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z7546 u88 88),Z1256⟩,⟨(R u36 Z2043 36),(R (R Z5562 u90 90) u112 112),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2875,Z6323,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z620 15),Z3885,Z7071,(R u15 Z620 15)⟩,⟨Z1406,Z5146,Z7708,Z1406⟩,⟨(R Z2183 u108 108),(R (R Z5812 u102 102) u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3261 127),Z6698,(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4698 u120 120),Z7217,(R u15 Z768 15)⟩,⟨Z1645,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1645,Z1645⟩,⟨(R (R Z2395 u102 102) u112 112),Z6064,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,Z6808,(R u65 Z233 65)⟩,⟨(R u116 Z1016 116),(R (R (R Z4905 u22 22) u76 76) u86 86),Z7411,(R u116 Z1016 116)⟩,⟨Z1927,(R (R Z5428 u90 90) u120 120),Z1927,Z1927⟩,⟨(R u113 Z2635 113),Z6190,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3749,Z6959,(R u65 Z434 65)⟩,⟨Z1295,(R Z5010 u76 76),Z7584,Z1295⟩,⟨Z2105,(R Z5605 u120 120),Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R Z6363 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z677,(R Z4070 u76 76),Z7098,Z677⟩,⟨(R Z1442 u90 90),(R Z5188 u112 112),Z7753,(R Z1442 u90 90)⟩,⟨(R u44 Z2243 44),(R Z5860 u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3153 127),Z6518,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6731,(R u65 Z66 65)⟩,⟨(R Z887 u22 22),(R (R Z4768 u22 22) u86 86),Z7240,(R Z887 u22 22)⟩,⟨Z1737,(R (R Z5356 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u49 Z2509 49),Z6099,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3585,Z6832,(R Z295 u102 102)⟩,⟨Z1130,(R Z4929 u76 76),(R Z7500 u88 88),Z1130⟩,⟨Z1943,Z5497,Z1943,Z1943⟩,⟨(R u113 Z2732 113),Z6220,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z481,Z3813,Z6993,Z481⟩,⟨Z1344,(R Z5050 u76 76),Z7611,Z1344⟩,⟨Z2135,(R (R Z5721 u102 102) u112 112),Z2135,Z2135⟩,⟨Z2989,Z6406,Z2989,Z2989⟩⟩,⟨⟨Z706,(R (R Z4190 u22 22) u86 86),Z7124,Z706⟩,⟨Z1482,(R (R Z5207 u22 22) u86 86),Z7832,Z1482⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5966,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3199,Z6548,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,Z6751,(R u65 Z126 65)⟩,⟨Z948,(R (R (R Z4796 u22 22) u86 86) u120 120),Z7270,Z948⟩,⟨Z1809,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3639,Z6884,(R u79 Z341 79)⟩,⟨Z1188,(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R Z7520 u88 88),Z1188⟩,⟨Z2024,(R Z5525 u90 90),Z2024,Z2024⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6258,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3854,Z7036,(R u15 Z531 15)⟩,⟨Z1388,(R (R Z5087 u22 22) u86 86),Z7650,Z1388⟩,⟨(R u44 Z2151 44),(R Z5791 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨Z722,(R (R (R Z4302 u22 22) u86 86) u120 120),Z7157,Z722⟩,⟨Z1513,(R Z5243 u112 112),Z1513,Z1513⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3220,Z6599,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3249 127),Z6650,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4546,Z7201,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5315 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2364,Z6039,Z2364,Z2364⟩⟩,⟨⟨Z194,Z3467,Z6792,Z194⟩,⟨Z981,(R Z4855 u112 112),Z7336,Z981⟩,⟨Z1896,(R (R Z5411 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2575 113),Z6166,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z397,Z3706,Z6924,Z397⟩,⟨Z1280,(R Z4980 u76 76),(R Z7553 u88 88),Z1280⟩,⟨(R u36 Z2047 36),(R (R Z5568 u90 90) u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2883,Z6346,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z645 79),(R Z3994 u90 90),(R Z7084 u88 88),(R u79 Z645 79)⟩,⟨Z1410,(R Z5159 u102 102),Z7728,Z1410⟩,⟨Z2187,(R Z5824 u112 112),Z2187,Z2187⟩,⟨Z3101,Z6492,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3265 63),Z6711,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4718 u112 112),Z7223,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2399 u102 102),Z6072,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z244,Z3546,Z6816,Z244⟩,⟨(R Z1045 u22 22),(R Z4910 u76 76),Z7422,(R Z1045 u22 22)⟩,⟨Z1931,Z5441,Z1931,Z1931⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6196,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z6970,(R u65 Z446 65)⟩,⟨Z1299,(R (R (R Z5025 u76 76) u102 102) u112 112),Z7590,Z1299⟩,⟨Z2110,(R (R Z5622 u102 102) u120 120),Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R Z6370 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z688,(R Z4100 u76 76),Z7107,Z688⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5194 u22 22) u86 86) u90 90),Z7764,(R (R Z1446 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z5869 u112 112) u120 120),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3164 127),Z6531,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,Z6735,(R u65 Z70 65)⟩,⟨(R Z914 u90 90),(R Z4781 u120 120),Z7247,(R Z914 u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5364 u22 22) u86 86) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),Z6104,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3596,Z6846,(R (R Z299 u86 86) u102 102)⟩,⟨Z1142,(R (R Z4934 u76 76) u120 120),(R Z7504 u88 88),Z1142⟩,⟨Z2001,(R Z5509 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2743 113),Z6230,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z485,Z3823,Z7000,Z485⟩,⟨Z1356,(R (R Z5054 u76 76) u120 120),Z7622,Z1356⟩,⟨(R u44 Z2139 44),Z5732,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2994,Z6412,Z2994,Z2994⟩⟩,⟨⟨Z710,(R Z4238 u112 112),Z7130,Z710⟩,⟨Z1495,(R Z5218 u112 112),Z1495,Z1495⟩,⟨(R u44 Z2265 44),Z5978,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3208,Z6562,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,Z6755,(R u65 Z130 65)⟩,⟨Z952,Z4800,Z7288,Z952⟩,⟨(R Z1815 u100 100),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2538 113),Z6135,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z349,Z3647,Z6891,Z349⟩,⟨Z1192,(R Z4953 u76 76),(R Z7524 u88 88),Z1192⟩,⟨Z2029,(R (R Z5533 u90 90) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2811 63),Z6280,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3862,Z7040,(R u79 Z556 79)⟩,⟨Z1393,(R Z5104 u90 90),Z7665,Z1393⟩,⟨Z2155,(R (R Z5798 u102 102) u112 112),Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6452,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4327,Z7168,(R u15 Z730 15)⟩,⟨(R Z1525 u22 22),Z5261,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨Z3224,Z6607,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3253 127),Z6667,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4630,(R Z7205 u88 88),(R u15 Z760 15)⟩,⟨Z1606,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1606,Z1606⟩,⟨Z2369,Z6050,Z2369,Z2369⟩⟩,⟨⟨(R u1 Z206 1),Z3493,(R Z6796 u88 88),(R u1 Z206 1)⟩,⟨Z999,(R Z4879 u112 112),Z7355,Z999⟩,⟨Z1913,(R (R (R Z5415 u22 22) u86 86) u120 120),Z1913,Z1913⟩,⟨(R u49 Z2610 49),Z6174,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3732,(R Z6947 u88 88),(R Z403 u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z4987 u76 76) u112 112),(R Z7566 u88 88),(R Z1286 u90 90)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R Z5577 u90 90) u112 112),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u49 Z2920 49),(R Z6352 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4018,(R Z7088 u88 88),(R u79 Z656 79)⟩,⟨Z1414,(R Z5168 u112 112),Z7739,Z1414⟩,⟨Z2229,(R Z5840 u120 120),Z2229,Z2229⟩,⟨(R u116 Z3112 116),Z6500,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3269 63),(R Z6717 u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4737 u76 76) u90 90),Z7228,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5340 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6079,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3557,Z6820,(R Z268 u22 22)⟩,⟨Z1064,(R (R Z4918 u76 76) u120 120),Z7433,Z1064⟩,⟨Z1935,Z5457,Z1935,Z1935⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6203,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3764,Z6975,(R u65 Z452 65)⟩,⟨Z1303,(R Z5036 u76 76),Z7596,Z1303⟩,⟨Z2121,(R Z5649 u112 112),Z2121,Z2121⟩,⟨Z2961,(R Z6378 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z694,(R Z4114 u76 76),Z7111,Z694⟩,⟨Z1465,(R (R (R Z5199 u22 22) u86 86) u102 102),Z7799,Z1465⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5955,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3177,Z6536,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z6739,(R u1 Z91 1)⟩,⟨Z927,(R (R Z4787 u22 22) u86 86),Z7253,Z927⟩,⟨(R u36 Z1770 36),(R (R Z5368 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2526 113),(R Z6114 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3615,Z6854,(R u15 Z314 15)⟩,⟨Z1171,(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7510 u88 88),Z1171⟩,⟨Z2007,(R Z5515 u90 90),Z2007,Z2007⟩,⟨Z2753,(R Z6238 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z507 u76 76),Z3829,Z7014,(R Z507 u76 76)⟩,⟨Z1369,(R (R Z5076 u22 22) u86 86),Z7636,Z1369⟩,⟨Z2143,(R Z5739 u112 112),Z2143,Z2143⟩,⟨Z3005,Z6422,Z3005,Z3005⟩⟩,⟨⟨Z714,(R (R Z4266 u22 22) u86 86),Z7136,Z714⟩,⟨Z1500,(R Z5228 u90 90),Z1500,Z1500⟩,⟨Z2319,Z5984,Z2319,Z2319⟩,⟨Z3212,Z6567,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3433,Z6762,(R u36 Z159 36)⟩,⟨Z964,(R Z4815 u90 90),(R Z7309 u88 88),Z964⟩,⟨(R u36 Z1822 36),(R (R Z5397 u22 22) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z369,Z3665,Z6900,Z369⟩,⟨Z1202,(R (R Z4966 u76 76) u90 90),(R Z7530 u88 88),Z1202⟩,⟨Z2033,(R (R Z5539 u90 90) u120 120),Z2033,Z2033⟩,⟨(R u63 Z2826 63),Z6292,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u44 Z569 44),Z3874,Z7044,(R u44 Z569 44)⟩,⟨Z1397,(R (R Z5112 u90 90) u120 120),Z7674,Z1397⟩,⟨Z2169,(R Z5802 u102 102),Z2169,Z2169⟩,⟨(R u127 Z3050 127),Z6458,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4410 u90 90) u120 120),Z7176,(R u79 Z743 79)⟩,⟨Z1542,(R Z5277 u102 102),Z1542,Z1542⟩,⟨Z2351,Z6023,Z2351,Z2351⟩,⟨Z3228,Z6616,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3257 127),Z6672,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4658 u112 112),(R Z7213 u88 88),(R u15 Z764 15)⟩,⟨Z1629,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1629,Z1629⟩,⟨Z2380,Z6056,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R Z6802 u88 88),(R u65 Z225 65)⟩,⟨(R u116 Z1006 116),(R Z4894 u112 112),(R Z7399 u88 88),(R u116 Z1006 116)⟩,⟨(R Z1922 u102 102),(R Z5419 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6184,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3742,(R Z6952 u88 88),(R u1 Z414 1)⟩,⟨Z1291,(R Z5005 u76 76),Z7574,Z1291⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5585 u90 90) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u49 Z2929 49),(R Z6358 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4054 u76 76),(R Z7094 u88 88),(R u79 Z660 79)⟩,⟨Z1427,Z5178,Z7747,Z1427⟩,⟨(R Z2237 u108 108),(R Z5853 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6506,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3291 127),Z6722,(R u65 Z62 65)⟩,⟨Z864,(R (R Z4747 u76 76) u112 112),Z7234,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6094,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3572,Z6827,(R Z273 u22 22)⟩,⟨(R Z1072 u86 86),(R Z4922 u76 76),(R Z7489 u88 88),(R Z1072 u86 86)⟩,⟨Z1939,(R (R Z5478 u102 102) u120 120),Z1939,Z1939⟩,⟨(R u49 Z2707 49),Z6210,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z471,Z3771,Z6982,Z471⟩,⟨Z1307,(R (R Z5043 u76 76) u112 112),Z7604,Z1307⟩,⟨Z2130,(R Z5694 u112 112),Z2130,Z2130⟩,⟨Z2978,(R Z6398 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z702,Z4158,Z7118,Z702⟩,⟨Z1478,(R (R Z5203 u22 22) u86 86),Z7819,Z1478⟩,⟨(R u44 Z2255 44),Z5960,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3194,Z6543,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,Z6747,(R u65 Z115 65)⟩,⟨Z937,(R (R Z4792 u22 22) u86 86),Z7258,Z937⟩,⟨Z1784,(R (R Z5372 u22 22) u86 86),Z1784,Z1784⟩,⟨(R u113 Z2530 113),Z6122,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3620,Z6868,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R (R Z4945 u22 22) u76 76) u86 86),(R Z7514 u88 88),(R Z1179 u88 88)⟩,⟨Z2015,(R Z5519 u90 90),Z2015,Z2015⟩,⟨(R Z2778 u22 22),Z6250,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3842,Z7020,(R (R Z511 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5081 u22 22) u86 86),Z7644,Z1376⟩,⟨(R u44 Z2147 44),(R Z5748 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3014 u90 90),Z6434,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z718,(R (R Z4290 u22 22) u86 86),Z7150,Z718⟩,⟨Z1506,Z5236,Z1506,Z1506⟩,⟨Z2329,Z5991,Z2329,Z2329⟩,⟨Z3216,Z6576,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z173,Z3452,Z6767,Z173⟩,⟨Z969,(R (R Z4822 u90 90) u112 112),(R Z7319 u88 88),Z969⟩,⟨(R u36 Z1831 36),(R (R Z5402 u22 22) u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2551 49),Z6146,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z378,Z3672,Z6907,Z378⟩,⟨Z1235,(R (R Z4972 u76 76) u90 90),(R Z7538 u88 88),Z1235⟩,⟨Z2039,(R (R Z5554 u90 90) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2850 127),Z6304,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u44 Z581 44),Z3880,Z7055,(R u44 Z581 44)⟩,⟨Z1401,Z5136,Z7689,Z1401⟩,⟨Z2179,(R (R Z5807 u102 102) u112 112),Z2179,Z2179⟩,⟨(R u127 Z3061 127),Z6463,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4458 u120 120),Z7184,(R u79 Z747 79)⟩,⟨(R Z1550 u86 86),(R Z5289 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2356,Z6028,Z2356,Z2356⟩,⟨(R u63 Z3235 63),Z6626,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37087 ok37087)
