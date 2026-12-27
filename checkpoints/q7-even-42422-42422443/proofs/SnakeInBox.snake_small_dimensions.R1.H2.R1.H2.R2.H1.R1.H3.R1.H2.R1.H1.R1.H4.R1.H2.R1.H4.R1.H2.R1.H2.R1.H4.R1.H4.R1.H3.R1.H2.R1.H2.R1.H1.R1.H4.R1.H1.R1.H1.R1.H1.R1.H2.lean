import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s20569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (node (lf 101166412513416) (lf 1080987063388209204) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510599237781) (lf 990882084955062308) (lf 121510599237781) (lf 121510599237781)) (lf 2105473)) (node (node (lf 5033517067) (lf 7822257235954015617040) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 122609505796108) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853149) (lf 108864268189756) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 117108525670533) (lf 94569274638376) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538661785629) (lf 6789140484234552836104) (lf 33538661785629) (lf 33538661785629)) (lf 6912794663) (lf 3375481)) (node (node (lf 1826971) (lf 981879282806980652) (lf 1826971) (lf 1826971)) (node (lf 14765654212) (lf 90169885884436) (lf 14765654212) (lf 14765654212)) (lf 7986667575) (lf 783720904101576748))) (node (node (node (lf 1597587) (lf 1008923977362178134) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 936839988938145830) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3187075)) (node (node (lf 5301985295) (lf 9150566924451595370512) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1004400584847409194) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 972885278631592004) (lf 1827031) (lf 1827031)) (lf 3178821)) (node (node (lf 14563860617) (lf 837761893560385576) (lf 14563860617) (lf 14563860617)) (node (lf 17248526521) (lf 7969885227341442498568) (lf 17248526521) (lf 17248526521)) (lf 7315742795) (lf 3408255)) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 62127843434513) (lf 114359142055956) (lf 62127843434513) (lf 62127843434513)) (lf 140754200477880) (lf 1135014320024813612))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 131956025983066) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711950553) (lf 972870985248866346) (lf 16711950553) (lf 16711950553)) (lf 3457297)) (node (node (lf 5436088337) (lf 6715389547731715719196) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119913) (lf 1004417079266902084) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 114362765934666) (lf 876647) (lf 876647)) (lf 3408215)) (node (node (lf 6107389979) (lf 136350717116456) (lf 6107389979) (lf 6107389979)) (node (lf 1459212463387459588) (lf 90166933094412) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7584211023) (lf 878296495806578716)) (node (node (lf 96218610196615) (lf 9298167914032467279916) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 91270471270436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846119099) (lf 113262784528436))) (node (node (node (lf 7305658333200028598407) (lf 8043555114444149587984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485265) (lf 9150593986731289870426) (lf 3154485265) (lf 3154485265)) (node (lf 1810525) (lf 120958225186866) (lf 1810525) (lf 1810525)) (lf 3260709)) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 14966980688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 990910672257384536) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 103914386186389) (lf 9298167911833444024360) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 972885277557686284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584194641) (lf 774711505823563816)) (node (node (lf 57728185999399) (lf 9150539919346505515054) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972369429) (lf 882795693897973796) (lf 48933972369429) (lf 48933972369429)) (lf 1007735) (lf 13087752250)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008919579315667022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 123157516910646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117540287063797563540) (lf 11006738468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8658034801)) (node (node (lf 13624369291) (lf 116557896908816) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1004396185324437524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980386013) (lf 972880880853516348) (lf 16980386013) (lf 16980386013)) (lf 3424567)) (node (node (lf 5838921751) (lf 8043555127638289121320) (lf 5838921751) (lf 5838921751)) (node (lf 12685107373) (lf 747672311913824264) (lf 12685107373) (lf 12685107373)) (lf 16577781927) (lf 3506553)) (node (node (lf 122056126677134) (lf 6863008545114027376684) (lf 122056126677134) (lf 122056126677134)) (node (lf 100949364644900102929465358) (lf 7748434233061047418900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577650871) (lf 878304193461829676))) (node (node (node (lf 1409359877) (lf 1008926176385433690) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 131955220676686) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 972868786225610790) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 13892722831) (lf 9298239956233342550032) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1004423674591936554) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537232) (lf 107759388131396) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293509)) (node (node (lf 14564139157) (lf 1134999473396023336) (lf 14564139157) (lf 14564139157)) (node (lf 2097340) (lf 972852293282758664) (lf 2097340) (lf 2097340)) (lf 16040943787) (lf 107214866432035)) (node (node (lf 88255274414891845003001860) (lf 136350985551916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16174948559) (lf 972858890352525332) (lf 16174948559) (lf 16174948559)) (lf 2056315) (lf 13087653934))) (node (node (node (lf 2617319431) (lf 756683905725431824) (lf 2617319431) (lf 2617319431)) (node (lf 12617883812) (lf 136354475212896) (lf 12617883812) (lf 12617883812)) (node (lf 104576584825608357357961242) (lf 101167015591986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293461)) (node (node (lf 13959831694) (lf 8264916049926136627228) (lf 13959831694) (lf 13959831694)) (node (lf 16711622839) (lf 1004417079401119814) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 118760812511306) (lf 1925349) (lf 1925349)) (lf 3359067)) (node (node (lf 14698127515) (lf 8043735271623384268840) (lf 14698127515) (lf 14698127515)) (node (lf 15369674949) (lf 91266444738572) (lf 15369674949) (lf 15369674949)) (lf 16175194343) (lf 13087506460)) (node (node (lf 6715398561535624495238) (lf 927837185984856110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361361107) (lf 765702103854563364) (lf 133605361361107) (lf 133605361361107)) (lf 14020102025499227553884) (lf 123158389325876))) (node (node (node (lf 1188972292462395396) (lf 9297933711458680799248) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7583686673) (lf 9298276037806919712880) (lf 7583686673) (lf 7583686673)) (node (lf 68725718605909) (lf 107764488110136) (lf 68725718605909) (lf 68725718605909)) (lf 3211559)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 14496235583) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 14496399448) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 120956816408724) (lf 6715398563727063498796) (lf 120956816408724) (lf 120956816408724)) (node (lf 14698537163) (lf 972888576092618764) (lf 14698537163) (lf 14698537163)) (lf 16175186128) (lf 107213658423336)) (node (node (lf 7046766629) (lf 12214255668) (lf 7046766629) (lf 7046766629)) (node (lf 51133264076869) (lf 7969903257133114802212) (lf 51133264076869) (lf 51133264076869)) (lf 115457138689183988937637950) (lf 981891933633462330)))) (node (node (node (node (lf 1597573) (lf 963886881576763476) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 9150593966940080570422) (lf 129204361732267) (lf 129204361732267)) (node (lf 990910679573102740) (lf 7969822193439333613606) (lf 990910679573102740) (lf 990910679573102740)) (lf 17249050849)) (node (node (lf 80999653353768227677749252) (lf 138548129792016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 14966489108) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353181) (lf 103361341620284) (lf 16980353181) (lf 16980353181)) (lf 3211577)) (node (node (lf 1761431) (lf 9297933724652820332584) (lf 1761431) (lf 1761431)) (node (lf 139100906021037) (lf 801715507442368520) (lf 139100906021037) (lf 139100906021037)) (lf 66528037642281) (lf 3375485)) (node (node (lf 303139) (lf 9150404810258172526636) (lf 303139) (lf 303139)) (node (lf 8781650092566125297862) (lf 7231970434992514236436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66527500640313) (lf 954870334929666092))) (node (node (node (lf 2483134469) (lf 1117015863829921888) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (node (lf 66526963769429) (lf 11140923430) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 13892706439) (lf 6862945485923151052828) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685277862) (lf 11945893938) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 106390194929471083827036192) (lf 111063962566726) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293511)) (node (node (lf 118759605059732) (lf 102265856147496) (lf 118759605059732) (lf 118759605059732)) (node (lf 581699) (lf 9127657480) (lf 581699) (lf 581699)) (lf 68727060930661) (lf 954870333050617872)) (node (node (lf 8412490009117514285188) (lf 8855392013067104190508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16174948497) (lf 9932996628) (lf 16174948497) (lf 16174948497)) (lf 8389615675) (lf 981891932828155950))) (node (node (node (lf 10134560903) (lf 6420241635954756255760) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 138555109113976) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439131) (lf 107764085456946) (lf 121510733439131) (lf 121510733439131)) (lf 3490077)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 1004417079669555274) (lf 16711622825) (lf 16711622825)) (node (lf 1925351) (lf 115462680232016) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 14698111115) (lf 9298113868637915480104) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 93465736462348) (lf 47834057990151) (lf 47834057990151)) (lf 16040911023) (lf 981891931620196380)) (node (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 828752498369429540) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025498287898684) (lf 927848737836482614))) (node (node (node (lf 9731907717) (lf 9150368766067990708240) (lf 9731907717) (lf 9731907717)) (node (lf 7583637521) (lf 1004403881100640264) (lf 7583637521) (lf 7583637521)) (node (lf 53332555767837) (lf 101162318364728) (lf 53332555767837) (lf 53332555767837)) (lf 3244331)) (node (node (lf 10182981046450943836164) (lf 9150548916650155622428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126003273486450842) (lf 14967079004) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7315693605) (lf 884840) (lf 7315693605) (lf 7315693605)) (lf 3178861)) (node (node (lf 270359) (lf 8264925065921484406828) (lf 270359) (lf 270359)) (node (lf 14832771275) (lf 14093533196) (lf 14832771275) (lf 14832771275)) (lf 16577880243) (lf 13087604776)) (node (node (lf 7046766601) (lf 14227767348) (lf 7046766601) (lf 7046766601)) (node (lf 12544200349672429731860) (lf 936838889694953508) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105567) (lf 1135014320964337722)))) (node (node (node (node (lf 1597575) (lf 1080980471888609364) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810658) (lf 131953878499386) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103367511432038939215151126) (lf 107763280150566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248952545)) (node (node (lf 9887652997286160605188) (lf 9298113855443775946768) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538661720085) (lf 122606553235492) (lf 33538661720085) (lf 33538661720085)) (node (lf 778327) (lf 108864805060676) (lf 778327) (lf 778327)) (lf 3506491)) (node (node (lf 10134659209) (lf 7895990182247599030312) (lf 10134659209) (lf 10134659209)) (node (lf 1135011022429847708) (lf 846751503984590856) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 13282196222757368004648) (lf 3506557)) (node (node (lf 1351843) (lf 8855274919476792344620) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 107762072190996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872496543862660726840) (lf 1008913530458210348))) (node (node (node (lf 4630814725) (lf 1135039060579942512) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 119861129461846) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101272279) (lf 108863060230186) (lf 15101272279) (lf 15101272279)) (lf 3178765)) (node (node (lf 1140957193) (lf 9150341751067296202780) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 14966784056) (lf 1515577) (lf 1515577)) (node (lf 1153045214564942040) (lf 972886378411655238) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490127)) (node (node (lf 3959660571) (lf 116559507521576) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 765702099425329164) (lf 1630403) (lf 1630403)) (lf 13429788193594314407980) (lf 1116982327450206224)) (node (node (lf 30239724216359) (lf 9150566939844758159404) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 7969741127546529169444) (lf 50033618231379) (lf 50033618231379)) (lf 16980598971) (lf 1135014320159031342))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 130853629149350) (lf 9150593983432754987092) (lf 130853629149350) (lf 130853629149350)) (node (lf 8191345281055680184474) (lf 115460666966066) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522847)) (node (node (lf 12013707411) (lf 1008892084880834588) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1004418179583852624) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 8117540285406610391122) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 33537050976269) (lf 8855419032465845207080) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 12348489740) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129856946281) (lf 1116978477548462108)) (node (node (lf 57727112241189) (lf 123156980039726) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 846766896878944292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153060609606779068) (lf 1008913531129298998))) (node (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 14966390792) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 7748515319844572790844) (lf 139103322218715) (lf 139103322218715)) (lf 3211569)) (node (node (lf 117108525670547) (lf 6420241649148895789096) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064504349) (lf 972852292208394248) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3342701)) (node (node (lf 778263) (lf 819749693805723692) (lf 778263) (lf 778263)) (node (lf 120960239354052) (lf 7248609292) (lf 120960239354052) (lf 120960239354052)) (lf 2023543) (lf 1008913530189774888)) (node (node (lf 101716168335497) (lf 16643981364) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330785989) (lf 8117540260117842952228) (lf 121510330785989) (lf 121510330785989)) (lf 2023663) (lf 14631329882))))) (node (node (node (node (node (lf 90117) (lf 954876383787122766) (lf 90117) (lf 90117)) (node (lf 101166412497032) (lf 102266795671606) (lf 101166412497032) (lf 101166412497032)) (node (lf 119311307415701) (lf 120957285662756) (lf 119311307415701) (lf 119311307415701)) (lf 8658067577)) (node (node (lf 11476787339) (lf 8855274904083629555728) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 122610042732556) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101305045) (lf 909830485801779260) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 954848892909928580) (lf 7600833269868454576168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570810925) (lf 7969732104954111623176) (lf 68723570810925) (lf 68723570810925)) (lf 16040911047) (lf 3408249)) (node (node (lf 1237135) (lf 1008900880973856812) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 91269397528596) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 878297596391964716))) (node (node (node (lf 7158066364012550996100) (lf 1080981565829988387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 9150593969139103825978) (lf 3020251173) (lf 3020251173)) (node (lf 9076798002144061571222) (lf 114360350015526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 9731956875) (lf 8855446040869469945872) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 1004410480452206634) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827023) (lf 972885278900027460) (lf 1827023) (lf 1827023)) (lf 3195205)) (node (node (lf 14564139159) (lf 11274715176) (lf 14564139159) (lf 14564139159)) (node (lf 1540280) (lf 7969903241739952013320) (lf 1540280) (lf 1540280)) (lf 7315742763) (lf 3473791)) (node (node (lf 29140078370853) (lf 117659287601196) (lf 29140078370853) (lf 29140078370853)) (node (lf 62128917192721) (lf 7969939277134040809492) (lf 62128917192721) (lf 62128917192721)) (lf 1153058410315055288) (lf 107214061076526))) (node (node (node (lf 13221666949) (lf 9150287701274697891856) (lf 13221666949) (lf 13221666949)) (node (lf 103365704237220) (lf 136354072559706) (lf 103365704237220) (lf 103365704237220)) (node (lf 1117015867454570708) (lf 118758665027626) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490065)) (node (node (lf 82209907356971112272592904) (lf 6862963500321660567580) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1405154423445291048) (lf 1004418178778546244) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 942187) (lf 115462277578826) (lf 942187) (lf 942187)) (lf 3424599)) (node (node (lf 10537361555) (lf 138549740404776) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 90167201529868) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7584210991) (lf 107212853116956)) (node (node (lf 127005338443943) (lf 9150666019036560490540) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 7674611236765148987428) (lf 120410953392339) (lf 120410953392339)) (lf 9298289549712696230074) (lf 116561319460916))) (node (node (node (lf 1122313) (lf 8264916043329066860560) (lf 1122313) (lf 1122313)) (node (lf 7583686701) (lf 9150666044325327929434) (lf 7583686701) (lf 7583686701)) (node (lf 53332555817045) (lf 11946229810) (lf 53332555817045) (lf 53332555817045)) (lf 3309861)) (node (node (lf 14161240211) (lf 119857237147676) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 14093533247) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1597603) (lf 120960775323736) (lf 1597603) (lf 1597603)) (lf 3195235)) (node (node (lf 121506572230805) (lf 9150666016837537234984) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 107759119400972) (lf 1663051) (lf 1663051)) (lf 7584161873) (lf 774711499381112872)) (node (node (lf 57727112241161) (lf 9298113871936450363438) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 882795694166409252) (lf 51132995625029) (lf 51132995625029)) (lf 1007727) (lf 927848738104918074)))) (node (node (node (node (lf 1106053) (lf 1080977173353726030) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 131953610063926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990910679573217428) (lf 8117369124431514189862) (lf 990910679573217428) (lf 990910679573217428)) (lf 8658034785)) (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 1004403881905946644) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101304989) (lf 118759872987196) (lf 15101304989) (lf 15101304989)) (lf 3506487)) (node (node (lf 1237139) (lf 8264916056523206393896) (lf 1237139) (lf 1237139)) (node (lf 12685107357) (lf 747672312182259720) (lf 12685107357) (lf 12685107357)) (lf 15503777959) (lf 3539321)) (node (node (lf 2214830097) (lf 100067101294636) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 97866467393556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2039929) (lf 11544059948))) (node (node (node (lf 2483101701) (lf 1080983770423492698) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 138552290541646) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287348821) (lf 118758396592166) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)) (node (node (lf 11745222795) (lf 6346436651858344083484) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 122606955888682) (lf 101717107859607) (lf 101717107859607)) (node (lf 106389051217826615441096736) (lf 13154189380) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3342661)) (node (node (lf 14564139145) (lf 100066832859176) (lf 14564139145) (lf 14564139145)) (node (lf 2097336) (lf 972852293551194120) (lf 2097336) (lf 2097336)) (lf 16846250155) (lf 774708755769425936)) (node (node (lf 88255274414894044026257412) (lf 138550008840236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027448465) (lf 118757188632596) (lf 14027448465) (lf 14027448465)) (lf 8389615731) (lf 927848737299611694))) (node (node (node (lf 4764803079) (lf 92368640737296) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 7674692309255023198258) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229)) (node (node (lf 114358941237384) (lf 8855211860285916020764) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416639145) (lf 1004418178912763974) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 990902975675990090) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 12550627475) (lf 8265096200508301541416) (lf 12550627475) (lf 12550627475)) (node (lf 14295801989) (lf 91266713174028) (lf 14295801989) (lf 14295801989)) (lf 16175194319) (lf 927848736091652124)) (node (node (lf 8486322024707362447522) (lf 954858784151732270) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410819158163) (lf 7305712384087305895972) (lf 120410819158163) (lf 120410819158163)) (lf 14020102025499227553852) (lf 138551552344116))) (node (node (node (lf 1188972292932182020) (lf 783705503489703952) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3020234769) (lf 1004384089891045384) (lf 3020234769) (lf 3020234769)) (node (lf 51133398294557) (lf 114361557975096) (lf 51133398294557) (lf 51133398294557)) (lf 3309863)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (node (lf 138001394393259) (lf 14967046232) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 120953527664732) (lf 7047258181) (lf 7047258181)) (lf 3228009)) (node (node (lf 120958896808090) (lf 6862972516317008347180) (lf 120958896808090) (lf 120958896808090)) (node (lf 14698504331) (lf 972891874627551244) (lf 14698504331) (lf 14698504331)) (lf 140753663541456) (lf 878301994170105896)) (node (node (lf 57727112224777) (lf 1135007169977434164) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076821) (lf 909817291662245924) (lf 51133264076821) (lf 51133264076821)) (lf 2105595) (lf 1008913531397734458)))) (node (node (node (node (lf 1138823) (lf 981901280086278228) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 9298276005921082507318) (lf 102815948431499) (lf 102815948431499)) (node (lf 1761367) (lf 828753597881057318) (lf 1761367) (lf 1761367)) (lf 2105597)) (node (node (lf 9887652990688889487364) (lf 9150512881256066826256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286629) (lf 1004403882979688484) (lf 33538930286629) (lf 33538930286629)) (node (lf 9298167940976811344028) (lf 12617318460) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3359035)) (node (node (lf 14429642899) (lf 783718697629237288) (lf 14429642899) (lf 14429642899)) (node (lf 12684992669) (lf 97865662087176) (lf 12684992669) (lf 12684992669)) (lf 13282196226605860044900) (lf 3391869)) (node (node (lf 319523) (lf 9297978762848117375020) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 7748479269057321205780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710259417176) (lf 963877534184423468))) (node (node (node (lf 4630618117) (lf 1117015865977405536) (lf 4630618117) (lf 4630618117)) (node (lf 4094009357) (lf 131955623329876) (lf 4094009357) (lf 4094009357)) (node (lf 1549291054346977364) (lf 11140956198) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3227913)) (node (node (lf 13892968591) (lf 92369446043676) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685277846) (lf 11946156082) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890961617) (lf 114362497499206) (lf 123709890961617) (lf 123709890961617)) (lf 3162443)) (node (node (lf 118759605059720) (lf 8855274917277769089064) (lf 118759605059720) (lf 118759605059720)) (node (lf 614467) (lf 9127690248) (lf 614467) (lf 614467)) (lf 68727060930605) (lf 963877532305375248)) (node (node (lf 1026913085091496068) (lf 9150539918246993887276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 132506252353681) (lf 6789149506826970382372) (lf 132506252353681) (lf 132506252353681)) (lf 8255332443) (lf 1008913530592428078))) (node (node (node (lf 11208302727) (lf 774698304234946576) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 9150593980134220103758) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 108863597101106) (lf 138003407855819) (lf 138003407855819)) (lf 3522845)) (node (node (lf 5570207763) (lf 9150368772665060474908) (lf 5570207763) (lf 5570207763)) (node (lf 2039993) (lf 1004418179181199434) (lf 2039993) (lf 2039993)) (node (lf 1990887) (lf 972891875701358672) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 14698373275) (lf 8265105207707556298792) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 11945787404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040714415) (lf 1008913529384468508)) (node (node (lf 1384489) (lf 7822239238048180518958) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 828752498637864996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105067049149) (lf 954870335600754742))) (node (node (node (lf 11342520453) (lf 9664102416) (lf 11342520453) (lf 11342520453)) (node (lf 1369155862459154472) (lf 1004410478170505224) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 68725987057693) (lf 12348883000) (lf 68725987057693) (lf 68725987057693)) (lf 3309867)) (node (node (lf 10182981059645083369476) (lf 9150566931048665137180) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126003273486385306) (lf 1826920) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 6778560549) (lf 3195245)) (node (node (lf 221207) (lf 8855220876281263800364) (lf 221207) (lf 221207)) (node (lf 14832722117) (lf 118754504278028) (lf 14832722117) (lf 14832722117)) (lf 16846315699) (lf 954870334661230632)) (node (node (lf 57728185999369) (lf 14362001460) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510599237843) (lf 114360215797796) (lf 121510599237843) (lf 121510599237843)) (lf 2056439) (lf 13826023502)))) (node (node (node (node (lf 1204363) (lf 1117009268907638868) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 136351925076026) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215052822) (lf 7969885243834116915238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105585)) (node (node (lf 1171471) (lf 8855401004873196158992) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782372) (lf 14966620196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 778319) (lf 7969939303522319876164) (lf 778319) (lf 778319)) (lf 3522875)) (node (node (lf 12416376981) (lf 8264925063722461151272) (lf 12416376981) (lf 12416376981)) (node (lf 516155) (lf 103363220307976) (lf 516155) (lf 516155)) (lf 1925227) (lf 3539325)) (node (node (lf 1368227) (lf 9150422824656682041388) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 7969903248337021779988) (lf 1712209) (lf 1712209)) (lf 113643749955258445145505848) (lf 1080971124496269356))) (node (node (node (lf 10000343173) (lf 1135043458626453624) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 123159664394326) (lf 59927477723173) (lf 59927477723173)) (node (lf 16711885015) (lf 7969930282029413957674) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 44531361882121) (lf 9297915703657241051164) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 14966816828) (lf 31339772813353) (lf 31339772813353)) (node (lf 1153045214564942032) (lf 118760544075846) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244369)) (node (node (lf 6107144219) (lf 117659019165736) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 828752495148040204) (lf 1663171) (lf 1663171)) (lf 13429788191944845590572) (lf 1116999919636250640)) (node (node (lf 88859811084653856798556166) (lf 9298140892434703007788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 8117315080136474017828) (lf 63228026200147) (lf 63228026200147)) (lf 16846315739) (lf 107214597963828))) (node (node (node (lf 11208417415) (lf 7600833256674315042832) (lf 11208417415) (lf 11208417415)) (node (lf 130853629149326) (lf 9150666041026793046100) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956933029675162) (lf 8117540267814424346674) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178789)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 1004421478118785104) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 118761349382226) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 85837127663781805736280084) (lf 9150566937645734903848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 972880879511109644) (lf 963883583311200390) (lf 963883583311200390)) (lf 7584211053) (lf 1116999920441557020)) (node (node (lf 3825541159) (lf 131953073193006) (lf 3825541159) (lf 3825541159)) (node (lf 1744981) (lf 103365099356196) (lf 1744981) (lf 1744981)) (lf 139104999932092) (lf 1080971125167358006))) (node (node (node (lf 1006739467) (lf 7822239221555506102288) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 122605478772748) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832853205) (lf 882808888037507132) (lf 14832853205) (lf 14832853205)) (lf 3244337)) (node (node (lf 10537312389) (lf 774711498374479912) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860085) (lf 74773770108936) (lf 68723570860085) (lf 68723570860085)) (lf 7047274567) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 837764092583641132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13960298692) (lf 851980) (lf 13960298692) (lf 13960298692)) (lf 8121147479) (lf 1080971124227833896)) (node (node (lf 101716168319113) (lf 16912449588) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510330785941) (lf 972867686445547556) (lf 121510330785941) (lf 121510330785941)) (lf 2023647) (lf 15033983072))))) (node (node (node (node (node (lf 548869) (lf 963883583041880142) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 90167202086948) (lf 121510330671253) (lf 121510330671253)) (lf 8658067569)) (node (node (lf 13624270987) (lf 9150422809263519252496) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 14966161420) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103322218709) (lf 114361826410556) (lf 139103322218709) (lf 139103322218709)) (lf 3359031)) (node (node (lf 1237015) (lf 7822194198753371848744) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 738665112659066888) (lf 68723570810909) (lf 68723570810909)) (lf 16040911015) (lf 3424633)) (node (node (lf 1826967) (lf 1080958476085526572) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 93468420816916) (lf 44535523139655) (lf 44535523139655)) (lf 16577880279) (lf 107213926858796))) (node (node (node (lf 1089541) (lf 1117010368419266646) (lf 1089541) (lf 1089541)) (node (lf 3020251149) (lf 9150666026733141884986) (lf 3020251149) (lf 3020251149)) (node (lf 9076798002144061472918) (lf 115459861659686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847)) (node (node (lf 9731956871) (lf 9150593946049359642640) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 1004417077522071594) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 118760409858116) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 12416360585) (lf 1008898681950601256) (lf 12416360585) (lf 12416360585)) (node (lf 17181409464) (lf 114358336749576) (lf 17181409464) (lf 17181409464)) (lf 7181262891) (lf 3506559)) (node (node (lf 88253503491431971867082756) (lf 123156845821996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1513271052884099088) (lf 115458653700116) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 136905708208312) (lf 878301994572759086))) (node (node (node (lf 13221798021) (lf 6346436645261274316816) (lf 13221798021) (lf 13221798021)) (node (lf 11611226276) (lf 138553095848026) (lf 11611226276) (lf 11611226276)) (node (lf 1794139) (lf 120957688315946) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 114908697059465) (lf 94568469331996) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 122608700719172) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 972888577166475338) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135)) (node (node (lf 10537361547) (lf 7822347321140702724136) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 891803990382395404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449731119) (lf 878301993364799516)) (node (node (lf 100616656707719) (lf 9298276000423524368428) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092925651) (lf 7969759141945038684196) (lf 133605092925651) (lf 133605092925651)) (lf 2072701) (lf 117660831105076))) (node (node (node (lf 1188959098322862084) (lf 8855211853688846254096) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154452497) (lf 9150666047623862812768) (lf 3154452497) (lf 3154452497)) (node (lf 68725987057755) (lf 11946262578) (lf 68725987057755) (lf 68725987057755)) (lf 3326245)) (node (node (lf 14161436819) (lf 123155772080156) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 14966997074) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 118754504409176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228003)) (node (node (lf 121508719730837) (lf 9298239969427482083368) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328513094792527882) (lf 972886377069330444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140753663541456) (lf 878296496611885096)) (node (node (lf 3825541157) (lf 9150593962542034059310) (lf 3825541157) (lf 3825541157)) (node (lf 51132995624981) (lf 107763145932836) (lf 51132995624981) (lf 51132995624981)) (lf 1007679) (lf 954870335869190202)))) (node (node (node (node (lf 1138821) (lf 1117005970372755534) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 138550679928886) (lf 102816082665643) (lf 102816082665643)) (node (lf 972894631594852500) (lf 801732000116785190) (lf 972894631594852500) (lf 972894631594852500)) (lf 8657969249)) (node (node (lf 909820593553129611) (lf 131951059927056) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 33538661834789) (lf 1004410478975811604) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353237) (lf 990895279094595644) (lf 16980353237) (lf 16980353237)) (lf 3522871)) (node (node (lf 1237127) (lf 8855211866882985787432) (lf 1237127) (lf 1237127)) (node (lf 16980091067) (lf 91268592222216) (lf 16980091067) (lf 16980091067)) (lf 66528037642343) (lf 3187075)) (node (node (lf 6509830173) (lf 8264961094718503436332) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 828743702276407316) (lf 114912858300615) (lf 114912858300615)) (lf 66528440295481) (lf 13087637548))) (node (node (node (lf 4630585349) (lf 1135026965952036954) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 117661971955796) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882133) (lf 990883184466690086) (lf 66526426882133) (lf 66526426882133)) (lf 3293443)) (node (node (lf 13892706443) (lf 756690502795198492) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 14966669354) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537184) (lf 13154222148) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162439)) (node (node (lf 101165137297544) (lf 8855256902879259574312) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 118756383326216) (lf 1597507) (lf 1597507)) (lf 15772246187) (lf 878296495001272336)) (node (node (lf 774711505958748292) (lf 8265069181109560524844) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16175079633) (lf 120956211920916) (lf 16175079633) (lf 16175079633)) (lf 8389615723) (lf 954870335063883822))) (node (node (node (lf 4765048839) (lf 8855193839290336739344) (lf 4765048839) (lf 4765048839)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (node (lf 121510733439179) (lf 8117414167024857743410) (lf 121510733439179) (lf 121510733439179)) (lf 3375389)) (node (node (lf 13959831688) (lf 9150359765465805717532) (lf 13959831688) (lf 13959831688)) (node (lf 16711622839) (lf 122608834936902) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 120959835799626) (lf 1876163) (lf 1876163)) (lf 3490139)) (node (node (lf 14698111123) (lf 8855392010868080934952) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276495052932) (lf 972870983906312204) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194287) (lf 954870333855924252)) (node (node (lf 8486285992611741450374) (lf 1008901980485484590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133604958691475) (lf 7748434241857140441124) (lf 133604958691475) (lf 133604958691475)) (lf 14020102025499227422780) (lf 878304194132918326))) (node (node (node (lf 9731907719) (lf 95667175669776) (lf 9731907719) (lf 9731907719)) (node (lf 7583670313) (lf 1004392885984198664) (lf 7583670313) (lf 7583670313)) (node (lf 68725718605853) (lf 972878681561825336) (lf 68725718605853) (lf 68725718605853)) (lf 3162411)) (node (node (lf 46732801187861) (lf 9150512887853136592924) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 122610311331932) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 14764802140) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 120958896808084) (lf 95669054717996) (lf 120958896808084) (lf 120958896808084)) (node (lf 8634058124478159274122) (lf 114356457701388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140753663541456) (lf 878304193193394216)) (node (node (lf 3825541129) (lf 12482723892) (lf 3825541129) (lf 3825541129)) (node (lf 48933972254741) (lf 7969930278730879074340) (lf 48933972254741) (lf 48933972254741)) (lf 2105591) (lf 1080971125435793466)))) (node (node (node (node (lf 1204359) (lf 1008922877850550356) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 116560715481146) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 846767996659007526) (lf 48934106587207) (lf 48934106587207)) (lf 17249018081)) (node (node (lf 9887652997286160605194) (lf 8855391997673941401616) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538930286613) (lf 1004411579561197604) (lf 33538930286613) (lf 33538930286613)) (node (lf 794719) (lf 12617351228) (lf 794719) (lf 794719)) (lf 3391803)) (node (node (lf 14429642887) (lf 95668786282536) (lf 14429642887) (lf 14429642887)) (node (lf 16980091053) (lf 828737105206640648) (lf 16980091053) (lf 16980091053)) (lf 108807751488355205487820840) (lf 3416479)) (node (node (lf 352291) (lf 102266124582956) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 103364025614356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259417144) (lf 981891932693938220))) (node (node (node (lf 2483200005) (lf 1135030264486920288) (lf 2483200005) (lf 2483200005)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (node (lf 1549304248486510676) (lf 97867943788586) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3293449)) (node (node (lf 7600842263877932630150) (lf 8043537106642709839900) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685179542) (lf 14966734898) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 141302345441489) (lf 115462009143366) (lf 141302345441489) (lf 141302345441489)) (lf 3195211)) (node (node (lf 118759605043336) (lf 9150422822457658785832) (lf 118759605043336) (lf 118759605043336)) (node (lf 680003) (lf 9932275724) (lf 680003) (lf 680003)) (lf 110016824881924623630630956) (lf 981891930814890000)) (node (node (lf 1026915284114751620) (lf 8265123224305089069100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1080987069898670224) (lf 7453232293481722200100) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8255135803) (lf 1080971124630487086))) (node (node (node (lf 13355786375) (lf 6715389541134645952528) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 8855401042256591503444) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410684874907) (lf 111062620389426) (lf 120410684874907) (lf 120410684874907)) (lf 3359007)) (node (node (lf 10134659219) (lf 10469408796) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 122609103372362) (lf 16711622825) (lf 16711622825)) (node (lf 1892547) (lf 13959495760) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 8043618171440365453450) (lf 9150548923247225389096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 101162049536012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8855513644349823500462) (lf 1080971123422527516)) (node (node (lf 2751782949) (lf 102266258800686) (lf 2751782949) (lf 2751782949)) (node (lf 8929188018558074372242) (lf 101166076067876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140754468946140) (lf 963877534855512118))) (node (node (node (lf 11342585993) (lf 954842291477315600) (lf 11342585993) (lf 11342585993)) (node (lf 11216124825265393434640) (lf 1004418174752014344) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725718556701) (lf 12348915768) (lf 68725718556701) (lf 68725718556701)) (lf 3359023)) (node (node (lf 10537312403) (lf 9150593952646429409308) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 1826924) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15369543845) (lf 3244397)) (node (node (lf 221199) (lf 9150368781461153497132) (lf 221199) (lf 221199)) (node (lf 14832771269) (lf 14496235532) (lf 14832771269) (lf 14832771269)) (lf 16309182643) (lf 963877533915988008)) (node (node (lf 101716168335525) (lf 15033172020) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311307530437) (lf 7969939285930133831716) (lf 119311307530437) (lf 119311307530437)) (lf 2056431) (lf 14228676692)))) (node (node (node (node (lf 1597579) (lf 1135023667417153620) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 138550948364346) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748167) (lf 909818391173873702) (lf 119311441748167) (lf 119311441748167)) (lf 2105569)) (node (node (lf 3154255887) (lf 9150548910053085855760) (lf 3154255887) (lf 3154255887)) (node (lf 11363464596172608782356) (lf 1004410480183771174) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1843423) (lf 115461874925636) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 14563860629) (lf 8855220874082240544808) (lf 14563860629) (lf 14563860629)) (node (lf 516151) (lf 7969876220142187741192) (lf 516151) (lf 516151)) (lf 7449976939) (lf 3359103)) (node (node (lf 1400995) (lf 9297996777246626889772) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 909808495569223700) (lf 62128917192783) (lf 62128917192783)) (lf 13872528070709319761976) (lf 1116987276527599660))) (node (node (node (lf 11074084997) (lf 6198808649475800924176) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 136353804124246) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101272277) (lf 936842188229836842) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 5435957261) (lf 6420241642551826022428) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 1004411581708681284) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564909264) (lf 120959567364166) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162451)) (node (node (lf 3959644179) (lf 123156577386536) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 936838887815544844) (lf 1728707) (lf 1728707)) (lf 13429788193594314358828) (lf 1135014318145765392)) (node (node (lf 88859811120682653817520134) (lf 8855446056262632734764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026216531) (lf 747687705076613156) (lf 63228026216531) (lf 63228026216531)) (lf 16846315707) (lf 107214866432052))) (node (node (node (lf 13355901063) (lf 7822194185559232315408) (lf 13355901063) (lf 13355901063)) (node (lf 130853629116558) (lf 8855446079352376918102) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029609626) (lf 972875383026942002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195173)) (node (node (lf 12013723795) (lf 9150404801462079504412) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 122609506025552) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925283) (lf 120960372670546) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 8855446054063609479208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 103361072824332) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129722695761) (lf 1135014318951071772)) (node (node (lf 2751782921) (lf 136351119769646) (lf 2751782921) (lf 2751782921)) (node (lf 51133264076883) (lf 7748515306650433257508) (lf 51133264076883) (lf 51133264076883)) (lf 140754468700348) (lf 1116999922186387510))) (node (node (node (lf 2885787659) (lf 9150404794865009737744) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 122608700391436) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733455517) (lf 107764756545596) (lf 121510733455517) (lf 121510733455517)) (lf 3326257)) (node (node (lf 14295474325) (lf 6715389554328785485864) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860077) (lf 81372987424776) (lf 68723570860077) (lf 68723570860077)) (lf 7047274535) (lf 3482023)) (node (node (lf 1269911) (lf 11543150636) (lf 1269911) (lf 1269911)) (node (lf 14765654218) (lf 884748) (lf 14765654218) (lf 14765654218)) (lf 8121147447) (lf 1116999921246863400)) (node (node (lf 101166412513444) (lf 1080977167783411764) (lf 101166412513444) (lf 101166412513444)) (node (lf 117112149942421) (lf 972867686713983012) (lf 117112149942421) (lf 117112149942421)) (lf 1958111) (lf 16107724912))))) (node (node (node (node (node (lf 155659) (lf 981897981551394894) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 116560447045686) (lf 32438747504683) (lf 32438747504683)) (node (lf 990910679573217476) (lf 11006705700) (lf 990910679573217476) (lf 990910679573217476)) (lf 8658067553)) (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1826828) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709890928797) (lf 115461338054716) (lf 123709890928797) (lf 123709890928797)) (lf 3408183)) (node (node (lf 3691175955) (lf 7895981175048344272936) (lf 3691175955) (lf 3691175955)) (node (lf 68723570745373) (lf 6567788562548890320904) (lf 68723570745373) (lf 68723570745373)) (lf 16577781959) (lf 3449251)) (node (node (lf 1826959) (lf 1135001672419278892) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 7305712375291212873748) (lf 61028197556295) (lf 61028197556295)) (lf 16577781975) (lf 878301994438541356))) (node (node (node (lf 872488965) (lf 1135024766928781398) (lf 872488965) (lf 872488965)) (node (lf 7315234859) (lf 123159127523406) (lf 7315234859) (lf 7315234859)) (node (lf 9076798001593970114710) (lf 972868785957175334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 11745239183) (lf 9150666003643397701648) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 1004421475568648234) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800657) (lf 120959433146436) (lf 53332555800657) (lf 53332555800657)) (lf 3260741)) (node (node (lf 14563844233) (lf 1080956277062271016) (lf 14563844233) (lf 14563844233)) (node (lf 17181409464) (lf 115457848393736) (lf 17181409464) (lf 17181409464)) (lf 16040943819) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101206735) (lf 8117540251321749930004) (lf 15101206735) (lf 15101206735)) (lf 140754200232120) (lf 878304193596047406))) (node (node (node (lf 1105927) (lf 6420223621556246741008) (lf 1105927) (lf 1105927)) (node (lf 12617883818) (lf 131956428636256) (lf 12617883818) (lf 12617883818)) (node (lf 51133398278219) (lf 93465736970282) (lf 51133398278219) (lf 51133398278219)) (lf 3277077)) (node (node (lf 9731948680) (lf 8043555121041219354652) (lf 9731948680) (lf 9731948680)) (node (lf 1515703) (lf 14966882372) (lf 1515703) (lf 1515703)) (node (lf 1892581) (lf 972888577434910794) (lf 1892581) (lf 1892581)) (lf 3277145)) (node (node (lf 12550643867) (lf 7896161319033439420456) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 972868784883023884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194347) (lf 878304192388087836)) (node (node (lf 100617059360903) (lf 11677368366) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211795902611) (lf 765702103586127908) (lf 118211795902611) (lf 118211795902611)) (lf 68726792364093) (lf 119859854393396))) (node (node (node (lf 9740061023700435124228) (lf 9150359758868735950864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583686697) (lf 9298240000213807661152) (lf 7583686697) (lf 7583686697)) (node (lf 53332555816989) (lf 103366441533496) (lf 53332555816989) (lf 53332555816989)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 122610042896472) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 14496366680) (lf 1876069) (lf 1876069)) (lf 3178857)) (node (node (lf 103364630364308) (lf 783720896652492844) (lf 103364630364308) (lf 103364630364308)) (node (lf 12175328519691862294538) (lf 13288128524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 17181843694) (lf 878297596123529256)) (node (node (lf 2751766537) (lf 9150666020136072118318) (lf 2751766537) (lf 2751766537)) (node (lf 46734814781461) (lf 108862657576996) (lf 46734814781461) (lf 46734814781461)) (lf 909375) (lf 963877535123947578)))) (node (node (node (node (lf 1204357) (lf 1135020368882270286) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 9150539923744552026166) (lf 96218878664843) (lf 96218878664843)) (node (lf 990909030104334484) (lf 97867675353126) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249050865)) (node (node (lf 24740957921293) (lf 136349106503696) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834773) (lf 122605479493652) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832803997) (lf 120958896275516) (lf 14832803997) (lf 14832803997)) (lf 3178809)) (node (node (lf 1499287) (lf 9150359772062875484200) (lf 1499287) (lf 1499287)) (node (lf 103916399599773) (lf 7969759126551875895304) (lf 103916399599773) (lf 103916399599773)) (lf 66528037642341) (lf 3219847)) (node (node (lf 6509830161) (lf 8855256905078282829868) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 101165002326036) (lf 131405666967751) (lf 131405666967751)) (lf 70926621024313) (lf 927848737165393964))) (node (node (node (lf 1409392645) (lf 1080987068958376032) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 119860995244116) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769431) (lf 91266713714726) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 11745222791) (lf 6715371533333206204444) (lf 11745222791) (lf 11745222791)) (node (lf 828762948696850582) (lf 1004410480989077554) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106390194929471084095471648) (lf 7969903275824812474438) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211591)) (node (node (lf 118757323341960) (lf 9150404808059149271080) (lf 118757323341960) (lf 118757323341960)) (node (lf 565315) (lf 74774039298056) (lf 565315) (lf 565315)) (lf 68727060930667) (lf 13087408144)) (node (node (lf 1026915284316102818) (lf 9150512896649229615148) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15101206673) (lf 9932963860) (lf 15101206673) (lf 15101206673)) (lf 8389615707) (lf 963877534318641198))) (node (node (node (lf 9597689991) (lf 9150341744470226436112) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 138554572243056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003542139091) (lf 103366038880306) (lf 138003542139091) (lf 138003542139091)) (lf 3391773)) (node (node (lf 1204243) (lf 9297933718055750565916) (lf 1204243) (lf 1204243)) (node (lf 1515689) (lf 14966898758) (lf 1515689) (lf 1515689)) (node (lf 1876131) (lf 13556875338) (lf 1876131) (lf 1876131)) (lf 3539291)) (node (node (lf 12550627467) (lf 9150539916047970631720) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 93465468026892) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 963877533110681628)) (node (node (lf 8486322021408760414342) (lf 1080959575597154350) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410953375891) (lf 97867541135396) (lf 120410953375891) (lf 120410953375891)) (lf 114852675792889672121417788) (lf 13087719478))) (node (node (node (lf 11342520455) (lf 8855220860888101011472) (lf 11342520455) (lf 11342520455)) (node (lf 7583670289) (lf 1004396184519131144) (lf 7583670289) (lf 7583670289)) (node (lf 68725987057749) (lf 118759604551736) (lf 68725987057749) (lf 68725987057749)) (lf 3195179)) (node (node (lf 10182836931262867980292) (lf 9150539909450900865052) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846779546229620890) (lf 14764703807) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 14764834908) (lf 7315693637) (lf 7315693637)) (lf 3342697)) (node (node (lf 270363) (lf 7822203208151649861676) (lf 270363) (lf 270363)) (node (lf 14027415749) (lf 990907372917112844) (lf 14027415749) (lf 14027415749)) (lf 17181843664) (lf 11275624488)) (node (node (lf 7046897705) (lf 13825065012) (lf 7046897705) (lf 7046897705)) (node (lf 51132995510293) (lf 936838889426518052) (lf 51132995510293) (lf 51132995510293)) (lf 2105583) (lf 1116999922454822970)))) (node (node (node (node (lf 1335431) (lf 1080980466318344227) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106587159) (lf 103365233573926) (lf 48934106587159) (lf 48934106587159)) (lf 2105593)) (node (node (lf 9887652997285959254020) (lf 9150539902853831098384) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 1004413778584485924) (lf 31339638464533) (lf 31339638464533)) (node (lf 778331) (lf 7969885260326791331908) (lf 778331) (lf 778331)) (lf 3440955)) (node (node (lf 14429905047) (lf 7822203205952626606120) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 846751503716155400) (lf 16980091037) (lf 16980091037)) (lf 13282160193960349040680) (lf 3441021)) (node (node (lf 417827) (lf 8264979109117012951084) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 7969876226739257507860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872528070710259286072) (lf 1008900885470511148))) (node (node (node (lf 4630683653) (lf 1117024662070427760) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 138552693194836) (lf 7315234829) (lf 7315234829)) (node (lf 14564384981) (lf 101166478721066) (lf 14564384981) (lf 14564384981)) (lf 3326217)) (node (node (lf 1187857) (lf 8855193845887406506012) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 1004421476508172344) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1013431976714764496) (lf 972886378143219782) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359055)) (node (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 747687700647411724) (lf 1614019) (lf 1614019)) (lf 13429734148749317144620) (lf 1008913528579162128)) (node (node (lf 1368103) (lf 8855419034664868462636) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 7674593222366639472676) (lf 1728595) (lf 1728595)) (lf 16980599003) (lf 1116999921649516590))) (node (node (node (lf 11208351879) (lf 6862963493724590800912) (lf 11208351879) (lf 11208351879)) (node (lf 96218677297294) (lf 9150566961834990714964) (lf 96218677297294) (lf 96218677297294)) (node (lf 9224371956933029675210) (lf 114361155321906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490079)) (node (node (lf 10403094675) (lf 981870486713958428) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 14966931530) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 13959528528) (lf 1892515) (lf 1892515)) (lf 3440993)) (node (node (lf 1286173) (lf 8265123222106065813544) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 101162317971468) (lf 118211393151111) (lf 118211393151111)) (lf 1974385) (lf 1116978477548199964)) (node (node (lf 22542605918217) (lf 7822257252446690033710) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206032956583854226) (lf 7969840206738331500580) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1153060609606779068) (lf 981891933365026870))) (node (node (node (lf 756683911430455428) (lf 1080943082922737680) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862324903952) (lf 122604674187272) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 15101305051) (lf 7305793462074738245692) (lf 15101305051) (lf 15101305051)) (lf 3457327)) (node (node (lf 14295408787) (lf 9150666010240467468316) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 882780298318807048) (lf 1548349) (lf 1548349)) (lf 15369535652) (lf 3309933)) (node (node (lf 778267) (lf 9297942734051098345516) (lf 778267) (lf 778267)) (node (lf 120960239354052) (lf 120953259130892) (lf 120960239354052) (lf 120960239354052)) (lf 1126035163082014898) (lf 981891932425502760)) (node (node (lf 92919941079177) (lf 16107044916) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530389) (lf 115459727441956) (lf 119311307530389) (lf 119311307530389)) (lf 2056415) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 981902379597906006) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 9150539925943575281722) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 7969930279830390702118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162371)) (node (node (lf 5301739535) (lf 8855419019271705673744) (lf 5301739535) (lf 5301739535)) (node (lf 11363464596172608667668) (lf 14966636582) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1827035) (lf 8117540277710028996676) (lf 1827035) (lf 1827035)) (lf 3547567)) (node (node (lf 12416376969) (lf 9150368779262130241576) (lf 12416376969) (lf 12416376969)) (node (lf 516143) (lf 107761266884616) (lf 516143) (lf 516143)) (lf 8255283307) (lf 3383707)) (node (node (lf 1466531) (lf 113261241024556) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 111060607123476) (lf 53331750412305) (lf 53331750412305)) (lf 140754200477912) (lf 1116999921515298860))) (node (node (node (lf 13221568645) (lf 6346382602065745772560) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 123159932829786) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711885013) (lf 115460130095146) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 5435957257) (lf 774704901304713244) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136297) (lf 1004413780731969604) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 13288439878) (lf 876645) (lf 876645)) (lf 3490133)) (node (node (lf 3959644171) (lf 131952670539816) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 972867685371379724) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 878294296783290396)) (node (node (lf 100617059377319) (lf 9150593961442522431532) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618214931) (lf 747687705345048612) (lf 50033618214931) (lf 50033618214931)) (lf 16846250171) (lf 1597492))) (node (node (node (lf 13356032135) (lf 7895981161854204739600) (lf 13356032135) (lf 13356032135)) (node (lf 3154485289) (lf 9150593984532266614870) (lf 3154485289) (lf 3154485289)) (node (lf 9224371956382669815962) (lf 118759201898546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 13959299135) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 14093713490) (lf 1990851) (lf 1990851)) (lf 3539297)) (node (node (lf 85837127663781805736230924) (lf 9150593959243499175976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 12616957964) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584194665) (lf 774711497837576227)) (node (node (lf 7046766631) (lf 138550143057966) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369477) (lf 7969876235535350530084) (lf 48933972369477) (lf 48933972369477)) (lf 1056887) (lf 1135014320695902262))) (node (node (node (lf 5033271307) (lf 102264245534736) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 122608834625548) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 891816087292264508) (lf 16980353243) (lf 16980353243)) (lf 3375413)) (node (node (lf 14295408773) (lf 6862963506918730334248) (lf 14295408773) (lf 14295408773)) (node (lf 68723570860061) (lf 6125057697579801018376) (lf 68723570860061) (lf 68723570860061)) (lf 7986798663) (lf 3252619)) (node (node (lf 1269903) (lf 927836086473228332) (lf 1269903) (lf 1269903)) (node (lf 14765605060) (lf 7969732111551181389844) (lf 14765605060) (lf 14765605060)) (lf 7986798647) (lf 1135014319756378152)) (node (node (lf 92919873962120) (lf 1008926169741606964) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510599237829) (lf 118758262374436) (lf 121510599237829) (lf 121510599237829)) (lf 1153058960071049438) (lf 16644595832))))))
set_option maxRecDepth 524288 in
private def p20569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5434046e18e3e1b82316c71f0c591b2638f86c88d6f1c7c35b46938e3e1a4a342c71f0d091b1e37d86c68d771bfc35d467b8dfe19ea31dc6ff0c751a4638786908cf31c3c33c46578e1a195a30fc70d0c3d1af638686bc8bd31c8c2f4471d8e4e17a2372c7210bd11b8e39285e88dc31c742f444c58dca131232cc6e30989195e37084c482f7195c0bd46558cb205ea316c65502f5002631680088c4f189c00446238c46002230fc61f001137460c68495095e1b5438a87130b6217326ddc36d071a0e0216ec31b05b90b8618d82e085c70c6c1714449892e112220cc4990831106e24c841a8717126c1c5436786660d9a1e0c335078112b624a84ac8953125425444ab892a12aa1a6c337069936260cd8d889ad712846b54d4d831e35326b2c5251ac935062ba8d409a3b13c468e4d2380aa348a359c19f0d6534d618d8d349a5b0cc469643c9893e0f220d9c199036506b60cc81ac835f06640d7439989460e6210bc19d042d086e0ce821a8433067410c4457893e115a1b6c33b06d933f60cf8cfc8727128c1c9439189460e421cbc4a3072d073e0cd81ce8397066c0e541d18336074210ec19d04390a060cf8280850b067c14243d9867a0f621e9c33d07a507260cd81c886bf0ce41af44278942109a212c4a10849108e250842299f702ac67d4289833e0a22141c19f05050a1e0cf8286843f067410f435d86720d721acc33906b10d6e19c835a87af0cf41eb441f8942107a210c4a1084112e624e84b888bf127c22f445b893e116a22cc49f08b1117624f845c896f127425b44bb893a12ea1b0c33906c136461668dba9af306746bc44e389c636426b1c1991ac5198625086609a67067c69940cb8196015c0e64dcf8392073c282825a9b9b036c0814dcb806e0d126cac1111b2a04ba362c6dd0d891a2638386889b9315342b34dc7828e059a6e2c1c90396002c26381b29b87015c6e081cc86c3017c28583609b8302bc0558022868b0cbc1a24dbf802213340d84dbd89aa00640e64dbb8b0636e608782b287ab0cf41ea4db7814e14e26dac13902b536ce0a880a3031136c630584991b560ee436486cb0e3e1c5436986c11ab205c420c4daf8c1610c42388d9f1b5b063436f815b0ca71a7c3294dab828216d41dc8448896312542584953886210b44a9434d807e0d326d4c4a1093a110a6d3c5490a8e13926d2c10f055d368e24a860b1ab2164c6d0c6d70e0b1c1c3824d9f892a063423884ac9abf13d46af4d9d973232941f08c9c9b372eb465383e719b93586197803701e635841a243d58aea0f526ccc33d066e10326cbc14502cd36562508d031b12161c2124c25970630941f38c189b272a4457283e7158d31f65ca8c8707ce31f21eac0e507a9364626a8019039d363e0be812c9b1b06140964d8b9b0e36225eecbdd07c60f745ef4bdd97ea0fa45ee4d8980a6073a6c3c5090a0a17fa6c2c613064d360e19e83d49b0313ec025851900d235fe37686358da218d26bec10f056935ee0a3816a9af314b4045821c9aef180c2e64d7584b235ce2a8854f09c910d620a843486830cbc1a04d718c3a0caa6b7c4eb06892cbe0f881dd16912c2e58581df165d35b630285cc9ad704442114d6980660d1a6b3c17d025d35960ca808104150d1e27783468d531b443544d6389ea01140d9456f8ade03ca324c6d10c913586355864b8d3a192a6afc0450361357626884d30b85340e2858d029ab703b40ad4d59886212b26abc61d064d355630e83289aa7029c0644d51862e353e30983289a9b125430683a3095d352e19784ef0685352619c84a309420d826a3c61d0979351604082089a87066402081b29a8303941ec42a5863a0a92032c02d06860194318c6310d4534fe01683428ceb1c7c33a4d3d8daa193e38a864e9a7704440994d39814e032a0d8c199036107360cd81cc9a07066c68145bb8276112a1cac4a301660e521e4c5bb0792116a36dc6dd0db534de08782c7026534d62da814105c1121e24e8487097134ce2ba80e5050934c605380c69a431314690853a9a5f13b40d44d2d8a0201341aa4d2b810e135c26a84d1043e34a60a580229a4f019c32e86318e1e18c22d3c04b00d116962d385ed0b49349668c865e8deb07ac0d346298c521bd429b4d23899a131c1ae4d218de21c343704d1f840a091268ec191006208f40d546478a4214da315c6a70c56191c0784d1b8d4a346637f86f49a2f157c28b4d1583d2069a689c589022e0aca688c6a50c521bd4686c55f0a6d1ad608c81888d6715cc2e082868cc3162408b84228adf198437d86468a7b1acc38686388a73153412e44bd893a12f225fc53d097e14e22b4c11b0311035e2b485ef0add035606b80d503110e562a983948bbb128c2a983988bb7176c2f585dc800b00140018d0c8d631b4435846ad8e1a1aca310c6210d5919b6386866c8d5f1abc35a46e9822206221a9c005000213ec1a946258c4a1ba2357c6250d5d343e27a81b49a1b14841b246698e1e19a2333c70d0ccd342e19b834c8ce31bfc33841b5833206d21fbc0db07ee040a684c6d90c831bf43204d07822604540114d05821a042c0114d0380be073a680c30b065133fe349871f0e2133f606c828499f717bc67cc20f04b52d46118822f04462d4267bcbfd046e2cfa0d3c191034d33d62f5814705e133ce02b805b0311) (ReplayFast.packedGroup 6 0x23bc50888ed04e2257a477c5b10272181413d84c505c123b6162832b0bda17bc72e48e18b62181413d8d35098b1a4c38885cc895f131433888cd1aaa187425d830908ee27e44d4815f0b5e290a0afc08f0a6618140c584af0b9e04ec38c8a570ca203b40af44af8c0a062c299808f095d234e6ff815c919b09a413789e51ca226fa3acca59144603b409c85b102b637fc6b644c584e213145118e0b126919c62bf8a48898b18140c580bd0ac213122bfc61d090612ea262c1390b6212be700815c8387120c6d9413f827e070c47b8843098a394413788cc838704fc0e1857f114e12bc33888708eaf0c24433467184c6298c43344af914e11cc0c686071ca2219c29984af11260e7471585d18daa1bec2e844af9bca0e5445083630b5e12bc6f785ce8aff04fc72c8a4c8a5f09c4487413f838604fa1e4c4731ba104fe30389f90a5e23dc42188e10b6204fc230846f08ca23bc47983c9098b09a446943c9831e0e8c47089f91bca23b404f8541098a0b1c46e827b0afe04dc1e48283189609c41908e03117115fe18d849505c21a6434a86db0dca12c42bc84290ce113166f288ed0a82027c470831b031e0e8c24a89f9065617b42f5857f11ba09ec26286d3096210a4338813708b611741e1836311e20e242c08ddc8ce30c6c17086990d7205ec1c5810502120d3c21288f08aff0cac2f785ed1cba156e13888b8827f0e8c09f452f911e14bc526453186361a4c31682e1020a09e4159452f88e6181c1d18e5e838727e451288f7108609a413788d3119a394c42188f704d209c445c839b027e11bc23288ef11e60b3c46984a503860caa262c6930d6e0b841c4813706c6117209fc5b1063609c445c818f04de09a43ac87570c0e12541aa855b1ade1b4c36a86e10a6214bc34986fb1c9e04fc16288dd04f615fc16f84c50ce23954170413f8af2234c3ac87570656395c2f782e105be397409f820911ba19c42bf84c4944b0e6c303818d08e638ac6e886d50df62894453888514c6219c730c5330ba1377e6ef83b494c70c241918e0710e2099c52dc2cf109d28961cd818d1c561b54327860713f211cc6e884a51cc2289473289c304d6023c130896302be05744f380ed0276296c53181c31c05399618483231c0e279c13282cf12c539867308e599cb209bc4d44e5984d209c418483231c0e0b3c48f455b8bc6156c6b741c3876a11ec2f785eb01660da412e839908ae070c0e08e589cc70dc422f4e6188e60e6c3038e5f9ba2286a72ec1bf04ba060c15a4e5b8a16017c1af4e5987860d7a72bc27904f623740df82b09cab04fc1044e5391c239461848e069b8702cc6e14e4f8b5635b2726c0330686392e04986738c7e1aaa004c0090ce5392631286a29c8f0e6c06b4051807601440114e45821e04c2721c0a3019139060d681af001a132410d4e3f8d961b5271ec2c71aad0b8e09c82e29c77050c0a2802285c70bfc1714e3980da008a71bc14902d538d631f86f89c6715141c445718ae217fa718c61b065138be02081b48a331464716c6250cb936ee6dd837e9c2b0bfc70a4e2b88e6181c1aa4e298c363722703c329041a17ac2f782f302fe381a171c5b105c51ba625086e89a8b18646a24e2781f603d40114207840e0b8a6eec6b90dc505d604d81751bb937b60a48dec9c4b0f0c6b54e238bd617bc22e845b1af20f2c710cdc104b5040608081689adf18346b78d4c9bab18442448dd49c3f0ec406b454f84ae09742a7821c9c3b060c0964e1b81420e2a70cc61b1c05385e2e0845e9c2b16c423986071c271b5437d85cc9c23029c707c075018d38361d680d69c17187470145bd801e0a1213fc5bd029609fc17a4e09813e030a703c20d04b538161a6836d06f5380e167832a9c03173c6ffc6530e3537f60a085b505c537ee5a6823d188137e610f82449bef060c0974df580a607326f9cd6f06a937c624484ba889716bc2254def8d3a1c626f6c36908b937ae278823d1a3a37a6692853a9bcf03f40b44de586d20e526f1c0a901913786095832a9bbf0da40a985c108b93776171820504b5376e053825a9bb300f40d94dd78c3e1a826eac3af0975374e02880769b9f04ec2d783b90891370e2a9825a9b6710f425c4db183be2c126d5c309050d368e2d784489b2b027c3164d8b8df61b926b7c5cf1ab31bec36a4d45891612ea69fc0f7026134be37086d280a3013c02881888e4f00f40d647258c0e11cc25647238d361b7a390c0e50aea0a1a38fc00b002a040a38ac19b1b9d1c4e0cd8d948e1f15ec6d8470d8862368a383c19b1b15019619780648dff066c6e146fd8c16356236ec49f1b651b4624b8daa8d9b00b46b74347865e0d1a34fc32f1a7d16ee2928d44895f125c2dd4191832234ba0d2c1910349082e0ca820a841306541044355892a12ba198c33106a90a9e18e82a6837b064c0de41bb832606ea1b2c33306c90a8e18e82a285bf0c6c16f424f863e093a0d4c191035106ae0c881aa86870cbc1a1444b892e112a1c4c49b0711195634f86548d371a7c34d468d8d3e1a320bdc6dd02f51afe36e86be8ca31b7432846b98dba1ae234ec6dd0d99190e36e86428cfb1a7433e46658d3a199231fc69d0c7d18de34e863680131b44004463d8da218f233bc6fd0ced1a0e38386828d871c1c36146fb8e2a1c4a365c7150d951a5638a86948d03)) (q (ReplayFast.packedGroup 6 0x37be11e81a69a4b349429b4ded89f637962ae85168d5f13ec1a9c5630a2d00161c280050d5e0d4a6efc4fb0a2d377631285169b8b066c6e24dd184d214da6d9c0d301e52d5e5ab81a69af7009c6bd420b8cda082a28ac6250a2935ee05c8066812302e430f8639012135be03e80929adb14b4045821e8a3307d46a1419189da14640c84d3f8a16017c0e84d3580fe34d269cc05506bd0206040852506cd34d6331863d012d33e60728575051133de5e98092991f0114646c4f51a1531362748d0c989701f404b4bd38c76197a5abc6630d520d0a59dc4fb00960cc258ac0431a152c0602981c894c70c6c2d886e0944f05fc0b3488794c6221c51383a11115221e1d1839d110d298e4468a29073e291a530c8d513f60bfc4f643d189a60d741e84a5f833a066c12c43d187a2109a2b8c5730ae1296e2be827b057a0a8a2e7c5b10b9d29660118dc119f1069601a81a48c330ecc30c84bc94a702847194a25822204ba511c5ed144317e42b34a1f88ca16bc303818d1c560c147094069809200b403486310681283e0a985c108b5121e303848693cb18542d149bf814602940114143828a050c4ddc0711c7126e63088df0936704e42d882e08bb3122430883110bb126be303846506a9266e189832891eb160408482a685a30b4447a495b84ba153c2f78d00926b11cc0ae492f8d121a5a47bc3af1a7123d630b832a91e723cc0f881e717a123ce58a81e9160123c611b8231168123be11b82311675231e5ab822f17a52296602822f16f122860c684710e19227644e89bb08ce233a44ec46508e6231a449ccf7046208bc5b94885863616c42a086e090fb045c213484f8af6165a06fc0e301be0622421c14703110bce0a382f2820310f468540f9891e040407c80229063154c05983968eaf223c3ab8a4c853f042414f4757874629222bfc4910bb1156e1b6837e897703dc07f802288bb154c3ab416f8a56087209fc16f027d05d62f986b3056503e60a180f902d105be4fc817508ba229c44b860502de0c2c0a38d0119ea0c8c6aa8279057222942378c8f090222842d785cd0e2e1a0c14e80e902cd05be30288850b6205bc452861d091635c425d84b905720b1c1d3843910fa224c418889c82df22142d8860508de1734388869302de0c4c1918c8f058e120443e88a10a6709ec69a416f910a16c4433853304c609b4438884f0afe23b435c887d02de09ec170445d88ba0c2c191814702ce04945af80b9163511760ba8843059e11746aa83130e72156a418c5410a630424298455b8ab6258a22ec843059e0b1c4fc8a4d0e720c4c22e827112be20c449a445d88ba2962470c0d90501117650f8a0f04f61174230846502d6052452b445d88ba353424086d314ae1a4c69a48cd822e1092418c46f0b6220c46b64843864635c419583130c02293413789bf1366266c23785b10b9a20c66ac8d4c8e770444212473984e209bc48744879c2612b20bac1750c3a10f4243453189320c6c2c0827b054a0d8e346871c82eb05d445288a706c614c4433826d14b51ae63038df28aff0e6c1ce815f11250d8e4fc8323061622142d8831310ce14cc19586070e761ce4247826304da21c442788ed10fa09ec1b186930e22173c23286b911410d8e442873b0e72123c69a82e1114204dc2bf4175949a05d413783628eb30cf419d84588a63123c189852f81fa05b20bac17506460c4c298852e8eaf02cc12e453186560c8c185831308ca09bc29846b9829215fe0808e228a63123c3cf879d137205240808e2304d225d20bac48f13f205d429888cd0afe288c508827b02da313407c82808a630c4c297c26f137d05d64fc826f06c605d222ecd7b02d605245108d6f0abe32321b1c48f01fa0b3c0b683130a5d05d66a686d30d6e1a4c13783a3031e1254191832b06260c2c2f685ef133616c41b189b9028234d413d899104d214c40ba897486c71e743cf85eb091e05246f6845d0202388c4d7836312ea027c719455b84d6270a14fc5810549057e1ca8d791b8504fe09f815f11ea23dc421861d1c06156a0afc13f13f2057c45288a71aaa187419581c3112e11d4076829f114211dc3ac812909710a7e15c85af1ada1c5c3418e03058e0a7414f884f10fa09ec0d187571109057e09f815f149912be2578133026a03fc68244af80de01cc6828d3f0045057e4fc815f095e35c435c847504e220c235cc61d1ae227e413886b9097204a43ac8831859e253a3acc0ed17591ae613782711ae235544fc8477058e0b3c4ad892f121e23841848934895f062c52c8475119a1d620afc15f038718740e1415f82be23bc230846d14c2377c477846d14c211840af8605144616c44fc818b144604e44198831073609a4137857f13ca26fc50886b914a6027c2a084ae91df233451188ef13f11ae61b484a31b8602cc2a9820f04ba0e641bf805f0a160d2c1af80231a0e19c60a6818882bf057c23084750ce2296434ac61d097515fe138826912be23b44f244af89360c6c13d82e10d321a5435c817b0dca0e2c08281090af20d3c52f84370849057e4fc84af11e223346aa8d710c3a351c25d857f061204a423b8a2514ae26cc2d7815e91e312bc0c589f911e21d646b8861d1a8e12ec23b8129144a295c50f88e111e528960768ba0944316c42d78a2091e70b1c50748f18afe288c477c26913ca) (q (ReplayFast.packedGroup 6 0x2ae401686ab0c6e01aa715c05506b9384e2a98a949c03395c1a1438f871e2a5264ac55f134d2d7e27e8516846b2d7c11a823316f92d7e64a823716bd35a626484c71ad12f060ef8bc09bdf01040d64ded8e02165a6f2cab91b9f012435086ab0d46199c31b86251c01372e72488f09ad3094c0e68013043535262f783289a43099c4d34d178062384a52cca5f14b112ae23184aa9a2b13a46f24d1180660d0a23ec60308f923c62748d16914b23c44524d0d8c0a398249ac18d12691c3e217870e87930bec1e44a75831a29d228cc4ed0a3132360188dee960b13ac6e54aed80660d1256dc4e91bd92b6624685d495ab11ac6e746fd892a1bf21ddc4f307750826116820895a7186c19546f580561bd24d9c2ff136517662dc85d8959706347154ac9865e35a2366c32f0d9916ee0ca85ba958303a41a84abd82fe03223b0c26504c21d8255cc4eb0d3d23ce47981e503de2c12104c07d0a460822554c041153b05940814a9981aa040a466c589119911f62188e5c88b711f422d42a58afa0a9222dc3c30292116a54bc05d06b50f460be81688227005408983d08a4f149c1b64a958a060d7208ac5f9094204542128a8f80b206220f6c1ed11e52a265d0829118ad29ee6318291175d29de25180a9031129d623384ac929b10bc4a64a6d84f60a72532c3151a9d297604f83a10a820e2a52bc61d097119c636e89bb093e19c252ac6171cc9290e1d58de294730fb456344ab88561b4471f84aa936f06340ad49af831e0e7c4d7494d8c16213a0d0c1a115ad251e24e849f147e238c2398a44913f0b1c0984895928e10bc4a54823894227ca40bc94512960e744a646f7824e0012317c1f700ed1646154866909a61642313c0d90205187e1ad800b1a15164614182e50e2915960c2835101d204ba29dc1f51ac514660f581a88a2704a400244f981d204c2253c4a109460d621dfc1f91b110ef6333862e86a713b40f48352877700e41a1435180022a1a199c28505e9001653d8001952200140008a9a834339cc556400195ea00040d08af31ce613a45638aad00660d0c11685231a2106867398af30bfa061c2f885fb09ea068420284030b3e2ab457583330b2214646a1825b0ace2a7c0fd855f049a29e406380b910dd0cce578836f15e617f42f8849d0aca2b842ae84a714c9068627a80411a15001657980470cbe346411784ed000239cc0028a8906662a3a002ce73034209142fe85f10ace2bcc023865f1a32198c354863d045e00c4276800507762bb45558d6f017a02e456e8a7706de049c1a88ae707d20d121ddc49d093e157c68684bf137a26dc291846515510d465628aa30667148c68640058bfa17c42b38af3008e198c354803109da1bcc00283db080a28e2002c373008e198c354803109da0dc41a1800515850006579861f152200042768031045e011c331863d0d520ccc56a807f012602f456e837506862b12199caf309da00c4117804715ae148403f889f07b610145214047806213b41178d148003187c5488001008d00160c38ac10192158c1a8400195e617f42f885670002100473b4001804e00cc01286f3066600045698ac314ea39e41ba8acb000a2b62000c187077a1014000837501920eec56d43bd80662b1a000c4e9004e000424e84a1080a0efc54b8a6d0a42157c11b8e791a1a2a5427d83bc877f009464643bd882a144c52e43bb8aba0d4605e84a1093e2252199ca99158a1014646404795ea2a4430f8af30bfa17c42b3804707b6101456b8ac70abe39b2023c6f315ae0ccc2af804686671484274849d094608dc68686f70c7a38cc05b80bd076a2b62023c52100fe0ccc274849d0942127c11b8d0d0a761bc437b8d190d5a18f471183671c66025c05e8157092617141dd8345102e29541de83bf06a2348431384f9153a011c6a4837515910eee27484a107720eec4118e831a4114ee290807f093a127c35586a50c7e14ea521c6630d5228e61a28ac6913f127424f86630cbe18f429dcd19012e14ec0ab85c50925226e27e804903c606ea44ac895113e0ee444d46f589da1bd2379c3fb1cd119ce33983428a271bc437986210c4a0cc421785128c3f2a44578837f15ae28e430f8e750be217ec24f859f15d6290c572844707ba295a521c3db148528e6578837f15ae39d455e849d093e2bac5728447147e128424f842f14711646575859115712af62c5849d0942100c2214a43893a127c5218a49146a119c07e88e88c3f100c73b4351877e0d4430f4a9d8942128c27e84fb153a0d8455e4e8389fa13ec740c4a109462a7c1b08ace9cef17c42fd8e769cff03641434c4b83f637620d5c4f303550d1e6258673068d39f66d0859a9cf701546a44e798942128c7334e77825216846d44e7587fa39a2739c49f094639c6045852d06d939be250849f1a8101a60eb80689cdb08dc6f84e6b8bfa17c42b34e698942127c06d83d29a830cf46a04e018a2e38040334e6780aa0d6a6f8c52109de37c26a2c3ad1a893996169832a9cbf066c0cc81fc9cbb125423786fd1cb336842cb4e579c92145a68bc1f11a2d395602681ba9ca716dc22b4e4f843613440e64e399c5a069a719c07f0125388e03f852106c919a615481ce8c4719a43114e138ade347243ec58910f906ae01c81aa9c0309a40dd4df38a4614ea6f8c3451a3614da139c24d04e5) (ReplayFast.packedGroup 6 0x21a442e843108de25dc37e818f10b125de36b86d50e0a1bec2cb85e11aed217642e8265120921a6434891092eb12542f7853f12de25d44b484310c160c742be85970e121c0436d86e11b3e22f46808d5112d616c44bb4bc58106086a111c23104452ca65948bc497df17346ff815a844730f41118bf09653088c6fd4b03960607a45944bbd83d207545844bb7976e2fbc0ea8c20819737d40654bb783d2077c5db4b5183e207740f38bbc96732d4459c4dad94c637b232bc2850cae006c00a80b49ad321b412f884a856f045c15b49b9875a26e2483c91111fe23f448589070b62181c298486390c609944b8485390a623ec132896690cf243c433826512e920fe41f8265117921a6434826512ed174630585d09ab3042420c4d0d860234322e8c47315960c142e84d499b5a0d525bdca890ac629ee53d8c0695132a245f9486596f609b44324d099d3e2404133896c90e3098c1378870992b098c137886c85930b242cd4c0d8c0e11bc2564bd380160d725dcc60d09612df6437818896af35fc6ef4b4b85da0622599c27d06312c4608b82b4827f3a4c09f484d80722d5a061cd090185166e2808e54827f166c09f41ad8bde06b22cdc84d0756166c2f78329065613242638bb90aa9216e0708e96907b123c6f346e7875e0322354c39d121511e60188d6f17a6069a0d6c32917720caa09fc1ad027e075423c823116a208bc6b48b4a88f3269c09f86b10aa617bc23c832b107a09b4138885b03ce07540f481e5099617bc4298a55058e1b9c42a86a9065218242be830d05ee1654730870916221b6c431839d15952c4638487010ca21a1447a82a3054e217c148817102e610e40ad846114ad18165658da10b2911e609f826d0d62154c138885b093607542f7853f1a02354442b8e610656214c2d8860508f11aa642988570bea17f42f78855050609ec6068707162111e618d8a55058e1b9c42a857d06c70d8c52d43f181da36ba1c5c3b707e104fe2f7832b16fa243409f883d1a92325417b86b10aa617d42f788451c26062c16388fd0716398418685d511fe118409c86a902b6193432786930daa14cc6a6890908f2242a354c5f50bde03b456c89048717211464a86a91d1e0494599855f07151aa6273803501da069c48286630d5235640e1890a9ab324142738473143e24241a2847b0692329a09fcb7d121a1ac42a98d49061632545be890309360c5c17b82b9099614fc7308a55058e39a409f4b7d846208bc5be4c95992a249a686c473159635646864e698c0a23fc14188fd0afa09ec5318c650e02157c2ca4e13908a0e844814c9591f609bc42448659d36240241ec83d04da39a241ec83d04de22aa358c8470d622434432826512e50f2630383c8815f0d74057825694033a7402f8e1293fb27f443b839f140106b60d68e7693cf07bc0ed8bbc914f279c13088a698eb0af45ac823718e92d0e02d81ce96732ce45a1484d8992131c6a98ea6835b3a4c0d644f78e420ada0d6cd491d1606b427b8bb91d4513de7458c951d4a06b44238553025613da423c84d04de098c136884689ef0ed452b837509ed32562648d491d1632545dc84c71d4f378c2aa4c959d163a9464a81ad109a154c59e88870256351a752c1fb0e4d3a8e74f8ea1927e097c4ed4e9f84c609b448a4e9d80be07326d8cdb115fd0aae02d82aa978b2ff41138bc497932fec2af8bfc96872f241128b429d3709bc4254b3d97e208dc59e46878d021a1a59cc237044e2ce25e1cbf1044e2f0a585ce59096121be0bf8b0b04ad213674d884d04be21ba74dc26104d6247274cc88d04c2276a74bc2e7050d3a2e0d68e8b1d26166c74ac88d04d624fa745c1ad1d163a4e2f78e029d2309ec1524e8b84da09bc7454e8f975e157c5d84e8b8b36212a744c6030b2d3a1605e8b3e9773029c7478e8490a32fec0ef8bb8835b269c0d68e768d633a24133827110a119ae23b848307ad0b2633586b11a5906b616781ad05923a2a742c5fd1cba047c0c480871d093a3e2fa85fd0bde0b1c3834e859d0a3972164c2c91d1b157c60342c9980a17d42fe85ef120214440ef89a9177e0b2438348f9849a23e2155c2ab039d3a2e2cd8b7a9d13211413488f8992b3a242b08c949d1330142b18bf09d0f04ac08f84249d0b0ba42a74c958abe2fba5bdc90104e22162598c4390e752c2e17480870a9d0e2e5bd80b9166106b62f7832b07160b3c0d646578bfa0a1414182e701ba06220d6c1ad001600f42cd8b31058e195a39cc30d050d1b9e39c88668caf131c0e78b7b0172399442245b38afa165a1c5cc9516150e2628f809f01860e241c5807f09f614dc37886ad0cae16cc1b345358a3e027c2af80bf071613ec47886e70dd6195c68c85ab0a692c2e6788b0b134d166e2cd8e7d8306031a6bfcd7f00cd2c2e5858e778bde0caa4e2c5b51a5d04fe09f89c496170b3c26381ad001600f473e81cd161639da73ec2d3035a00f4698890104e214444334b33908a2df405c8b329cef1324263855511f209a44228e758152031a585c1f1161539b673e84b09cd309c441f459b8992131c44d80c714ee029c2aa40998afa166a04ac57d1325000e04c8003012918c601680670c621a7a732cc3103ba2cc2730c91104e221a272ec0a704ad395e3428dec913705fc06343bd805a012444d83bd00cd39262608c4c80d7)))) (q (q (ReplayFast.packedGroup 6 0x9561268c24835b13bc31840959d2606b404a836284a717f4129825516f9025604a854d0b9f219474a45b396ea0894621457781c20b9c140405980b20d721b1ce93035a02541b182611ad106b674985770b9e06b42d945cf8aee34c42d9ce931d3e02522cec27b053d15de7498e1f0b3a06b42bb459d9c3e34c42bbc0951d263a82273ce2b1d0d11f6043818887e30cdc20343c599fe173a1c5c4eb0c610d8e436826b12290b6e24a89c514e90b2e2d7846d027623ca153c18d02722ee439182dc84bf23bc463409594aa025208ac78d0f16139204ac0951351005e00b835c8133043c1658132812b02540e18095027e17e415385470a9202644d2878d0f1610bc27283c5134502662f78e03027e0cac0d782c7013204544804099813217bc701832b058e0a9c2a481cb027e06bc095898b12da24040dc8b51161207a457f41158c8207c42ce409593520254153825f0852186404c8e19108a10b44d185490a9617bc2fc8439166212e45e9811484bf0254153825f012a0a9c6a28099054e386404a8d71058e0b6c2be89a109ce0ae441f83631d1226e44344363813202546b8885301da0b1c16d8d5505ee0ae42fa85f90e121c0c35f868114da0a7442b8279061a21a42bb847507150b6e4b488fd04ca2152153c79d134d08663cf8134812b26a42f7832b058e1e0470c854b013214fc4d080951aa2340410c843112e226b4485898d130627044cb831f093615f40dc860306c508662f7832b012a3544680878113420ca417b82c70572152c04c853f054e08644c3846f0ec10a9e4d6898d1382265c24d857d0c0636b210cc5ef065602642a38d010432354470c8549058e072c09f81af10be04ac19482f70572182c4ba86fd054e24444c9899d0afa06e472b8a5a854f0bdc23783890736033204ac7811342386409f85ef065606bc04c8549058e072c194854b0a7e025421889a4812b0b1c15c8095119222f445588c1117e182c0dc857d0b2e1c043428a5b054e230c0b8830d08fa233a04ac2c7057202544c1896712fe23ec4bc84950c16367c0c6831f014206e42be86d70da611f434486750dc22174151824f05b625ea04ac2f7058e0ae40768095061a0fc44b8890b131a265c0dc8a6d0d0e296a1f8c60b1b3e0fc436b81390e0a16cc4c4409581da0ae404a8971121626340dc8863025230aa04ac60b1b3e11c404a43638b620d8a3c0c79d013217bc4b989c3137a26c4218860b0656380c15c82c7121a263c4c281b90afa165c38487010db61a146cf8a5b119634044cc47618c06259c4bf897b12f20c7c24d85b10afa362c2e6455589a613642aa44e7827e151c2a484e701321e043b0485790ae30844b548f382b621be6ff8d768ec315242a38099027e139c3b08da690cf0cf419c887d0f25218e5c081d5170521860c180c890bf310c5ff8c2b03aa23e242ec30d130d1e063c182650ec91d863b0878090a311d45f7484590ba25ba3b1c6030ec51e7e08884428f3b17bc70180991a111d8e0c687628f3304e417c8d5a8f2f0eac06442b18336067c15845359b4214d23b1c30508e625dc25646e58d961b923afce030d610f1621b83c48e57268c4d4842d13411b660e080608caf0cf419c879310fa1e1a302c33d0672107a04cce930131177e3ce879f09c914c63cb879909c902662988099134a177c1d78d468bbf17bc195812b11ed02662a68531027e29544d38901135214442ef878d1ae617bc19582c71316154c4cf8329057206bc05385f9073a18144d08099078a268c21786418b3a079c5fd40998a9a269c30482b90bfa10a40918437013206244d1870110de1a140db88f48c0b37b423784711356354446245df833a066c72e459d8bea17f42f78b030e0e16662cc8850884b341c212459983d2075461345318a9a14c21e2c3c51ad514d62ce85df0b3114c643289a689cf1cb439584e483db07b447941158bf238ac1ac835d1ad6289400a811507f6058c081422384462f0a22dc14907ad0ece0878db9026604b406c840115510e263058dae84bf0ecc06b413f8712116c12f826b027e15344368e1f027d116e09f8e190712116c1308e1f1095116e2a68914871304fc2a685ef06560e244b68e47098e386416381cb1c1a242c4c6886303720ec461143898bde17d45f88ad9027e391c09f8e1f0a7e04fc2a6854b1c3229542f7832b05720b1c5f8896d092a131c0e5832905ee132c43388530cae21a4305845b071220fc680848f09ce099442a8857037209ec6054389827e15342f7832b1c322954433860b06520bdc15c8acb071210a44bb445b90d212942fa85ef0a7e11cc232883f1a0214d4132885510c2215c22d85b10a62217a29ac5f50a7e241c22d890889cf23f447f857d0b62298c3888d76871304fc2a685ef065638644298a5510ce182c5f8832905ee0ae42a5855709ce14fc2fc8acb031a287c2e886d30daa1b644bb86b70df619042178d770bc218141c4826510c2389442f43898ebe1d8c48188450a6a0e226f6c60b086212a436b87050b2e15f44c540958dae1c142cb8977012936be4bb84a8987b0e6c2544bf1827e153452a85ef06560ae416389751c320ca417b8bf11aa20c3470f886710a6217441f80ed1b5e04e442b8c2184ca23fa41fc83f11552fc609f854d14aa17bc19582b9058e25d470c832905ee387c37ec8670c16) (q (ReplayFast.packedGroup 6 0x77c5e841e583d207924a4c6a30d4a189468c8e490a2d24be053825c8c23063423383548b7f043c5a142b78b120ada299c5bf05e90a7e17d827b0a6624bc14f4485890a184425c466f8cde19e413a427383be157c11b86850cde19e41394177804e05da432c24b0411217e42f82910532313a42fcb95051a2e2a0a2c5830289214e1678322906304e417f815c883f185c20f469790ca344a2bfc613062e15fa224c18d08ce20c471f84488d1b003401e8df88d0b0934104467f862a38c2322c3c913f118a618c83288c4713cc57646058c360c922e5c39f159511f618a8d8487d70bec0784217842e020c23e42e190a621f216fc6050846062406d89be854b13bc2758cf0854738ec0b341bb8c4606ea14dc4f11a4a26720bcc187093a128c064888682ef02e44a4413d9c961a7a083c415167503c615e827b0afa16c430186850cfe1c043888a6d05363a242ca85cd0b9600d41f584e9020e1a5c4d982e105be05dc09e852304561a342ac80f10c521912083c5b10c0609ec15e86850e22172c2e684610afa1c042ca84e90cfe29b47448429053600d4074868905460a940ec84fd020a05e4083868d0a7e156442f8a3d059e04c251eca571479217e1f5847301e2217c28b4a3d92ba22f630d85668d0b1a1434988bc8d0709ec4d980ed0d061a5a365c98d0166017a243c473031a121a360c4690da1154636586c082a315442ff414d82a2053251dc3131c61234e46985cc8adf120c25b41a5834a00d4068856e883f0b4c192414d829a008a1cbc421083e060c2fc839687270e441c985f90306109a518c1531c2d11fe23f845687a711441eb83d30b0a1cea4e2c06d026501160228d0e906318341aa475f9bb218be2638df48ae30c5439c80950ae114f601e80530c5d017e02f853c8db333cc0e8453d8a160d720b7c2eb02dd14e62a685390a7a09622e4c5c9075a351a35dc571050517262e4854d0c3612cc2b545c9875a1a5229ec0ab0439140e30185b1098a0b8a25ac6bb0d49094e2d784690b91084655b8188828b0b346be411d9c6614f4711406f8c1a063c1d184b08017040403786e70016351430e875e820318744cd406f891605fc0b484b514ad002e245800b01ea03ec12989c5001628c408e84390916094c0ce80fb093a210c0c48149028a058408082111386149c28186d900de0db441882488a07396c12e85530a0528c62458a56938b06744e18dc08a4f03ec07a8dc10312051471342538016094c25ac1291ae1094e00580fb01ea122c25c85ef1386297c710400b8016154c2458169028a052429384b507a204b412989c5012928064be89a9134e24042888a7a938b05fc12b824503ea20c66b1837e84a7002c24583d102da0c4c129400b891605a425a8d67028a051c0bf816d04b6002c18981019af20874264810106fd002e24583d1096a04b40b48147028a05fc12e825b001618744cd8e03058e087426881ce8db30e9c41844b58386127425a81190db2051405581888db3122c25a8127097217bc07d80f51386156e52f80231b82014c12e44b5891612d46f084b883cb07540f28c12896b122c0b4817f0dce05140a4814707a217bc12e825b00a612d425b8131074e07e403b803f0ab635e41bf44b58bde10e425a86d91cb608441cb836d06f91b666bc821d09920d341bf406f80de1b622adc2110ab5270e19d833706fd26f6087812c93730e9c1ca497792ee32aa00bc4d7002d1e2e3c5878d004526de2698058936311a46cd49ad80aa01da4a8c48d0bb513de08b88cd0cc2263427b44418882185425e49498096157c27481f116ad22d645a895108ca252245ac47111691c3e231870e92d313cc4b4499f8a8a386a089c585022514660158518933b13c464649998b122c424c6c50b1d3923e64c688f9149210ac51e4997806e37c24c9c5051401263e0ed81ef184d23e64c6843111f126365188a35085e28b2465cc0511962de24c4c055152926165f68c1f16d630ec66984ed03b211e24bfcd9d07da0f7c5d24455811211540aa46a98d5224324bbccdf07ce2eba481cc6d03be30420e5c505039506a6276804b03511aa6354890292eb39f409949739cfa04ba4b8c5fd01be360a45ac4631169241e61281d7120d0ef612683bc92df2d445de8db092d7034c1f38d6092d313bc2758c0492cf13b427884f319510ef60f183bc92772bf458f83e7164d241e61281e3180d23e62168a3a91ef110c47ac111084d23ce4a0893d085e24ea477c941127210c449e48cb8452311a0d4c02b1a4e06a2463cd050265230e02580491689230611e8de890a715d44294231967a08c45b6822f1679086610c812c8e4704ec23389b688f308a423c471d95961c8c17146838d0629b234dc60b16151a1e0be8183011a3412294c5fd0a52087c343808303111a3618d857d057a09ec38e868d0d3622f6152817305c121a6218846f090d2196390887c837b01340de48639ada09121e2c3c505c5217e32586ee90bb33a466b84b319dd215e14c8ba08187030c1aa48558c1615ec2178e6c90a703941eb484589e6213241fc763149d1e7e5a3824d16991e7617d88de8f030ec41bd476181ca21f2343c0870d0d1bf662b828d17e51afe05483928d0f14a410f45038a060d62212c6050849190627e8c1a8c6306740cc82448c331ffc3fd842f0fed0d8e12382f1043d) (ReplayFast.packedGroup 6 0x89e397822704d61dc2113ce19044d18a619d833d0fc228c43fc42278e5e1184166866b04de023c0ab833b067a202c41c8791060e1e5c4158a310c521fb441785b10d72089c38e4797831604ec0ae864f0daa26bc705882e8cd719ac3974791866e0cec3bdc39b06f519ae137826b0ef512de53284b708a636fc00e84db089e087459c44b78e5e19ac3098e03096d1d66309832a8cd7184c6e446618fb221f441046298c3a18a22e1cc03052231822dbc5b71066183441b45b78c12182c4174571862e36122b0c39f0746202a2a9c74510fa1d3a262c5eb06510f1617f83c4896f1d94138879a896b0cec19e8e5288ff385456544538c26380a227c613061a0ca221dc43b08ea11cc40a443b8e9a11bc3a943a5876a0dea1c8c11108410e36076885086d30064008807685bb0cec19e85b708fd0b362a98339067602cc1cc42b7866e0cf466c8c9f07ce2e9a156c54b07210aa60a4875884b320641378790841b02cc2ee41af99ea0ca20b7c7d310fa20420afc2cd1c89054630d803b858e0caa012c0251c5200ea08bce5b08ba399a055c5610e3900ee01282dd035e39e402a811708ba0c94733835d152a05fc0c180a709a6141c12c8dd3001e00ec01f80ab041a0a1c15b820d14aa299449681510c3a0ed45bd892282a3134c532820d09a205446f085c30846113c229837e815739e402a8025064a029c0bf8dd30076003c22e8a9504b20d7428384d301560b744a5828502be05440b7832882bf18741da888704622a2447d4117804a39e402a86cb00be340c6e188bb022e01dc006800f074a057c16382ad1b71057e02f8369071a22ec72d815f05520b1c6dc42a985520c8c374831302a90e9601282dd035e045c02a8077007e00ec007800d1cb6340c45d805f1b861b2c1ca89b907360b1c191832b0dd236e41738613050e136410e82210626248c1d2895d116e245c4b243a5874a21147468c08874b2f9463482971731045e72d8d031176009402f8dc313261b2c0cd8e7900aa0ce408b436590be2e041478bce822f045c1b280710cc21ba409580870ae236e2192c45d152a097216ec03d135a029c6ec84c70f2e38aa136c4b5074906be01281af00be370c1028e5b1a06045c45d86cb033639e419c84b7025636e40c482ad026e038404389bb04f210dc21c843b025610a46f08323064a180417b866b04da1314523818f14320b7434c86db181a293a262c8a3110622a416e85b108de1312136c26d04e2222c17b8859111e21fc448831308de140c420466b946609c444444b7835e396c68181171176009402f8dc313261b2c73c80550672108c1b280770076227a1b2c0710312037c043855a835f009473c805508ba0794733835d152a134c283825d02fe029c6e98125001e00fc0958d6b035e0ed41b2848308210d9622e81af076a0f5c23b8a56835f2edc443866b096d009602a898d035e01dc4868933108e0094358411d911a099c4364025807a29b40128aed0492091448483091ada13441b28ab71c5609c41c1811c86cb088401e803f14da2bb44b382450d1a35b428d84d1156e14dc715807f06ca1bc24abc3130491252e08782c7128b22ec15a490d835e212c4868933931222f248bca1f079225640a98932921b24fc1348914921300f412483090d1922ee28385891a7122d60f2812b0b3122c61638da48ba71ad40b441af835e0eac2e948af91660f244984817916222ec1f588ae8ba7378c0d7424392620fac4a141af931a387c733805506ba131c2688507035e03140518339002e01c44df824302fe134c0888e791bb2174c49e8817116a049c095841d13320c8c073828306120b9448648b5822201c46b582df01ca2a244914817927e0e7449b45d38872351a121cdd903ca04ac4a241af80aa0d742838a951cce005c70f8a55131a39e419c81af098e01c46ec86e903ca34ac0958125058e35ac699824316722802121ca6504860c8451e41af80aa0d7428384c71cce044454a80171c3e01c473c834f06721ba43388e3b1a56174c0d78429024e107421b834d1bc218043098493102e22d44ab89611362252a45ac8b51211205e49f88170ac625da484c4a90da61adc6cd8916835f174c03886e91c7604dc088867109a6131c6b583b701be008c1eb808901920e6c0d78a3d12123764121890d96722402484c111064204c41fd83fd06fd17fe0c684671a9106be5328613035e17fc2d48b39121a22ac48584491211174e30e8d55087212e451e85d30bfd28f608880710bfe1ba43388d5d167634a24a2cd6b079e0f1c7024917928a267c48b49e7886e35aa35cc473031a1ae2295c3ab1ccd0bae29582eb043d07960f289e714790d96356838306c929b659e81d514d92cf65a481e9166d2cee37485ff029e35724c4c54b13112cc66ec82448ae3038401143258c260aa42b88324964f124c1c04b1f9d0a2fb2588c5ed06550ab61568b4a9617113424943c58c0e11cc1e2496997be2fd41f38b7e92cf259c4b48be309d22f82584c31306452c0e1d183c895ff17bc6ed4963878e1032496c92712ca24cc4b183eb12592556218842b12a925261208ea4846f00cc1a186a30c4a145c27e8c33046e2522576caed03be07a45df4aed980a07546174ad9891a104255bcab703d2075460e4ab797d6077c5da4a6d83be2d0252fc4eb09fa380251ec1e51766))) (q (ReplayFast.packedGroup 6 0x1f2c3e387c90c0e1c8c69e8a748517137c0108337067631bc1458c5f1992329414383bb05ae0b943508531188516a62d48c8a8b77123c20345a98a9e1efc149829900ce2eac0928c6e8a9f153c2d4833b17d20cdc5ef8bfd09de14841a186a51a322f2429b45a9866e2f7c033803716fe0494191454f866e2f7c2a7833b17d22cfc03f833717be16a41a086ab0c7e024c05b86a10d5a16ec58f837f17fa120c6f88e230aae0e0c1da45bb8fea16a6010833700220cf41ed8bdd12d2040c0b28bf88ac300840088a9c8a9f00cc59f45398e5a1e6c134803b0f05019e19b806719422c7419c8c9716c205dc65140678076019c0108019003a136c00885390f16086c594453980761ea42a7830906260c543df87e10e9220042b0872f0a7209a43b88e190ff91586066839b075e0f243fd454f80ce092229cc265027b00ec3d4406780ce133400888530365019e2668011036a08840d981d3027a0cec12080670a9e02e45b48b4d16e6148427785390d3d153e5918af9161e2cac290803309de0d0c29cc6a10d4a19b468c8dd10b75019e0338af9161e2cac0198d6f09de19ca033c02d0096019c319863b035a2dcc6b78c40827b1334008833906762c84657802d036a08845b28cb9017201fc277813c8a6319b46b244e388721fd225bc6150971117e27981a6889f0c4c20f41bd8a0206f221cc337067a32941f3cbab07ce336a210c7df10fa209a1d2c77f0ed21dac3be82bd0ec50e8618e831f0f490e7e70c8766871b0cdc2488380855b10a44bf42ab87520ce419d82ac844f04441cf40c387561afa01dc2270076030c15543018e8e1d741f587448557137c01082ab1ca20a1c0538019099a007419b84d500220cec19e8a5502f638440d981cf1b6e397412e82050bde17f42fa832906560bdc15c8d31023e04ac0928189081a055422b846106020e344fc430194f60c043f087cf0e921a0c400438d8e861f2c28187bc8557133400881b505560b3c03a8202855702546ed80a704ba0aac00c84d5039e0e26163817b05ca0c8a180c7731032144440d42ab803a136c18c821d15fe0ca2113c0c300760b746a7830d003a136c532821d1bb617f4053854f0c260cac01084d502aa062470182aa83bb0c046ad40c3818600ea0d7c33706760406248837e8187137c010801d09b6030c0808285034606ba080c0c3003a136c4768101061606be10e815b812a376a080c0a7003a030c4ad801909b6135419483230bde19a46ed81a30439030e26a8b09058e029c4cd80c7161217bc1df825c8077270c061803b1c52056c08041a3861606ba0adc48b059a0cdc19d83a482031cbc7148755020209c439f4101859e1cbc7148755059a1d2c1d0874308c2133400e84db002204043ae844f08fa08740da8b390e8104066b88753067a0cac16883230bda1d6c17b82bd071210a42178d6b0e9d00ee06189c30e5e1184266801d09b6004401d815b03ba04041858313043a06d459c8226820313340088101036a089c16387df0f760c0c167876b03462f6a080c4df004239441948287071a185c0808a3b0872108416387da88730b1c3ec44219a9a1b5437d82c70fbe1f343ee85b105f635da1c6c17b0f75089e163878683bb2c242668011036a137c010801d09b60c8c185821d050e2ce40bd878682b7137c0108745058e2b4c0ad8e5102eb0a1c0bd415b8eaa09bc3a0403b8c26354401d87448187270c25b80c31ca21cbc166815b013e203c3f18a5502ea1f041f5880c82b70b340618e510e5e11840ad81758316118426f802114aa0a1c0ba817b0fa21f743ef87bb0f9a180c2d882ff071a17343e987190db611ec24187d7135e1f620bdc2c7021e2c44159417580420cec19e8137027604e43f487cd08be0b1c087817482b70b340bd8e5106760cf418e815b026e04ec09c87e90fe21f8c22f8a550b5217ac3de87ef060a180c2be8d770e221b842a08dc90fd905ee19c833d092a126424d8809100a10e41c8415b854239440c582cd003213540ee86df0e1629540ad8105021205ec2108227039e14c2210ca5509c60bfc21080f10f82172c3e444219066172c406417b86720cf43f887bd0fde1f9c15e857d1d1210a4210415b8e160c74316817b0c9a1a2c34c85390fe21ef43f783051ab60af42be8e8902b61f9421480e91b3114e629c87cb10760af474845398e3616c417f89b304f635dc4fc41dd863a0a84728818b059a006426a86530caa041408481dd039e14c400c82a109aa073c52a85390f8a1f9c1f588248a73133400881b300320ce419e842100ee10dc4b787730eda1e643b4453180321334008877f036601dc4b744e394aa04240828d5505ee0e7c3e287e701e220921cfc339067a10e421041dd844e077419c833d1c16380c1358820844f0ce419e882704d6380a0eec339067a386470185610bda109c3e283c90fcd030e397818b059a137c26684db09aa0ce419e82270f1e1e8424d809f018623b43c3831d1c1614c41cf8acb0da6077431681050212380c3c9826b8bda109a0eec33b067a04ec09c879514621e22061c72f044e1e8423080c30e5e1d9413880bd0f36135426d84cd09be1724298801906760cf40a881cf0a7228c43c28a1f0f29030e3b28dbf059a1e3c04f87a10316137c26684db09aa09c43cd85c90a620e7c30380c303ba079c59b815109c5) (q (ReplayFast.packedGroup 6 0x101e0bd8dab06450b2e19d833d0b6216bc3de8a310f8d0ade19c833d0af615f415b4229866e0cf411483a5060a0c0c1658740874b007426d803b04360bdc26f80210f0a0bf418387bd0e86051c17982ef0bd60a141638326859703f420f422989320b2c247803b099a00440da801909aa101c6cc8229058e0b3c09581d112de1dc2114c01d09b600ec10d84cd002206d4191832b0bda17ac30d84e3074a26f46c78228874b026c03a8dbd116a35f439f83a50ef1138e59c8538880f007426d803b0436100416a42cb899a126400881b5066e0cec19e8407081e12dc074812701fa0c8c18c8a3104061ffc0f687790eee1cfc0c682ca896f0cdc19e84070252103a24cc337067a10f42418406888f0cec19e86e114c616bc3d38a310f61108626f84cd09b613542ef84210f35102621b840888830ce419e857b0afa198221dc499092e207a061c3390676030a216c2ff1b6910ae19c833d0fa221f440244218f060c7c2a186e30af615f432b441f891e103a1f8c60b01360ce419e8597129a15f421043e186720cf43d2887d0f5d0ea619c833d0eea21f43b5433386720cf42bd857d0aa50b5604d823705162ca204dc42908120ea4214809b05aa12dc3fd42d586660b543fb43a98fee10ac3fa8333867a10a404d83f085ab1ffc21687f48453137c0108333063104260be81308137026c2668011036610a416a8109094a10a420486188213042424182290c32026c21484cd002206cc16ac2d50b49057e26680110c3a0c9c16781b282131fec3fa8447087610b43ff81570136042420f83e08213008419b833d15520ab204dc43b0a9e10ac04d84410932104c0af8279066e0cec30c87f51b221234247847b0f9e20043a487f9063a0424303837b027606341cd83a9076218443f984e30e5d153e22087fa813711043fe809b0ff5107e17b841e8a4b0c7c1f6c03b0f65026e220843b02be09e4292860d0856126420986190fea3644246848f08f61f3c40087490ff20c742c08acb031a16bc36983ed01361b82292c33906760e6c1ce83a30fe61afc39744e39b2a1b4a245c82914621faa224c249048a0c2410f44178a82150c40482cd0f65026e2a1853f0bce178c24c8339067604ec22484170c5a026c1cc847780761eaa1f6c60d073a15041f644418876057c13c84990912120c245847710021fd43a487f915aa10b409d86cf0ffe364422087cf075e0e9c18e81090e5e1fcc0c5809f0ca90fb637186db0c210eee13483ec82bf08a43fb83bb02be111c271848f0ea610bc20f875a89c7107c271842b085a20ca271c41f0e9a206c214842f102a03f46cc444789161d221ddc3bb087610b43fa8483077610ec0af842f085a205419c833d091a20d42238525190d111e21783050f9110ee11487f687db00ec3d743bb8452057c1dd843a87c30f6c010833700220f841f6810317210eee1dd815f09c6158422344b5859a1eb2223c15709be00840088d570b06040c2a78447053212d22c1c41f13f1158624183ba89c70eec0af848302ae138c3fa83ed8042004419e83db07c20f7c0818b9287c30cdc19e83e107da31e22a7c2c70509149620a8c8089c70cdc19c833d18f2105463b43bb8452057c1dd443b883e20921ddc41f0c3108a621484088417150c405415f885210241dd87f5085236640af816504161d3c217843a84171efc010815f0776137c00c84d50076082c0e8828504520b3c2718bcf181e07543ba44b983ce169a114c4df00420a1462484e3057a1f52105c02101d20bdc21484df06760cf41638d3702f60a1c39c820b05ca0c244338827045228c440f82cb0582062c3ba80750e6508a65ea8c3704522d620afc15f0972049426f801909aa0b3c16382d300761df40e78cfd0fba20943db84b50372079c58344b9885236620afc3bb05ee10a426f802106760cf424784b9050a0a1c518820b104a160c0af881f0e9e04ec19b833b01d2168c4f2860110421dec2ff420b89be008414382e505ae0cdc19d833d0a4a10546618b7117ee30fc1058c9c8a4b0cdc19c833b19622d9c64c8be71872082e03f803109e608a4292834504161a8225cc4b909c70ce419e8c59082a314a25cca55104912d619c833d179a10545e5444786720cf45c48415170d10ee241875288130ce419e839087770f6c010833700220cf454e82ac86d308f45eb42b78f7621f43e2406780ce049419b833d06d20adc1f283ef19350da619b833b067a2e5c2048b9b17462e9c22383e307750a2e11b8221099a00440da4237866e329414584cd002206cc19d83690516019c66284eb03ee074c21d8cc70abe08da1b4c36909de13ac672436986d210ec03f80330516133400883430d421aac35286670c7e346404986470366019c19c81d303ee157c1348cb70b36309a1b4c43b00fe00cc1458067067232e41a186a10d56199c31f809306d2074c0fb8ce5185208dc134859a86d302dc1b4806688770a2c266801103660a2c03381fb0f1a0c8c03381f704821e7c09e43bb86760cf440984b50552115c40e85eb097210ea18bc29917550a2e2d4854f07760c5c19b833d0b76002c14587cb0f861f2421c846f0ac2338a145c0670516049427143bb8b52153c1dd80110042040c27143bb866e0cec1dd8531891a0dfa1ddc337067a101c17b8067066e0cf423d8483081a03a4092828b0e86) (ReplayFast.packedGroup 6 0x5043e68a310fae287c0d18744828315f415e8e88827b137c010833b067a04f45188174827b026c3ff8791020a0404237809f00761b5437d86d70e0a1b6c369860b0186126c09e85e10bc617942d7844702823a24160877682830b1c70c84071056098c3ca413d858e173417b8303064e186c24584208203129408287910452019c3ff809b06720cec19e87f1146220b4231809f0dae1c141f887cb057a0b043ef877f10fa214c413830b0772124c66e40c3820204f416681410f66030c155873704d220ba0a0c13d020a1e4403387ff0136182c0b9846f0282027c36a86fb04a618a20b9c2cd0f72030c155873d04d220e20a0c0670c52026c3ff8791020a11bc04f86d50df61b5c382860b020216bc2e682f7028205c604d8237051608ec5ff41418ffe08a404d8339067a23dc2bc85ed1d120ae4193413d820204143c880670ffe026c19d833d101e1f8c404860314621254237809f100e1b5c36986d50db616bc36187050d921bec12985cd05ee04f4215857b077210640b98da2827b180c04d831d0afa164c3718e890ab20ae4302880a820304041d387f28203089c082879100ce0cf466880f18fee0ee4314409f8c1612a2037c09b0676330466684b31991019e033800b00dd019e3ff80f109be019c16b8021013d01be078806705ae1ffc26f802100de027e143874302f60c02037c13d045201bc1548101102a20a4234809e820301bc154813d0ffe08a40a0881308ca04043e983eb0f85050615487ff027a180c2d884df05ae026c010801d09b60cdc19d846f020200ec144821f18c2311416c85cd0e320de436d8c3c80df1184240806f0ffe04f419c833d013e05042bc88f4828311840a084950c0616c418d809b066e0cec37186db0ef612a20a0c03b08c2180c2d8809b06720cec19e853f028205bc1c983990736060c25484270dae1b542f687050df63a242e682b905ee0c9a0b7c54f04161eaa0a0c4610b62050417b8e308283186c301809b0b9a1c5c3828e8905720caa04fc13d0ffe04043ec83eb0f9101be080813d0ffe026c03781411042110441487d9013e15443604141827a1ffc080806f02de1f541f587c480df10ec3ff813d0c0616c418d8229013601ba080c7ff027a180c2d8831b0452026c19c833d10fa10ec0dc806f820220544098811028201bc40181710dc6151401d87ac82e31b6c362869d095a12a42258171070a106a037c09b059a030c15587ad0e62206403785431a5d06e619c833d10fa10ec3ff813d0c0616c418d833b0372208422088290d820ee434e8cc3196a1b8c1c3841710120aac41741b9827a1ffc19c833d10fa0a8430185b102de207c0a081b905fa1734388803b0d26081c1f041b98452026c221823682df10ec09e87ff0e1e05bc17d87c682df1c3c2bd86030b6221a42e6818f0e221cd401d8a6301861ec42a28806827b019c40040f180ce200411480f108ea1fd2078c2ff0ffe0b5c11484df004204f414387c301e205ec3e9413d80ce16c43ff860305fe140c2e687170e0a026c243815705ae006419b84d5067a04f463e8319007605bc2038d7103a209543d9416f8076026c21c84cd066e004419e82b902560b3c2cb884f127606cc6de857d120e0ea209ec22902ae14e2033c2dd00cd02763d187bb03721da2033c22900ce02746ea83ad027a1cc45328258827b019c04e87f9027a1ffc0b783ad08d6089c2da849706361ff43fb86090a8215ec37286d082df019c0058748827b1fcc04e83a700cd027604e806682031ffc1148339067a04f204ec337067612241bb4067813602743078067020205bc11b42618bf2109a0b7c22906720cf40b74101866e0cec08087810e69040601d82610f61019e04e82d70452008400c801d09b60aac0808815096e0ec401d821f016a019c16a81550dd2110a0b7ca2111ed0406080810584521fd2080c337067604040824067892208a404d8339067a15fc2b885f311ee019a082c7490076118c0c6809b0ffe126436a864f0f321c3c15587a30ffe182c18d809b020a10ac2a282b705b5041604d860b063615f416d85450f8102763fe85b7045202744098829013606bc3a8818d08e2367c36a864f0f321f1a04ec09d0ff5027e1dc8d58813b16dc04e872f0186027c2a0854308ed027e2db87ff04520ce419e809f020a04f62bd857d02dd041618d809b05b606bc3a6409f8b6e0274397809f073a16d424b831b0136118c25486d30dc215e4114809b06720cf447b82370516224a04fc0c30b6a125c18d87ff0452026c401870f08c610ac2be86e105b61b4c3a584a907360e3204ec1410b6a125c18d87ff0452026c0c783a300de1b4c04e857b0956027a04ec09d0ffd027e37085410a8612d4401409d892e0eec04d806f0dbe1b4c0c78339067a04f42b086e10af2109c0828655013a027c2a945618a82150c2a9c42b059a0f8209ec09b00de1b4c2be86e10a8604f22a7c5410a8a1ed229cc0210022040a271c57911ed08a61148337067614c224cc60b14e9102618d831f0f4d08a640082290ffe10242bd87f689170b1c203422984521efc04d8221046e10f43fd87ff09161c2436d8791093112de19b833b06f51266303809b066e0cf42548acb08c2103c25b80fd0646101c18483008917026c74482b9057a1f3c203c4df0042101a20fc33b067a1b8453185af0915))))) (q (q (q (ReplayFast.packedGroup 6 0x182c381833109fe16520cbc3450d5618dc25c4069830a064c097831d15e2065420283db15362b1c53c80691d01065657585f1093a12842fd859f11f1064e19c8125000a064c2fe85f1032a0e6c2b6849d094601d44434195893a128c735807505f9064e2f885fb0b3e064c575849d094223ca0c9c2cb00fa0ce40c381d305b22a7c029859080fb01f454d8abb05320d42047c31d15e20edc379830080fb013419b808f15762a1c0c98351005e05640cb8af315822b945568a79158e364c19a80d3032a01f41618dd70d99065e19c8ac103f6358c3938aad158e364c110834715e9064e1238044811f2aec579808f06a102466e786cc811f39cc102833915820684543808f14f207ec6b187271b26088457a855f05b5023e0ac802f00fe2b94069833506722b04161808f03ea2a7c0c982330121023e5728d63158e364c275808e801301f40ca804900110136026828f06a1013655d833906a203a413c82cd06a22bcc74180d1032e17f40c3820903f625246b18dd904b62ab456384c7150e050403e832f006e39ec54f8acf049a077c02681ba84132bcc53c837703a607d454f8a8701720de4563804504822ab457a824d0abe08221bcc0b900920e2a1bbcaf31d06358c5638af506cb372c55c400980121a1219ec95512bd0cee15c83398be20caa18ecac106390cde7378ab4866703a409642a9855211cc23288d6865b0cb401b802d14d50cb6546802914e50c9e1158df2863b11842fb85f1030205a42ea831c863f157c562431d893a127c04d894708ce119447543038606260218dc49d094627f2181c98308ca261a180c49f09420b346a08ae485fb0ed457042dd9b962c1216dcac715ea265c56b42d983be2bca16bc49d094202744a7400180022a0a16ac01300ed0b3654882cb956a0a4454d42c38092012c74042b789da2a6a156cac31cde2aba155c4311b3d0aa646c846d13fd04266f380fd0211017602e8a8e854f123c151c28902d1022e045852d043502c60588022844b26341ca805e817f012c05f8d7f0d5d0826112866f04110a8634b805f133105361208044802300440a6429f80220a8a145c0110ab50a260088e3a84b3004429342558022231a129c0110d0d08de0088670845300444dd41438022050a113c01114b1082e00889be840f004471341e1802212ea07cc01101f10146008805083bb004425741bd80221bfa0dcc0111ae906be0088d048353004468340238022008a0b9c01109c905c643888a680cb13bc032416f85ee0d9204fc14b013d057e01c845e82a70b1c4de410d821a27120a0c1f70ebd04f600880c31b8104ee0c68d48822b08842e7410583d606a2080c19f033622c2078c199033625ba061c4e10332133c26e84d7033a2ce431881148043054c01040a18022033472189ba813f09f417a409d92a6225204dca4b11ca11b451f408f806e034c3158344810328bc50a8a37145a0a7c503406f9b3a0ab41f34067807e01da01dc3e907ba3272010c19f033a170417a401d84f60a9a008ca55002100661d780cc802300643a4803b002229943c6401181361ffc00887fb00ce18a424c86d50c9e063411487f508d604ec0ee87be803306bc01d4011844e0044033822901e21fd2008c03b00ce08a40108019003a004419e8dd509121fd4314872f0fc2002c2ec87490f1611ac0478b6e8077200404e809b0f220414037846900762172037c03b020a1ffc30180810186126c033833906760cf43f58525088228c44148253197e1c4420f8387199d00ee01d810508d2027201dc03b013a16bc037409d80ce18a2037c09d01361e443ff810100de030c04f83870c06126c2e6871101421b82080cae915de12cc56f40a1820a1e4411487ff0136008419b8011067a002c15b8103066610e46cd80ed09662e8204fc09b067232ec65e84b3196502763ff86030102030c24d806706760cf43f58525088228c441485af0b9a1c4420f854507d900ee0b8809d05ee020419e87ff0882149430180c3093608a404d833900761ecc2a2841f0e023a2415c83270bda23da04ec4df020a05c404f82f70042006419b84d5067a00ec0e88d5702be0b3c0948285184a0d9404e409f813e0bdc71e409f86720cf443e822908850206040813d01361ffc3c88105020211bc04f86d50df6182c03387bd0596173417b8e070749020609e809b0ffe1e44082810108de027c36b870501020adc7444081867a04f404d87ff0f220414080846f013e1b5c382860b066e02842c980811b7a1da40f981e1161a30ac0938c24810304f405081d31c320202050c2b70ffd02060a082a1027a0b0c3ff860b01361e44082810108de027c36b87050b26030c1c1816f02820a8436986b70cea1b6c24d833b067a1a3c34886670d5a05cc51881b9088e1b8c0508a53133e16bc04081bd049d06e619e831f15c61ec41dc83e082e7019c3ff832d0e5210243f686e30a1e14342d685ab0cb1050609e80670f7a04f404d87ff0f220414080846f013e1b5c38286db0c16030c24d8141063a15f474482bf007605cc16586e282e715141cf854e82830cf419d8a310fae00ec11487ff0c160404082809b0f2211bc04f86d50df6094c2d785cd02e21b6c25280c309360ce419e83a10f4a151427186e2827b026c3ff8791020a0404237809f0dae1c1403384df00420cec19e813d050a) (ReplayFast.packedGroup 6 0x23cc0f7825e81ab386406a42fd87de0612174c57d057a1a6a104c20917fd088e1f58a4883fb226443a889710f60fac440413f9cee376a06ac8ed01aa08841678223040204fc05382d103f9088e06a88ed059e07dc6988a5503fb0bf41808c7504dd06d62268e70827f00f40fb813f036907060488d82822f2c2c1bd40d59c220b3c0fe82031ae207041118d7104622ce406182350442380c0398613042a0c646bc80d5022e177210ac0c3042a0ba40d7803884630ed44438230844702cc12883b5110e088a18dc6090c16291a137ca0b04de21e2180c88f04de293217ec9f704de21ca09fc13f04b90b7e0f882ca85bb0ffc1be406b817201aa0b3c89b02cd0b6e2de81b485b317ac17842d7812a159a166c05500be0c92165c4eb1c010b0e0908038856f0a2401c42ad81b2008a14ec4d9050509e612282e9049108e61108b39047235e212cc4c30a360f04222836c806b08f401a424d847a148414d40858112021404b423b8c36378211cca0f1ce100d603f80348467025c01c8121081508be11d821784722dca046c20b00460f64008836b0119084607e82a684132eac1488c5e840f27dc4f7839d13e907d60648abd01cf039c10541eb90c204c20ebc9a9134610bc4d241bb88e6119447141ab829e052c01141a180da050c01c80a3040e05a20cbc10f0071065605680a30769035608880d50dd204b403982888327029c01c419190be2f6a0c4c9d104c6262a0c3c4751aed016e02d8057007106165d68ba507c62e620c0c5b9061a175a0bcc087007105de2d882ff090d055e0a3830b02cd0176087817b014e376c01c808701c208a2000c00100b9041e00086ba820b00042e940f38002210a077c001042d037e00082de81ab000412c40d380021b62068c0011ba502ee0008a98812f000435a40918002037a028c00100a101f60008d8680d300043834065800215a2026c00101a900e6000818880570cf44a74009827216c44694005800201741ae4001809a00ac03280010072002424e84a108860c7457883f3000a2bcc275896b15c9002637b80088003061427c800080cb0134004812b15d500ae169802a809b2bcc032804d082a00e419f835114722c14355864b00720cfc1a88a39006e00145728e6f156a03440794065801239e4567404d800a208a01ccac700d217f42f8856b158e00e4034817880732b1c0348ae0806b34740188cf6805717c42fd85a08013002415c80348013002454d856514f200ac543804d000a36a41ed80648057159401c851314f21594002831d15e200ac53e8a85020e0dd45798a7f150207ac28c8e2d15b500ae002831d15e200ac562810706ea2bcc566807d15b900ae01580051a3a08f433186490c7a02440ab8097000e03ba048c0051a3a1974312831d15e2127424f809107fe0dcc1ba8af309263a0c0f585c51a2a37ac2908ad08123001468e86630c9200ac18e8af1093a127c04885c509260f6c1f98db3158502460028d1d0cbe346427883271bd62a8c2908e73157d019631186ab0cca08bc0d5404b80960192047c9f313ea10bc4fc4039830a0ccc01c407d8176041201cc009152629c418e8af1030e061424e84a103022a2c01c82110802110c026c58b005600145798e8303d6064201cc185085204ca004c009006b2b046c640098012074c1a881f5153e00d457984eb006e3a0c6f28a78806b00d402680390be201141208328809b17c400485fd0ace07d454f824d030e09745798005063a2bc424e84a3139227344e7855f073a0dd456e403995e617f42f885671556157c002831d15e2061c1ba80c706362a92004c0091ac600d65398a7d15e600142fe81870be2031c2b3831f017221da004ca7915ea2bcc7418364800b023c002803500fa0ce42fe818703f625246258a9f04b618ba002c005158206140048063025d00260268009009a06dc0c385fd04ba001401a807d067217c424e84a10bf6023c0fd894915e6167c01c856703be093448e891f123624642af842f15cd023e0028564809b001419c80351582061427a8c4b025d00e60028339006a2b0402685f1094217ec24f8aa7154229bc6a081fb081a2bcc2cf81df05ad001657a8af3011e00e403e83130009023e0478034800b00d4002808f87b6002408384f5069a2bcc57a8a79150e05dc567400995820134250849f156a35046c94005811e001474081870bfa06dc12e85f10ace0ce4167803506723a940c380c70d61001619c812b011e0c74578849d093e00141ff8a65092500165798af5006a2b041968e8100fa0904002804d012229cc1568a7d15460cd4069800881233a042748e8314f2077c048408f811e2bca05fc1f1017d023e19c8af5150e05dc0958a7880733a0c19c803515820014752804514f20b745634035867200e40948a9b03260d3c01c808f06720c74578849d0bf62a4401a819507fe2bcc15b88f70b1604ac53c81eb1b0106565488035032600e40478339158e364c279812b032e29e20c9c039011e12842518a9b159e0d8473c8a9f15e6001453c81d71d060adc01a8107158e364c0484107863a2bc425084a3094e0ffc263861e80d30c741ba8af080732bac0c9808f032a01a454d8185025e0c745788405158e061409783db01d201f417b804d067600e427983450d421a9c31086c715ca0a7453c8415020e10d4340804b0866)) (q (ReplayFast.packedGroup 6 0xa264e089b508da23220b5c28902d50a564c388bf08e6260a149c29705262f6c14a8b80852f319c14c8bd485270a5c1498b9487df010405d43ed81ba0a0218bcc8b062e2ffa1dec3bd13ed0fa62e18bac80cf014c03340579a06083402b43e784120edc47943e590e627dc13489c684a307241288091044d0f8e51985111469000653b80008373126c44240af9b8606e402f84c7015d0f8664c8d2d18310f7e40b88b887bb250c457893c823b0474138826513b50f5e6458bab051e317a1eacc2319aa078c59243c1878232121e9c1df03e22c3212bc9431282248c49e85d1116506e66e1805f037226dc12b43c198ae0a3c5d043058416031a17cca6105f21e7447542f9860a0be450e41cb94a20c144744057931a07240e5805707310ee6425893f074624f21b5c48f0a5d05c61b583a9011e334a058c1710c0e183453440ad815a02c21b5c3b91cfe0daa1dec873074627d21b5c6fd1909058e0b1803885e7238467e857305e500ee1de803b06d632921decce3194e0f7c66e428599fa0a14085812e8507038c22a41078506155408343bb881a34cc0b7428d9916317c1468bfe8773321442b8bf2860f0c1c29b43a5927a24c44a1871d11650ad602e890082f3020c0bc4287856a0a1c4fc82bf12f10da64948921124a05dc45643079a360d0a16dc8fb12520c1c456407d80fa0b6a11fc05f047d0d6610a831885db23cc4498900856b243c47e82bd11f50a464a0892b057a248a143c2c10576264211fc99906b22a5c28382b482ab0bb40aa422f81ba0a1a10bcc5b174e0a445fc4191842e08bc11f836882df05bc0c842fd88220e9420642439256090c4a041859b360bf40c243b794f607a45e043b393f627b438e88d4876324044d48511134d03861ad8e5c81bb038406e8038875327e4491851113ed0e9622883d88623091412483111ad90e261c48caa8743022c1848d6c873f0c4c71b439d899237621b9c22106e50e560f48844872713b471c438f8b321aa44c2438d871a249c424826912250e361c6826504e2273a1c6c87704ce21aa1c5c337050d0e265d783ef19d90e1e6c1806e870b250c498893d02ee22ca02ac055071d0e0610580c886f329dc051838105aa045a1bbc36f08ad0dce0458b38836b0dec0da838086d70f8c66d4213833a039467c821300450d9602e896d1a4224021b0c98f12050d7667381df18550d6e0298b01014e1c5213ec3db04f90bfe45f898705fe25ea14fc0c3053d0d4602e8c4c8373030c0dc427780ba09da13ac05d04e905c63048170869f063439241818c260602155c60b05550a6e11e829a868f038c1e943458b1213da14cc299171d0cf60418087012d0cee4e5826510e90b561bd836d08f60e02006c00d05a90ce61228337043d0bf61f282fd19390cde12282e504910cd66218b2d19ce32941de8c2a866738cc71a86468663030c105432f91aa0c9e19388e882270a04089828281ab0354525432d8352108a193c8df11d60fac46d432591d229441e48a1a863f2944474864514350c76043821e810302044f842f58a5209120e6c0c50071016e2df805b03260732173c9a9134a1d8c462417382e6067c17a42dd8a9a072a16dc05b03990b16305853505550ac604883d68297052c11442a1885234ec0eb4089832e022411441bb931a251204dc09b037623ac2338a44851706ac161427f8022116213ec3d500dd07d643081f4809b0134048840c845708ac11e8b4e845f2cfc1178b5a84df0224008836c84db0b746854263810e0b0a12fc26d1a95085e644821717f908b65a0822d178d08d660a8b1903c63242118c4371449088e08b8380838b021c10e41899c3a031a0b9c17304fe082a0b8c60b0c06299a0a9c759063102761d7856e80bb027402e822102a603e43584153813a017470f8ea2813b386404e807502a6017464a415380ba3a6208ac9e113ae278c1f589d2813b088404e80f9812a22f2077c12902d1035650b8a09044627d204ec05d046a088406a884701de0c2c04e823102a605ec71784cb1cfd03be02e80d5108e114c02e80d5108e030c11a8221063202741628231040201140e282c51ae2054c701817b008203642f682e700460ecc0cb81950701027652a805d01aa05c4077826f18ea0272077c0d500ba0b3c42340d5822a017473e8221046a035418580ef018e028c05280cd075e0eac44d82d103120b1472f82a101f2110c47c85b283130b4402e823501aa0c2c6a8818881ab035402e8ea3018e39f411a8221058a08c412f804102a5035602e8ea308a6098c06380a51136017411a822106320b3c19582010bd6074406a84c709a60b6c17a426380ba3a8c063889b044207fc06a8b3884bf0cac2f6861305620acc18c827d041508c61628202831302740c48a4f1432282c1f58a4c83130884131818913be27541f589dc813b271c13189f680570274015415b80b6072208ac05d1d4503565e284d101a5017671480d5022a0174110815a80bb03540618221063a009404a88bd04be0e24163817b00ba35e46b8832b0bda35f412881970bba021c070828b007a08c212fc221012a22f406a81150442295404a831d01aa08d40538071042a09743938d8909a2087445280870586064c3748893023e35c412f431d9a62088404a88bd01aa0452180c93f1286248c4598d0d12790006000835a84bf) (q (ReplayFast.packedGroup 6 0x29543ac839b042218c41228279055a021c11480cf01ba05ec084819113f20ea40e282bf13d10006000812b013a000408f8011024a0084095804d081a01d46ec8727099229940574011800201340cc8125004204ac20680e30452021c0088075048e1c9a008c00102560274000804d00ea37642648125004204ac206811f002202bc010812b024a2b62057c039039a0de2008c001009a01d46ec84cb098e3a9411082f7004204ac092841108c210340cc807100da0f6c70f80b7026e2af40a5801101c60e6c11483d900f2104c05783bf05a629945218e2b01aa0cbc058813b031a0d5436a864f02ba00bc04986390c7e1884355834107c10136078824901e200841228001023e01340c981cd07420dea026c0f1004209143188001025605fc043804d045104ce141837e81e303c46aa800100ea0b4c70f812b058e049401080f107760ea408f840d018634cc20880711a9e0ca42f58133157a0e046f182f112c60f3410381708267030c05b81cd06e2052c45282ff080103c60618001023e0494010812b081a0b1c69982d301e20c640a581cd007229dc0da80a30a660b52078c021081a34cc03a8e1f061a060410440ef81e20c12041c1990609000607f8000800707fc0cd8304800325cc091843f087a10dc21482b900420f6c70f80b7010603bc11082cf058e0334532832903e2226c1cd85eb000204cc02582f905e234cc207837119e2000c5b18afb11862cbc0d6400399562b2401986ab0c7e38cc0018159173904ce1d481350abe095c0998511039504d652688e7107e291a099c23504ad03be041843f087a10a415c895100ba26ac173897c8097324463d8b17009631fa041c43f087a10dc21482b91c3e00d469880cd0736020c16782c706120cbc06a818d011603bc0998763064904ce4fc885513e504261ee892281df250c527826713bd022e1d483dd064a144441f408394ca00d670f82cf1a620d92010c021006a020c24781088107008401a808300e201b407e83ff0545020e07e80ef026a0ffc1e84035826601d41a48dd9011600d4099806d048a18c41564035806a0084098810f0222387c09980750b4a0274045807100da21841ba82450816084c10b81e502b500d61ed80210266022c1ff843d087e100c1fa8035069201c404180c9014e09b419b886281070f6c010813301160ffc21e843f08060fd401a80710c6207d201ac121073603141b7840500e201b4318827f048a00d41f6819701ba055201ac07100da18c413f8245040a01d470f80b702a6020c01180cf03220ea44fc80350552071415f817b0eb227aa0e2cb8d17a22d5468b8c70832329ec0f781e917a9054e53283a48117022c07b813302a601c419880c88117022c0a9802103d5056e47981a48117054c1a4813300420ffc21f840307ea2af406480a9014e387c03a807104da08e4045890103220794149819b02b6082c0fa8759166506461d481c512f9054e70f813300ea00840628375075e054c0be81110232048408782330b4a34cc19e81a482a70ebc1d583750266031401081530b4a04c407b83fd03ae0e440c8875900720846108831883230fcc0c842118186052a0ebce671c56161c4f3415386de0ebc1ba8133018a01d4038806d004210fc20181d702a6387c05b829300ba25441d482950069075e061828a8267008473e80ef8266100c096402181de01c4010806d01860842077c02101fa25cc01083ff113603ba078c0f10edd0086010812501ff03dc07f80c3060905560438154806b00d45bb41918bb606440eb828d19c60a24359837683af176c14a8ce2806b3004675803519950086010812b03ae074c6b182c712de07c644d8d3102b5075e01083f50256048c0eb82c7059e358c69880c71136028c1a5863101ce0cdc14e833883af0b3c15a41c5919608b411588ca804325cc03a8d6305a60b1c0e28075004201c40368375090612346a981c901860ca41c0805d049217b419681d703e20c5c2cc82da83e3075c64541c580ea358c03a802107f20fc40e2802101860fe4038837503e90716163807500da047c70f857703260724169832114ee073425e810706120b9470f80b71672075c1c7418180ea06020a7c075029e06065808d8906b6064c26881c4829f053c0f88c00829f07a40ef8bba8043102c03a811f1c3e358c169802101860b1c52b83cb1a6605bc1d48ced0bb6026a057c07500e20f1c466820b04521ba40a78087015e0d12010c07505a6358c2058e1f004212140c082c7062a1c840d2833d0e26082610483a9114a25f2104c05d076e24020d2c209011f0ea4673402180ea0b4c6b1840b023e387c1638a571a6600841e1809b07d20ea46764021881634cc52b807500e201b41ed8e1f00420c64110821707ce0ea40478ba917f631742cc81a4842f3624282825106b5008652b840b00ea387c0108309067a085c104805d0605008601083cb87961b7411442a381860a8a144c89d0511052e0a7814a880b09e40e64401990632445ec803516b90fce124833c87e300941c84217842e0ea4670433d80ba075a196c01b078e0cb20dfc1bf08b90b7e47f891111fa0fac48742c591ba284450283c9142507c60ea8c2c83cf079c0f880b916810ab619e81e08533090472040b1894a02c20cfc19f055905ce0bf817284c710c416240838106098a14bc02d05bd) (ReplayFast.packedGroup 6 0x1bc00885a51c3e35c402c4039802200644ba40118002004464782cf0032387c02080c5024a047c1a6803907560ebc26584cf1a4604d40a5822f07220b4c47c81a48083000400880410096010c02680c7191e029c09b404d80220b3c0008c8f00820ebc16980f0808300040088c8f0032031c05180a7009a37da008c05b023e07340628041059e0e6c08f80011c3e0b1c393805f018635546a782370296124c04d814f0021017e39382d3058e049470f857700ba280202dc041059e0ebc00c8e7d025e37bc16980f68083010470f8631018a047c01c8125059e0064000805b048a021c11480dd01220b4c037810114f627c202dc0411c3e18c4062811f024a0b3c00c80011bb2132c09a806f05a60ebc02cc101004a0e4447c8ce680830ebc02082cf073609241638a65061207c44b78108808334c416780010096350c02083ef0c4e131c264817f014602a402d805900d20ebc02f4069898a0d8a02fc0190002010408180db072202dc12082d311f20cd2025c973003301a46a98a55009601a44308abd14ee00646b8805f019601a406480a3019a049c0388861003200042218089133207940cc8c8f014201f41e781f506460c24089404b80d2218455e8a7714aa017c3b780cb00d2033400080c90032028c0258d7100d2032c050800100be033406480250146110c03e83cf11ee17b46f0407d964e0dec188839d06d9012e647804b069901a652a8019019600041d583af0886044403480b1047e344c43e819b01fe03942ba86dd045208641828041071501a6065805f00320eac00083af088601a40888e1f00fa01b403880c5160202bc0f28199191e0292057c93d128224dc459893f12721dbc495849506360aac2a0828b0afa1b4c4988a6314ca250a03ec00100be10a470f807d127a2504459893912560c6c155857d05223962052ca651bb2073411b84c9092609bc1bf407d80be00640008443022207b4063821900820fdc6a184c70656016413540698222000469880a7018608dc16680ff01c2083c1148091084e17b42f985f900d224ba026cb1500971324224401985a6048c052819300be04ac0658001016e39d400c80c7014601f4647804d015e033c16383290bda17ac08b8005009623dc69982f105f1045e26384d109a606cc2de8362819f02bc026812b019603341cd801900be0b1c0f883091cca0422057ca6501950136000807d191e04ac06580cd0736006405281290572017c2148e1f0202033c53282c7065201342f582f11a660614057849280fb04ac06580cd0736031c0518019024602940c9805f049209141758a65064201f44b783090211033e15c805f019610a470f82c714ca0c2402640a582fe04ac063405f85a2383c05480a7014a028c0c1807500020b3c09680190886080c020819f07ee344c10081d100be142447b40cb94aa033c0958d71019504061f189388197387c06780750202049c090812b0002110c04480b100ba0ec43ac89a1019607946af8389022e25da065c0cb121e22ac48588fd031a15f4386408980ea01c40cd8089014e082c3658b010ec20082044c075033601b411b8089039e340c2698509026a109a044c0750336000468980ff01ba022411241379a162ce42648bc48203033c03a8727020104d600082370561040652a80cf018a1b9c1d580cf1c3e01d402e83b10002110c090812b02020794058890f120a22ac48588fd0afa2282080c1cd018a00040cd805f029608dc0c080ff85c2344a067ca55019d03de02e80f0819f033c06380a71c3e0d92078ce1f07620ae400082c703e223144b7890b120a098c48740cf819a0ebc06380a7014a028c73e889b019e0b3c09680f1008238bc100819f098e344c06940f1859e080a065c0cb08e211bc46740cf8002110a065c9c108ea2322058c999028a110a057c5c11cc6283a04fc0c302850006061809f00da000407e8071054d027e000889b107902761528cab09d232b2045c2df11f5004618089008003004400083228023022c008408d83ca1dba010c2af056614240654011811a02bc0088001013a02c40cb80af00ea01b40468001013a02c40088039021601c419585ef044e0724064839b0c62025c1848a650042027c084825304820792058c06d0306028c098863103c1027e1b88410813b00440578121032601d404680210586073453b80a306f60b541d084c91661023605780710022000404f808d021e04040cb809d0261023604f80af00e201b4000808d0eb20cac06488610bd6028c09881e10632067426b84dd099e05ca046c0af00e200040628759011a0d6409f408d802202bc0e6807100ea027c52a8001018a1ba4085809700da00840e4808d03ca0bb2046c299011a103204fc0af00ea01c403680110002008409082c30326073453b80a30eb20cac2f685eb0162028c0808d7d0416393c04f8318816307241bd82d5099237640f28373120102360cc81b109960232057c0ff0002062204ec0f704150046008808b887a0272008c011113601d43938abd07363764265885b048213240cc814b00e201b40be813705ee00040108e1f075609bc298837f08c22954195813f02f618040a0808b01d20cbc09d80d4811704c4214810901160ea463981db1861022e04582c105760b12045cc73009b0cbc04580d48023226c03a806d02fe00041ed8e1f157a)))) (q (q (ReplayFast.packedGroup 6 0x152406b8a23007e10dc4f3873b00aa08c401a83fb0266001201fc8bd0c36152c2a48a2315a6139c02381290086012452a8e3102a20c64110803f064e03b401640439c32186c6e480428093299416b40439c3e010a023c73b144a1c7c54a40439246271c132887280830ecc06a403f934228dc51a8a0706120fac50a403580860ff46e640338486248a013c3db070d001e5d7805d004e2e640198afd000e0e545c04033975e2ec40208027966a2ec45d7802715fa001c5c081e9175e00cc5d0855d004e2bf40038b8109da267414d865d09823772019c03f004e2bf40038b81176200d44ce865b0d5a08f45d784ed006500d6000802715fa001c5c08baf03a607640338b82804f2cd45d78bb10abe13a405c802700ba018c0168333173e0dbc066888c805b155c01a8afd1762017459a802701722ebc06b84e9005a2e641b78333173d01060168b98807f0dbc5cf4035807e2ebc0038b8109da01740208b351732011c32d86ad01ae00d45d84041807e001c0258b80807f2ebc00381e91701001e003809500ba3a3c45e89a6800f2ec40038b99166a00fc5d7855f09d201740e981f717062d7c37786eb0cfa346413b8647017a2e7c1b78ba0807f13d46ec4007809a2ebc5d8855f000e2e84275805d06860c1c35285230a4234645c28b9f097e09045ca85c706e22eb2003cbb1175e158c1cd84eb067e017459a804d017a3444183825f1c9a1a8435184c10a4614841c1800700f21af43128517170a2e7c0da81ef174a2e3c12c812b00dd00e61b8820c806b0dbc5cf80338a4201fc01a804106ce0dd42368bac8063108c2f68328804b030c02882548033051c17982ee801b00640068bcf00622d4a00cc019181e318c27e800d179e07640128c5700ba0e4c1a9402598c60064607800d179e07540128c5106de31945a98c550abe0932012c019181e00345e781d500950066631804918ca009400c8c550a4200345e78c6303d20a6c5a9401980320dbc62b80bd16a500960068bcf18c607a4276805d109a314200cc00d179e318c0f484ed00ba00cc5898c650abe0064628815f0cba18946ef8c5300b6009200ccc6318ca00cc5898053036e00345e78ab3156200fc01c81f918922d4c2af81e909da0174018804708f2016414d86630cbe163c2c6851d0a3e18f433d85e90126006433b807b049d016e0198b1303f2318c632855f00a600345e781e90a160d7c6898d3f049609d433c865d008e2d4a019c00d179e318c02e86f50cba189432f8d1918ca23c42608350801b016c0068221048231945a98c350a4600cc5898027017235bc31f86f906a2318a019c05b001a31941208c350a462d4c631827306a2303c37881410cda2192006cb53008a31440068c4918c600cc58981f300d500ce631804518a200cc39381f703a63194607855f14bd016e00683228093157c632400d801a2c4c6328c6300b631446b1853b03a6303c27e804911e21bb431a8d7b16a5016e6328c63001a2c4c016c02d0abe13a402e829709820c1a006c1fb004a04ac62f8001007a31940cc800d0a7a303c63181df0abe24fc511842505a638344794059933a0a6c32e84c10a29013e1e98e64809b00dc0198b34806b00c469a8034803f0f6c6c1803a8037006c00f404b80ba211201cc00100ed00d601881a6804306740d7821d043604f40794015934e21641d189a4801f003c00a8076803f013c05a40118022190465b40198abe09d200bc97d1356262c1f58994802313ec2808c268007058403240018032000c03a80710022000408c80f5003e00840d04001800601d401a8727002200e455e801910c204c40648071000215c40ab8a551ae2005c221805d01121a5c0f2808a802f02a40538e670376005c20e811301cd00e60018011018a006403a80011c3e00d406181430586065c374804a806b004458480198006006406480a700ea387c1b2806d002204940388313053d0066001811f0022027c0e64003819a000c008801901ea03ec07740038022006407a80fb000500860cd81990119007e1988162803329544b98011000200646c78219096605a200cc01102ce00d418980108007020c00140118022354c01c80751c3e0d9402c8a55007201d40268183002201c403680190262028c0cf802116020004081801f02fe29946b8832306560c242f680df11f20d841c2404d809a029c02cc0110191013601c80751c3e0d9401c8011000201346a98c8f069a132406480a3089101360088d530072049403a80190002013416382d31a8e378c1948b01157a032412485ed0bd6028c6ec81170992139c1b188f904fa0d7449c404d8022354c70f8039024a01c400c8001058e29946a38de306420c243188107044607d2020c4f11182267201cc0cd002300e4062807100220064000804102220132020c0390a56004400c804116221cea020c039018a01c4008801900020104087804d817604c2020c0110072010400c80750002387c025c5a500ba0ec4395828718d9010601c80c500320104088873b0722161406181348083004401c80c500820924000807101760064098810f021601d4038810d0002387c2d28d7106560c242f78281044e2c040f283e711de023a020c039018a00640cc804102221cec1c885850269010601c80c5000201d46ec84cb038200e403a8019018a000403880bb191e) (q (ReplayFast.packedGroup 5 0x2c00080590006002c00083d702de0f0447c803d005626b40138396800f0c4c71882c7059e113c001800b000205b46e38a2707da35444ab8d63013a00640098007001a3714681802900220a3c6408039163602fc1e0401986260ca42f782cf000605b42278a271c620b1c005800100b20e341b883b500ae0972009c0130022001a009c00d005e305c58d81e300650046006828f1925000e0128957004a2c246a880fb003e06cc26584c9098e358c00c802501ea03f406182b90252046c0108011037a000c03282b7048e0524027831d006200ec0e38080802303ec07a80250032007c0d984c90236008409281291aa2113c1898e311a6e004c008402182ca058c123813d0069004e00f801901ea03ec00580010186004c0568033076a221c1ea40138026046c07d801f036613246b1806502c601840a48dba803303ec0a38043004a0c3c00f80fd058e006426282c7024a04a41788285099606cc010404396120096026801f859e03d407d8b09003e04f4429832b02ca058418585ef020a096c1018d79029a0dfa00fc323003e011c70c80f501f6002c0b28161004a080c04b8085032a0df200fc04701fa2c2407a80fb1c5e0114265832302ca058418580251cfe010c04c8d3b003e0122023c85300b603d4584830b008e38bc265817480b72c240b08127008e38bc26380d3040100c6088803080b30ef41d48cd480ab293c448826913bd00860ce805501b204a40928d370236040c67e817901e6136409e8449004101560d1871f0c4e06ac16c832880a70c2418a832e804706a401180ad06ae09841cc40518b6221bc216402d805a0d3a027c0e308b5013602e890100ba0134138800110b10136002805d134d012e087889e807300e41da4049940e27c450a827b0019011e09481270405010e042837e807f118434a403780ba25b442c8269134d00d60bc821e805f0a3c003402d8da61a4c68f82e2805700044434029805e00a401b8af6804f00044d6834701a1006e240839e8023030c0b5400595a638c470c8035023e00146b188bd0c36372401f82d6800b186c16b81511c62295470c861b1b9222f42a58005006a08ec5698125023e010c70f867f061200fc62584cb002200ac0378027003625c2015c1fd0676099408a401182a238c41848ad3006a22f408f8a551c32035c16e800504760494021867f147601541d68557005600441b483df19ce00b465280eb0595010e45e861b1b920b5c2a38e1f061200fc3468c4b0996003c17e80d0807f0c2417a4035917a054470c82dd14aa38c4027805d120219fc1848032800b186c002899b05ad00167188005061203e2002c8bd0a96) (ReplayFast.packedGroup 4 0x214c52a805d001200dc4be8015134a21644d480b3037e370c0c78017131608541748073054100260058e030c26180442982f71c160b3c52a80c316120c240068009037e33ec6e18053040a090400880190026293c5288a0d143a0e8c007801c80330ef402040138022063406180131432286c50183a3001e0ba2009c0c3079200b40078756802321e4447887310fe0fac448400994aa01541f2801100260f240c684730eae01441f580e902ee002421480bd009621e2006ca471116035413481bf13b1002e70186131c160b3c4298a55110e00345848309001601541f2801100260f24523888b04d22762009c84111ce09a44684011943221fc13489d48017221c1678b090c260c2400586010186074c12588ed19f6014c06a818d001e12c436b86d30d121adc0088891149e283451589fb143a297415e8a5b0b3a0b22008c18d0022282c4f48a03160621e2008c4b10da615f417489ef13ee06e44f6400f885210c40ee8a07142a27c41f58a36801b382c44383b5059e295402e803712fa26a4476898b057a31aa005c31f1491001e1638d7080072c24189836b1aa2001c09583131c620b1c16780031b2e113c0b68001001e000c00580c31b8e289c1f6800d06e20ed400883d702de23e401e8027004500461d48ce713f227c421880d4801b))) (q (ReplayFast.packedGroup 3 0x1744d38009127e295408e8e511432002c6e1800d149e003c6b88b09148e221c23f88e6801f29344fb83eb058e282a006c315048d002e02e89a700162994527400b80ba269c004893f023a394450c800b05f627da005c05d134e002449f811d1ca228642d8820514aa2934446800d0d321a4c0058711017a000c473847f030e291c0e18a32801b0b8c6fe88e700362902005c88d00ba269c004893f023a394450c86510c86003400188e7031611fc0058a471aaa0e9c1208a2903ce3822006c05d134e002449f811d1ca22864446839b0182002c00188e6801704e449a8831007e291a004ce190016380c3098e0b059e) (q (ReplayFast.packedGroup 2 0x13413489151ca2000c0268a650211003e52a8009009a0034005884b04d224547288a6500650036004804d0016295408e8271001a39445328010801b0b1c00582710012013408e8e5110fe35c423e8b0911162244420800d040a02ac1e2400d9612210423e88911ae2222c728887f1b86221c1e488728017) (ReplayFast.packedGroup 0 0x200140058009001a212c00780070772))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20569 : (runProg 6 (evenMask 217) (s20569,get4 s20569 0) p20569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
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
  intro h24 h36 h58 h70 h76 h88 h90 h96 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4588 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5581 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2175,(R Z7287 u116 116),Z2175,Z2175⟩,Z3264⟩,⟨⟨(R u1 Z213 1),Z4842,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),(R Z6076 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2383 102),(R (R Z7704 u58 58) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3564⟩,⟨⟨Z503,(R (R Z5198 u36 36) u100 100),Z503,Z503⟩,⟨Z1517,Z6752,Z1517,Z1517⟩,(R u49 Z2610 49),Z3858⟩,⟨⟨(R u79 Z750 79),(R Z5335 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R Z7052 u58 58) u122 122),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,(R u63 Z3037 63),Z4254⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5700,Z1076,Z1076⟩,⟨Z2237,(R Z7380 u116 116),Z2237,Z2237⟩,Z3318⟩,⟨⟨(R u15 Z320 15),Z4896,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z6300,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7760 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3632⟩,⟨⟨(R u76 Z600 76),(R Z5223 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u96 Z1645 96),Z6851,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2706 49),Z3882⟩,⟨⟨Z864,(R (R Z5375 u36 36) u100 100),Z864,Z864⟩,⟨Z2040,(R (R Z7157 u58 58) u122 122),Z2040,Z2040⟩,(R (R Z3119 u116 116) u122 122),Z4312⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4758 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z5780 u36 36) u100 100),Z1107,Z1107⟩,⟨(R u76 Z2287 76),(R Z7481 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3395⟩,⟨⟨(R u24 Z373 24),Z5075,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1409,Z6544,Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R (R Z7802 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3718⟩,⟨⟨(R u15 Z634 15),(R (R Z5275 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6914 u70 70) u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u63 Z2814 63),Z4128⟩,⟨⟨Z949,Z5414,Z949,Z949⟩,⟨Z2108,(R (R Z7187 u58 58) u122 122),Z2108,Z2108⟩,(R u127 Z3166 127),(R Z4392 u90 90)⟩⟩,⟨⟨⟨Z139,Z4794,Z139,Z139⟩,⟨(R u24 Z1185 24),Z5864,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2348,(R (R Z7629 u58 58) u122 122),Z2348,Z2348⟩,Z3493⟩,⟨⟨(R u65 Z449 65),Z5136,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R (R Z6652 u58 58) u122 122),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z7843 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3765⟩,⟨⟨Z703,Z5309,Z703,Z703⟩,⟨Z1817,(R Z6996 u70 70),Z1817,Z1817⟩,(R u24 Z2875 24),Z4190⟩,⟨⟨Z979,Z5492,Z979,Z979⟩,⟨Z2140,(R Z7254 u116 116),Z2140,Z2140⟩,(R u63 Z3237 63),(R (R Z4476 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4636,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5613 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2184,(R (R (R Z7292 u58 58) u118 118) u122 122),Z2184,Z2184⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z4861 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z6112,Z1287,Z1287⟩,⟨(R u102 Z2388 102),(R Z7725 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),Z5203,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1528 96),(R Z6776 u116 116),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u113 Z2635 113),Z3863⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z5340,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2001,Z7101,Z2001,Z2001⟩,(R u127 Z3063 127),Z4268⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5765 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2242,(R Z7390 u118 118),Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u79 Z335 79),Z4902,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z6336,Z1369,Z1369⟩,⟨Z2475,(R (R Z7766 u116 116) u118 118),Z2475,Z2475⟩,Z3639⟩,⟨⟨(R u76 Z607 76),(R Z5234 u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z6875 u116 116),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2739 113),Z3926⟩,⟨⟨Z888,(R (R Z5380 u36 36) u100 100),Z888,Z888⟩,⟨(R u102 Z2059 102),(R Z7164 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3124,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4770 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R Z5784 u36 36) u100 100),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2318,(R (R Z7577 u58 58) u122 122),Z2318,Z2318⟩,Z3418⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z5084,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u96 Z1427 96),Z6576,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2526 113),(R (R Z7811 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3733⟩,⟨⟨(R u79 Z648 79),Z5293,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1755 102),(R (R Z6929 u70 70) u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u127 Z2837 127),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z964,(R Z5423 u90 90),Z964,Z964⟩,⟨Z2115,(R Z7200 u118 118),Z2115,Z2115⟩,(R Z3198 u58 58),(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4798,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1192 24),Z5872,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2354,(R (R Z7651 u58 58) u122 122),Z2354,Z2354⟩,Z3500⟩,⟨⟨Z459,(R (R Z5155 u36 36) u100 100),Z459,Z459⟩,⟨Z1481,(R (R Z6685 u58 58) u122 122),Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R (R (R Z7848 u58 58) u118 118) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3794⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5314,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u102 Z1899 102),(R Z7011 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z4200 u90 90)⟩,⟨⟨(R u24 Z983 24),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2147,Z7267,Z2147,Z2147⟩,(R u63 Z3247 63),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,Z5648,Z1053,Z1053⟩,⟨(R Z2188 u122 122),Z7338,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u127 Z3293 127)⟩,⟨⟨Z268,(R (R Z4867 u36 36) u100 100),Z268,Z268⟩,⟨Z1296,(R (R Z6168 u58 58) u122 122),Z1296,Z1296⟩,⟨(R u102 Z2394 102),(R (R Z7730 u116 116) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3582⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5207,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1535,(R Z6815 u116 116),Z1535,Z1535⟩,Z2665,Z3873⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5350,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2024,Z7118,Z2024,Z2024⟩,Z3091,Z4288⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4714,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1089 24),(R (R Z5770 u36 36) u100 100),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2254,(R (R (R Z7396 u58 58) u116 116) u122 122),Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u79 Z344 79),Z5061,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1389 u95 95),(R (R Z6445 u58 58) u122 122),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2479,(R (R Z7775 u58 58) u122 122),Z2479,Z2479⟩,Z3649⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5248 u36 36) u100 100),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6882 u58 58) u116 116) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2764,Z4024⟩,⟨⟨Z913,Z5400,Z913,Z913⟩,⟨(R u102 Z2072 102),(R (R (R Z7172 u58 58) u118 118) u122 122),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u63 Z3128 63),Z4352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5788 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2328,(R (R Z7596 u58 58) u122 122),Z2328,Z2328⟩,Z3456⟩,⟨⟨(R u1 Z414 1),(R (R Z5092 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1438 96),Z6604,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2530 113),(R (R Z7822 u58 58) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3756⟩,⟨⟨(R u79 Z659 79),Z5297,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R (R Z6944 u70 70) u118 118),Z1783,Z1783⟩,(R u127 Z2850 127),Z4172⟩,⟨⟨Z969,(R (R Z5433 u36 36) u100 100),Z969,Z969⟩,⟨Z2125,(R Z7235 u116 116),Z2125,Z2125⟩,(R Z3203 u58 58),Z4440⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4811,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1201 24),Z5984,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2361,(R (R Z7685 u116 116) u118 118),Z2361,Z2361⟩,Z3521⟩,⟨⟨(R Z481 u12 12),Z5181,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1496 u95 95),(R (R Z6700 u58 58) u122 122),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2548 49),(R (R (R (R Z7852 u58 58) u116 116) u118 118) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3810⟩,⟨⟨(R u15 Z727 15),Z5323,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1952 102),(R (R (R Z7026 u58 58) u70 70) u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u113 Z2953 113),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u24 Z989 24),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2159 u58 58),(R Z7276 u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u127 Z3251 127),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4664,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1071,(R (R Z5669 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2212,(R (R Z7361 u58 58) u122 122),Z2212,Z2212⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z273 u38 38),Z4888,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1305,(R Z6228 u118 118),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7740 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3595⟩,⟨⟨(R u76 Z593 76),Z5216,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1551 u90 90),(R Z6837 u118 118),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R Z2671 u36 36),Z3878⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5360,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,(R (R Z7136 u58 58) u122 122),Z2029,Z2029⟩,(R Z3095 u58 58),Z4300⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4728,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R (R Z5774 u36 36) u100 100),Z1093,Z1093⟩,⟨(R u76 Z2275 76),(R (R Z7460 u58 58) u122 122),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3372⟩,⟨⟨(R u24 Z365 24),Z5071,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1394,(R (R Z6492 u58 58) u122 122),Z1394,Z1394⟩,⟨(R Z2503 u80 80),(R Z7789 u118 118),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3686⟩,⟨⟨(R u15 Z621 15),(R (R Z5270 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6902 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2777 u38 38),Z4042⟩,⟨⟨Z922,Z5410,Z922,Z922⟩,⟨Z2084,Z7183,Z2084,Z2084⟩,(R u127 Z3154 127),Z4368⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4789 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5848,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2343,(R (R Z7622 u58 58) u122 122),Z2343,Z2343⟩,Z3467⟩,⟨⟨(R u65 Z440 65),(R Z5111 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z6632,Z1452,Z1452⟩,⟨(R u113 Z2534 113),Z7833,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3761⟩,⟨⟨Z688,Z5304,Z688,Z688⟩,⟨(R Z1812 u100 100),(R (R (R Z6981 u58 58) u70 70) u122 122),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2860,Z4183⟩,⟨⟨Z974,(R (R Z5469 u36 36) u100 100),Z974,Z974⟩,⟨Z2135,(R Z7245 u116 116),Z2135,Z2135⟩,(R Z3227 u118 118),Z4456⟩⟩,⟨⟨⟨Z194,(R (R Z4828 u36 36) u100 100),Z194,Z194⟩,⟨Z1235,(R (R Z6028 u58 58) u122 122),Z1235,Z1235⟩,⟨Z2377,Z7691,Z2377,Z2377⟩,Z3546⟩,⟨⟨Z492,Z5193,Z492,Z492⟩,⟨Z1506,(R Z6726 u70 70),Z1506,Z1506⟩,Z2594,Z3817⟩,⟨⟨(R u15 Z737 15),(R Z5327 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,Z3018,Z4240⟩,⟨⟨Z1004,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1004,Z1004⟩,⟨Z2167,Z7283,Z2167,Z2167⟩,(R u127 Z3257 127),(R (R Z4572 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4624,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5588 u36 36) u100 100),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2177,(R (R Z7289 u58 58) u122 122),Z2177,Z2177⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z232 65),Z4846,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z6084 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2385 102),(R Z7709 u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3566⟩,⟨⟨(R Z510 u90 90),Z5200,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1518,Z6759,Z1518,Z1518⟩,(R u113 Z2632 113),Z3859⟩,⟨⟨(R u79 Z751 79),(R Z5336 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R (R Z7067 u58 58) u122 122),Z1977,Z1977⟩,(R u127 Z3051 127),Z4256⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4681,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1077 24),Z5703,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2238,(R (R Z7382 u58 58) u122 122),Z2238,Z2238⟩,Z3319⟩,⟨⟨(R u79 Z328 79),Z4898,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,Z6312,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7761 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3633⟩,⟨⟨(R u76 Z601 76),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z6858,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,(R u49 Z2707 49),Z3884⟩,⟨⟨Z875,(R (R Z5376 u36 36) u100 100),Z875,Z875⟩,⟨Z2050,Z7158,Z2050,Z2050⟩,(R Z3120 u122 122),(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4766,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1123 u70 70) u88 88),(R (R Z5781 u36 36) u100 100),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R Z2289 u100 100),(R (R Z7482 u58 58) u122 122),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3397⟩,⟨⟨Z375,Z5076,Z375,Z375⟩,⟨(R (R Z1415 u12 12) u32 32),Z6548,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u49 Z2518 49),(R (R Z7807 u58 58) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3719⟩,⟨⟨(R u79 Z645 79),(R (R Z5276 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6915 u70 70) u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z2815 63),(R Z4136 u90 90)⟩,⟨⟨Z950,Z5415,Z950,Z950⟩,⟨Z2110,Z7195,Z2110,Z2110⟩,Z3175,(R Z4396 u90 90)⟩⟩,⟨⟨⟨Z141,Z4795,Z141,Z141⟩,⟨(R u24 Z1186 24),Z5866,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2349,(R (R (R Z7631 u58 58) u116 116) u122 122),Z2349,Z2349⟩,Z3495⟩,⟨⟨(R u65 Z450 65),(R (R Z5152 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R (R Z6669 u58 58) u122 122),Z1471,Z1471⟩,⟨(R u113 Z2539 113),(R (R Z7845 u58 58) u122 122),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3767⟩,⟨⟨Z704,Z5310,Z704,Z704⟩,⟨Z1871,(R (R Z6998 u70 70) u116 116),Z1871,Z1871⟩,(R u24 Z2878 24),Z4191⟩,⟨⟨Z980,Z5493,Z980,Z980⟩,⟨Z2141,(R Z7255 u118 118),Z2141,Z2141⟩,(R u63 Z3238 63),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4640,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R (R Z5614 u36 36) u100 100),Z1048,Z1048⟩,⟨(R Z2185 u122 122),Z7328,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z4864 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,Z6124,Z1290,Z1290⟩,⟨(R u102 Z2389 102),(R (R Z7726 u58 58) u122 122),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3578⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5204,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 Z1529 96),(R Z6777 u118 118),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2636 113),Z3864⟩,⟨⟨(R u15 Z760 15),(R (R Z5342 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R (R Z7106 u58 58) u122 122),Z2002,Z2002⟩,Z3071,(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4700,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R (R Z5767 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2243,(R (R Z7391 u58 58) u122 122),Z2243,Z2243⟩,Z3324⟩,⟨⟨(R u79 Z340 79),Z5057,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R Z6344 u118 118),Z1375,Z1375⟩,⟨Z2476,(R (R (R Z7767 u58 58) u116 116) u122 122),Z2476,Z2476⟩,Z3641⟩,⟨⟨(R u76 Z611 76),(R (R Z5237 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z6876 u118 118),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2744 113),Z3986⟩,⟨⟨Z889,(R (R Z5381 u36 36) u100 100),Z889,Z889⟩,⟨(R u102 Z2060 102),(R (R Z7166 u58 58) u122 122),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u63 Z3125 63),Z4340⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4774 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5785 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2319,Z7581,Z2319,Z2319⟩,Z3420⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5085,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u76 Z1428 76),Z6580,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2527 113),(R Z7812 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3735⟩,⟨⟨(R u79 Z656 79),Z5294,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1756 102),(R (R Z6930 u70 70) u118 118),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u127 Z2840 127),Z4160⟩,⟨⟨Z965,(R Z5424 u90 90),Z965,Z965⟩,⟨Z2116,Z7218,Z2116,Z2116⟩,(R Z3199 u58 58),(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4799 u90 90),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1194 24),Z5960,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2355,(R (R Z7672 u58 58) u122 122),Z2355,Z2355⟩,Z3505⟩,⟨⟨Z476,(R (R Z5156 u36 36) u100 100),Z476,Z476⟩,⟨Z1482,(R (R Z6688 u58 58) u122 122),Z1482,Z1482⟩,⟨(R u49 Z2544 49),(R (R Z7849 u116 116) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3795⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5315,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u102 Z1906 102),(R Z7017 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z2909 u88 88) u118 118),Z4204⟩,⟨⟨Z986,(R Z5520 u90 90),Z986,Z986⟩,⟨Z2149,(R Z7269 u116 116),Z2149,Z2149⟩,(R u127 Z3248 127),Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,Z5652,Z1057,Z1057⟩,⟨Z2189,(R Z7340 u116 116),Z2189,Z2189⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z270 u38 38),Z4881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1299,Z6188,Z1299,Z1299⟩,⟨Z2397,(R (R (R Z7731 u58 58) u116 116) u122 122),Z2397,Z2397⟩,Z3589⟩,⟨⟨(R u79 Z551 79),(R Z5208 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1540 96),(R (R Z6817 u58 58) u122 122),(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R Z2668 u36 36),Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5351,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,Z7122,Z2025,Z2025⟩,(R Z3092 u58 58),Z4292⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1090 24),(R (R Z5771 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z7397 u58 58) u118 118) u122 122),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3353⟩,⟨⟨(R u79 Z346 79),(R (R Z5063 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1390 u95 95),(R (R Z6447 u58 58) u122 122),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2491,(R (R Z7781 u58 58) u122 122),Z2491,Z2491⟩,Z3661⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5255,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6883 u58 58) u118 118) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2768,Z4028⟩,⟨⟨(R Z914 u90 90),Z5401,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2076,Z7176,Z2076,Z2076⟩,(R u63 Z3136 63),Z4356⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4785 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,Z5833,Z1168,Z1168⟩,⟨Z2338,(R (R Z7604 u58 58) u122 122),Z2338,Z2338⟩,Z3458⟩,⟨⟨(R u1 Z415 1),Z5100,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6608,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u113 Z2531 113),(R Z7824 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3758⟩,⟨⟨(R u79 Z660 79),Z5299,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z6970 u58 58) u70 70) u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2852 127),Z4176⟩,⟨⟨Z970,Z5436,Z970,Z970⟩,⟨Z2131,(R Z7236 u118 118),Z2131,Z2131⟩,Z3213,Z4444⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5992,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2364,(R (R (R Z7686 u58 58) u116 116) u122 122),Z2364,Z2364⟩,Z3524⟩,⟨⟨(R Z483 u12 12),Z5185,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1497 u95 95),(R (R (R Z6708 u58 58) u116 116) u122 122),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2551 49),Z3811⟩,⟨⟨(R u15 Z731 15),Z5324,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1955 102),(R (R Z7029 u70 70) u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2956 113),Z4228⟩,⟨⟨Z990,(R (R (R Z5545 u36 36) u90 90) u100 100),Z990,Z990⟩,⟨Z2163,(R (R Z7277 u58 58) u122 122),Z2163,Z2163⟩,(R u127 Z3253 127),(R (R Z4560 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R (R Z5670 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2214,Z7365,Z2214,Z2214⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z300,Z4891,Z300,Z300⟩,⟨(R Z1310 u58 58),(R (R Z6232 u58 58) u122 122),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7754,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3596⟩,⟨⟨(R u76 Z594 76),Z5218,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6838 u58 58) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2700,Z3879⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5361,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,Z3096,Z4304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1094,(R (R Z5775 u36 36) u100 100),Z1094,Z1094⟩,⟨(R u76 Z2278 76),Z7469,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3375⟩,⟨⟨Z366,Z5072,Z366,Z366⟩,⟨Z1396,(R (R Z6532 u58 58) u122 122),Z1396,Z1396⟩,⟨(R Z2504 u80 80),(R (R Z7790 u58 58) u122 122),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3691⟩,⟨⟨(R u15 Z622 15),(R (R Z5271 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6905 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2778 u38 38),Z4044⟩,⟨⟨Z940,Z5411,Z940,Z940⟩,⟨Z2089,Z7184,Z2089,Z2089⟩,(R u127 Z3162 127),(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4791,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5850,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2344,Z7623,Z2344,Z2344⟩,Z3488⟩,⟨⟨(R u65 Z441 65),(R (R Z5117 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z6636,Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R (R Z7836 u58 58) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3762⟩,⟨⟨Z694,Z5305,Z694,Z694⟩,⟨(R Z1813 u100 100),(R Z6987 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u24 Z2863 24),Z4184⟩,⟨⟨(R u24 Z975 24),(R (R Z5470 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2136,(R (R Z7247 u58 58) u122 122),Z2136,Z2136⟩,(R (R Z3228 u118 118) u122 122),Z4460⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1236,(R Z6032 u70 70),Z1236,Z1236⟩,⟨(R u102 Z2379 102),(R Z7694 u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3547⟩,⟨⟨(R u76 Z496 76),(R Z5194 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1507,(R (R Z6728 u70 70) u116 116),Z1507,Z1507⟩,(R u49 Z2597 49),Z3823⟩,⟨⟨(R u15 Z741 15),(R Z5328 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R (R (R Z7035 u58 58) u70 70) u116 116) u122 122),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,(R u63 Z3024 63),Z4244⟩,⟨⟨Z1010,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1010,Z1010⟩,⟨Z2169,(R Z7284 u116 116),Z2169,Z2169⟩,(R u127 Z3258 127),(R (R Z4576 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4628,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5596,Z1023,Z1023⟩,⟨Z2180,(R (R Z7290 u116 116) u118 118),Z2180,Z2180⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z233 65),Z4847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R (R Z6096 u70 70) u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2386,(R (R Z7717 u58 58) u122 122),Z2386,Z2386⟩,Z3572⟩,⟨⟨Z512,Z5201,Z512,Z512⟩,⟨Z1519,(R Z6761 u116 116),Z1519,Z1519⟩,(R u113 Z2633 113),Z3860⟩,⟨⟨(R u79 Z753 79),(R Z5337 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,(R (R Z7081 u58 58) u122 122),Z1978,Z1978⟩,(R u127 Z3056 127),(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z35,Z4688,Z35,Z35⟩,⟨(R u24 Z1079 24),Z5705,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2240,(R (R Z7387 u58 58) u122 122),Z2240,Z2240⟩,Z3320⟩,⟨⟨(R u79 Z331 79),Z4899,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z6324,Z1364,Z1364⟩,⟨Z2454,(R (R Z7762 u58 58) u122 122),Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u76 Z605 76),(R Z5231 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z6868 u58 58) u122 122),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R u49 Z2719 49),Z3885⟩,⟨⟨Z885,(R (R Z5378 u36 36) u100 100),Z885,Z885⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7162 u58 58) u122 122),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R (R Z3121 u116 116) u122 122),Z4320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4768,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R Z5782 u36 36) u100 100),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2295,(R (R Z7485 u58 58) u122 122),Z2295,Z2295⟩,Z3415⟩,⟨⟨Z386,(R (R Z5078 u36 36) u100 100),Z386,Z386⟩,⟨(R u96 Z1425 96),(R Z6564 u118 118),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2524 49),(R Z7809 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩,⟨⟨(R u79 Z646 79),Z5285,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1736 u36 36),(R Z6923 u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2826 63),Z4140⟩,⟨⟨Z951,Z5417,Z951,Z951⟩,⟨Z2112,Z7197,Z2112,Z2112⟩,Z3177,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4796,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 Z1188 24),Z5869,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2351,(R (R (R Z7632 u58 58) u118 118) u122 122),Z2351,Z2351⟩,Z3496⟩,⟨⟨(R u65 Z452 65),(R (R Z5153 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R (R Z6672 u58 58) u122 122),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R (R Z7846 u116 116) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3769⟩,⟨⟨Z716,Z5311,Z716,Z716⟩,⟨(R Z1894 u38 38),(R Z7004 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2906 u116 116) u118 118),Z4192⟩,⟨⟨(R u24 Z981 24),Z5504,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2143,(R (R Z7256 u58 58) u122 122),Z2143,Z2143⟩,(R u63 Z3240 63),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R (R Z5616 u36 36) u100 100),Z1051,Z1051⟩,⟨(R Z2186 u122 122),(R Z7329 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z244 u70 70),(R (R Z4865 u36 36) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1293,Z6132,Z1293,Z1293⟩,⟨(R u102 Z2391 102),(R Z7727 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3579⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5205,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u96 Z1530 96),(R (R Z6778 u58 58) u122 122),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2652,Z3866⟩,⟨⟨(R u15 Z762 15),Z5348,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,(R Z7115 u116 116),Z2004,Z2004⟩,Z3080,(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R (R Z5768 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2245,(R Z7392 u116 116),Z2245,Z2245⟩,Z3325⟩,⟨⟨(R u79 Z341 79),(R Z5059 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R (R Z6348 u58 58) u122 122),Z1381,Z1381⟩,⟨Z2477,(R (R (R Z7768 u58 58) u118 118) u122 122),Z2477,Z2477⟩,Z3642⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5244,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1659,(R (R Z6877 u58 58) u122 122),Z1659,Z1659⟩,(R u113 Z2745 113),Z3988⟩,⟨⟨(R Z911 u90 90),Z5393,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u102 Z2070 102),(R (R Z7169 u58 58) u122 122),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u63 Z3126 63),Z4344⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4781,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1130 24),(R (R Z5786 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2326,Z7584,Z2326,Z2326⟩,Z3451⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z5086,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u76 Z1430 76),(R Z6596 u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2528 113),(R (R Z7814 u58 58) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3739⟩,⟨⟨(R u79 Z657 79),Z5295,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u100 100),(R Z6941 u70 70),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z2841 127),Z4164⟩,⟨⟨Z966,(R Z5427 u90 90),Z966,Z966⟩,⟨Z2119,Z7221,Z2119,Z2119⟩,(R Z3200 u58 58),Z4424⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4803 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1195 24),Z5964,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2358,(R Z7679 u116 116),Z2358,Z2358⟩,Z3517⟩,⟨⟨Z478,Z5170,Z478,Z478⟩,⟨Z1490,(R Z6696 u118 118),Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R (R (R Z7850 u58 58) u116 116) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3799⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z5317 u36 36) u100 100),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1923,(R (R Z7020 u70 70) u118 118),Z1923,Z1923⟩,(R (R Z2910 u88 88) u116 116),Z4208⟩,⟨⟨(R u24 Z987 24),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2151,Z7273,Z2151,Z2151⟩,(R u127 Z3249 127),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,(R (R Z5665 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2191,(R Z7351 u118 118),Z2191,Z2191⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z271 u38 38),Z4886,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1300,Z6200,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7732 u58 58) u118 118) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3591⟩,⟨⟨(R u79 Z556 79),(R (R Z5212 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1541 96),(R Z6826 u116 116),(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2669,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5353 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R (R Z7127 u58 58) u122 122),Z2027,Z2027⟩,(R Z3093 u58 58),Z4296⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4720,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1091 24),(R (R Z5772 u36 36) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7422 u58 58) u122 122),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3357⟩,⟨⟨Z349,Z5068,Z349,Z349⟩,⟨(R Z1392 u95 95),(R (R Z6448 u58 58) u122 122),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2497,(R (R Z7786 u58 58) u122 122),Z2497,Z2497⟩,Z3663⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5256,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6900 u58 58) u70 70) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2775,Z4032⟩,⟨⟨(R Z915 u90 90),Z5408,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2081 u100 100),Z7180,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3140 63),Z4360⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4786,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,Z5840,Z1171,Z1171⟩,⟨Z2339,(R (R Z7611 u58 58) u122 122),Z2339,Z2339⟩,Z3460⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1440 76),(R Z6624 u118 118),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2532 113),(R (R (R Z7831 u58 58) u116 116) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3759⟩,⟨⟨Z669,Z5301,Z669,Z669⟩,⟨(R Z1789 u36 36),(R (R Z6979 u70 70) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2855,Z4180⟩,⟨⟨(R u24 Z971 24),(R (R Z5444 u36 36) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2133,(R (R Z7237 u58 58) u122 122),Z2133,Z2133⟩,(R (R Z3224 u118 118) u122 122),Z4448⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4819 u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1205 24),Z6008,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2367,(R (R (R Z7687 u58 58) u118 118) u122 122),Z2367,Z2367⟩,Z3536⟩,⟨⟨(R u76 Z486 76),Z5188,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1499 u95 95),(R (R (R Z6712 u58 58) u118 118) u122 122),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2577 113),Z3813⟩,⟨⟨(R u15 Z732 15),Z5325,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1961 102),(R (R (R Z7030 u58 58) u70 70) u122 122),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u113 Z2958 113),Z4232⟩,⟨⟨Z998,(R (R (R Z5547 u36 36) u90 90) u100 100),Z998,Z998⟩,⟨Z2164,Z7278,Z2164,Z2164⟩,(R u127 Z3254 127),(R (R Z4564 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R (R Z5671 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2217,(R Z7374 u116 116),Z2217,Z2217⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u15 Z308 15),Z4892,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1311 u58 58),Z6256,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7758 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3613⟩,⟨⟨(R u76 Z595 76),Z5219,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6843,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2701 49),Z3880⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5362,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2038,(R Z7149 u116 116),Z2038,Z2038⟩,(R Z3097 u58 58),Z4306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4751,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5777 u36 36) u100 100),Z1095,Z1095⟩,⟨(R u76 Z2281 76),(R Z7472 u118 118),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3378⟩,⟨⟨(R u24 Z369 24),Z5073,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1398,Z6536,Z1398,Z1398⟩,⟨(R Z2505 u80 80),(R (R Z7793 u58 58) u122 122),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3697⟩,⟨⟨(R u15 Z630 15),(R (R Z5273 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6910 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2779 u38 38),Z4048⟩,⟨⟨Z941,Z5412,Z941,Z941⟩,⟨Z2095,(R Z7185 u116 116),Z2095,Z2095⟩,(R u127 Z3163 127),(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4792,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5857,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2345,(R Z7624 u116 116),Z2345,Z2345⟩,Z3489⟩,⟨⟨(R u65 Z446 65),Z5125,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R Z6648 u118 118),Z1468,Z1468⟩,⟨(R u113 Z2536 113),(R (R Z7839 u58 58) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3763⟩,⟨⟨Z695,Z5307,Z695,Z695⟩,⟨(R Z1814 u100 100),(R (R Z6989 u70 70) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2871,Z4188⟩,⟨⟨(R u24 Z976 24),(R (R Z5471 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2137,Z7251,Z2137,Z2137⟩,(R (R Z3229 u118 118) u122 122),Z4464⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4836,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,(R Z6064 u70 70),Z1273,Z1273⟩,⟨Z2381,(R (R Z7696 u58 58) u122 122),Z2381,Z2381⟩,Z3551⟩,⟨⟨(R u76 Z498 76),Z5195,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1509,(R (R Z6747 u58 58) u122 122),Z1509,Z1509⟩,(R u49 Z2598 49),Z3830⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R (R (R Z7036 u58 58) u70 70) u118 118) u122 122),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,(R u63 Z3025 63),Z4248⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z5563 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2171,(R Z7285 u118 118),Z2171,Z2171⟩,(R u127 Z3260 127),(R (R Z4580 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,(R (R Z5610 u36 36) u100 100),Z1025,Z1025⟩,⟨(R Z2183 u122 122),(R (R (R Z7291 u58 58) u116 116) u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z4860 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z6100 u58 58) u70 70) u122 122),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2387,(R (R Z7722 u58 58) u122 122),Z2387,Z2387⟩,Z3574⟩,⟨⟨(R u15 Z524 15),Z5202,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1520,Z6766,Z1520,Z1520⟩,(R u113 Z2634 113),Z3861⟩,⟨⟨(R u79 Z755 79),(R Z5339 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,Z7098,Z1989,Z1989⟩,(R u127 Z3061 127),Z4264⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1080 24),(R (R Z5764 u36 36) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2241,(R Z7389 u116 116),Z2241,Z2241⟩,Z3321⟩,⟨⟨(R u79 Z334 79),Z4901,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,Z6332,Z1366,Z1366⟩,⟨Z2465,(R (R Z7765 u58 58) u122 122),Z2465,Z2465⟩,Z3637⟩,⟨⟨(R u76 Z606 76),(R Z5232 u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z6873 u58 58) u122 122),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R u113 Z2738 113),Z3886⟩,⟨⟨Z887,(R (R Z5379 u36 36) u100 100),Z887,Z887⟩,⟨(R u102 Z2058 102),Z7163,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R Z3123 u116 116) u122 122),Z4324⟩⟩,⟨⟨⟨Z88,Z4769,Z88,Z88⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5783 u36 36) u100 100),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2300,(R (R Z7486 u116 116) u118 118),Z2300,Z2300⟩,Z3417⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z5083,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z6568 u58 58) u122 122),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u113 Z2525 113),(R Z7810 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3729⟩,⟨⟨(R u79 Z647 79),Z5292,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),(R Z6927 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z2834 127),Z4144⟩,⟨⟨Z960,(R (R (R Z5421 u36 36) u90 90) u100 100),Z960,Z960⟩,⟨Z2113,(R Z7199 u116 116),Z2113,Z2113⟩,Z3197,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4797,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1189 24),Z5870,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2352,(R (R Z7642 u58 58) u122 122),Z2352,Z2352⟩,Z3498⟩,⟨⟨Z455,(R (R Z5154 u36 36) u100 100),Z455,Z455⟩,⟨Z1479,(R Z6684 u118 118),Z1479,Z1479⟩,⟨Z2541,(R (R (R Z7847 u58 58) u116 116) u122 122),Z2541,Z2541⟩,Z3793⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z5313 u90 90),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R Z1896 u38 38),(R (R (R Z7008 u58 58) u70 70) u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),Z4196⟩,⟨⟨(R u24 Z982 24),Z5506,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2145,(R (R Z7264 u58 58) u122 122),Z2145,Z2145⟩,(R u63 Z3245 63),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,Z5636,Z1052,Z1052⟩,⟨(R Z2187 u122 122),(R (R Z7331 u58 58) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u127 Z3292 127)⟩,⟨⟨Z261,(R (R Z4866 u36 36) u100 100),Z261,Z261⟩,⟨Z1294,(R Z6164 u118 118),Z1294,Z1294⟩,⟨(R u102 Z2392 102),(R (R Z7729 u58 58) u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3581⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5206,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1534,Z6788,Z1534,Z1534⟩,Z2658,Z3868⟩,⟨⟨(R u15 Z767 15),Z5349,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,(R (R Z7117 u58 58) u122 122),Z2009,Z2009⟩,Z3089,Z4284⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1088 24),(R (R Z5769 u36 36) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2248,(R (R Z7395 u116 116) u118 118),Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u79 Z343 79),Z5060,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u95 95),Z6412,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2478,Z7771,Z2478,Z2478⟩,Z3644⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5245,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6881 u116 116) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2755,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R Z912 u90 90),Z5395,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u102 Z2071 102),(R (R (R Z7171 u58 58) u116 116) u122 122),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u63 Z3127 63),Z4348⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4782,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R Z5787 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2327,(R (R Z7587 u58 58) u122 122),Z2327,Z2327⟩,Z3452⟩,⟨⟨Z406,Z5087,Z406,Z406⟩,⟨(R u96 (R u76 Z1437 76) 96),(R (R Z6600 u58 58) u122 122),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u113 Z2529 113),(R (R (R Z7817 u58 58) u118 118) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3741⟩,⟨⟨(R u79 Z658 79),Z5296,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R (R Z6943 u70 70) u116 116),Z1765,Z1765⟩,(R u127 Z2847 127),Z4168⟩,⟨⟨Z967,(R Z5428 u90 90),Z967,Z967⟩,⟨Z2122,(R (R Z7226 u58 58) u122 122),Z2122,Z2122⟩,Z3201,(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4810,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1198 24),Z5972,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2360,(R (R Z7681 u58 58) u122 122),Z2360,Z2360⟩,Z3519⟩,⟨⟨(R Z480 u12 12),Z5176,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1494 u95 95),(R (R Z6697 u58 58) u122 122),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),(R (R (R Z7851 u58 58) u118 118) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3800⟩,⟨⟨(R u15 Z726 15),Z5320,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1951 102),(R Z7023 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z4214 u36 36) u100 100)⟩,⟨⟨(R u24 Z988 24),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2154,(R Z7275 u116 116),Z2154,Z2154⟩,(R u127 Z3250 127),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R (R Z5668 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2193,(R (R Z7352 u58 58) u122 122),Z2193,Z2193⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z272 u38 38),Z4887,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1302,Z6204,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7736,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3593⟩,⟨⟨(R u79 Z557 79),Z5215,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1542 96),(R Z6836 u116 116),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R Z2670 u36 36),Z3876⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5359,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,Z7132,Z2028,Z2028⟩,(R Z3094 u58 58),Z4298⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1092 24),(R (R Z5773 u36 36) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u76 Z2272 76),(R (R Z7433 u58 58) u122 122),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3359⟩,⟨⟨Z353,Z5070,Z353,Z353⟩,⟨(R Z1393 u95 95),Z6476,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2502 u80 80),(R Z7788 u116 116),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3680⟩,⟨⟨Z618,(R (R Z5269 u36 36) u100 100),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6901 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2776 u38 38),Z4036⟩,⟨⟨Z917,Z5409,Z917,Z917⟩,⟨Z2083,Z7181,Z2083,Z2083⟩,(R u127 Z3153 127),Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4787,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5845,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2342,(R (R Z7617 u58 58) u122 122),Z2342,Z2342⟩,Z3465⟩,⟨⟨(R u65 Z437 65),(R Z5110 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z6628 u58 58) u122 122),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R (R (R Z7832 u58 58) u118 118) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3760⟩,⟨⟨Z671,Z5303,Z671,Z671⟩,⟨Z1809,(R (R Z6980 u70 70) u118 118),Z1809,Z1809⟩,Z2859,Z4181⟩,⟨⟨Z973,Z5447,Z973,Z973⟩,⟨Z2134,Z7243,Z2134,Z2134⟩,(R Z3226 u122 122),Z4452⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4823 u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z6024 u118 118),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u102 Z2376 102),Z7688,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3540⟩,⟨⟨(R u76 Z489 76),Z5190,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1500,(R Z6721 u70 70),Z1500,Z1500⟩,(R (R (R Z2593 u116 116) u118 118) u122 122),Z3816⟩,⟨⟨(R u15 Z734 15),Z5326,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z7031 u70 70) u116 116),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R Z2961 u122 122),Z4236⟩,⟨⟨Z999,(R (R (R Z5548 u36 36) u90 90) u100 100),Z999,Z999⟩,⟨Z2166,(R (R Z7282 u58 58) u122 122),Z2166,Z2166⟩,(R u127 Z3255 127),(R (R Z4568 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,Z5691,Z1075,Z1075⟩,⟨Z2236,Z7378,Z2236,Z2236⟩,Z3317⟩,⟨⟨(R u15 Z309 15),Z4895,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u58 58),(R (R Z6292 u58 58) u122 122),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7759,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3620⟩,⟨⟨(R u76 Z599 76),Z5220,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6847 u58 58) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2705 49),Z3881⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5374 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,(R (R Z7151 u58 58) u122 122),Z2039,Z2039⟩,(R (R Z3118 u116 116) u122 122),Z4308⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z5779 u36 36) u100 100),Z1096,Z1096⟩,⟨(R u76 Z2284 76),(R (R Z7478 u58 58) u122 122),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3380⟩,⟨⟨(R u24 Z372 24),(R Z5074 u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1403,Z6540,Z1403,Z1403⟩,⟨(R u49 Z2510 49),(R (R (R Z7796 u58 58) u118 118) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3713⟩,⟨⟨(R u15 Z632 15),(R (R Z5274 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1712,(R Z6912 u70 70),Z1712,Z1712⟩,Z2806,Z4124⟩,⟨⟨Z948,Z5413,Z948,Z948⟩,⟨Z2096,(R Z7186 u118 118),Z2096,Z2096⟩,(R u127 Z3165 127),(R (R (R Z4384 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1183 24),Z5858,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2347,(R (R Z7626 u58 58) u122 122),Z2347,Z2347⟩,Z3491⟩,⟨⟨(R u65 Z447 65),(R (R Z5128 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,(R (R Z6649 u58 58) u122 122),Z1469,Z1469⟩,⟨(R u113 Z2537 113),(R (R (R Z7841 u58 58) u116 116) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3764⟩,⟨⟨Z697,Z5308,Z697,Z697⟩,⟨(R Z1815 u100 100),(R (R (R Z6991 u58 58) u70 70) u122 122),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u24 Z2872 24),Z4189⟩,⟨⟨(R u24 Z977 24),(R (R Z5472 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2138,Z7252,Z2138,Z2138⟩,(R u63 Z3233 63),Z4468⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4839 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,(R Z6068 u70 70),Z1280,Z1280⟩,⟨(R u102 Z2382 102),(R Z7702 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3563⟩,⟨⟨(R u76 Z500 76),Z5196,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1510,Z6748,Z1510,Z1510⟩,(R u49 Z2608 49),Z3854⟩,⟨⟨(R u79 Z748 79),(R Z5332 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z7048,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,(R u63 Z3036 63),Z4252⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z5577 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2173,(R (R Z7286 u58 58) u122 122),Z2173,Z2173⟩,(R u127 (R Z3263 u95 95) 127),(R (R Z4584 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20569 ok20569)
