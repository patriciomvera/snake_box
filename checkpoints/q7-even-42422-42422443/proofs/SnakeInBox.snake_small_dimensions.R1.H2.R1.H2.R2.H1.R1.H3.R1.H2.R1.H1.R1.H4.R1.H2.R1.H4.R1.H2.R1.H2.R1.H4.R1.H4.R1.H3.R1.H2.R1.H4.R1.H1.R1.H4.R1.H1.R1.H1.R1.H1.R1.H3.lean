import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 891820484265033796) (lf 57349)) (node (lf 15100813457) (lf 119856431841296) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 8265042170506912530496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 89620398571544) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 7600959361861928157208) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106505241) (lf 8265123247394833252438) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329235005) (lf 909820588183601160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537345173) (lf 12215148598) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029098) (lf 9150593952646429409308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827459) (lf 1004413776973873164) (lf 827459) (lf 827459)) (node (lf 17249050817) (lf 882782497342423052) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386186389) (lf 1117012567442522202) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259681833026) (lf 837769590141796404) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 129749620555814) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 1324114368627269638) (lf 9298239956233342550032) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 50033618214931) (lf 8855446067257749012544) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 122609640079442) (lf 16712114405) (lf 16712114405))) (node (node (lf 85771370446980) (lf 1008913529116033048) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299827) (lf 9150512885654113337368) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733373595) (lf 12818571352) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 5906038792) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 1116994973108994106) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 138546787024940) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 860285395295158292) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 846758097832951828) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 8264825971336519286800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217785703672605851654) (lf 1135012667535654964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 1004423675128807474) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 882798991359115306) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 1116976278525018136) (lf 3020251149) (lf 3020251149)) (node (lf 16443400341) (lf 8265123239698251857992) (lf 16443400341) (lf 16443400341)) (node (lf 16577781943) (lf 1062970465587028060) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 10939170860) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716380) (lf 108858027065352) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 909835981346619400) (lf 974959) (lf 974959))) (node (node (lf 87971199107220) (lf 1008916278633300040) (lf 87971199107220) (lf 87971199107220)) (node (lf 1135012671898730652) (lf 13422362668) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 990873288258060308) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 945837291111645204) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 1008885487811002384) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 7084387493895012302902) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 122610311200824) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 9002956961756329164850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 102265520676922) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 7600878297068635340824) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332411) (lf 801722100888010760) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 138549404860460) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 134155384815624) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 9002677717688710758412) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 16643981379) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1117010363385823276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974501) (lf 129755190755366) (lf 1974501) (lf 1974501)) (node (lf 3195173) (lf 1062930883168370708) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 7896044212248988041232) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 9298167919530025418806) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 1098981670956818492) (lf 7852679251) (lf 7852679251)) (node (lf 3260753) (lf 1062964968028782648) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3293533) (lf 1062958370959065158) (lf 155655)) (node (lf 1466531) (lf 138548129792016) (lf 1466531) (lf 1466531)) (node (lf 7583948873) (lf 113262583201856) (lf 7583948873) (lf 7583948873)) (node (lf 68727597867061) (lf 1004423676470984774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155085) (lf 878301993096364056) (lf 1155085) (lf 1155085)) (node (lf 11289920815357093109778) (lf 8855337958876459368472) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 66526963769369) (lf 8855446081551400173658) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 1098971775351734280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 95661001654316) (lf 1548349) (lf 1548349)) (node (lf 13060808272824844976194) (lf 105012756414476) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952545) (lf 1098955282677432332) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 1008906378532012084) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 105015306289202) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 846770192461004842) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 85772107743256) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668770955282) (lf 9298239982621621616704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147495) (lf 1062972121699680338) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 89620667007004) (lf 3154239499) (lf 3154239499)) (node (lf 4094107701) (lf 8855446045267516456984) (lf 4094107701) (lf 4094107701)) (node (lf 8191345281055680184474) (lf 105013292728328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 882808885621522440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 1116992771199516716) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 860290892853379092) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 6936741465019331723284) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 85771570872336) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 1135017065582231604) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554371817700) (lf 1098976173398679602) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277117) (lf 9003074050948594499626) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 864774695634239512) (lf 7315365933) (lf 7315365933)) (node (lf 16443285653) (lf 9298276015816687157320) (lf 16443285653) (lf 16443285653)) (node (lf 66528305946681) (lf 1099008064269221996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956877) (lf 105564055535660) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 900805692213329948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 115455096930312) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 111056580591624) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1135017068199903304) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1117002666804314156) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1098983322371915796) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 1098959680723943444) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 819734300642934800) (lf 1269903) (lf 1269903)) (node (lf 5973286981) (lf 8265006136212335362102) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 134148203995192) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 103359999082552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143287027277828) (lf 819744752043212816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974447) (lf 9150404799263056248856) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 891794094777597960) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242387992) (lf 9298059818845317169180) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1827023) (lf 105012756004876) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 765688906225369100) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 1008919577168183374) (lf 51129237069845) (lf 51129237069845)) (node (lf 17248559293) (lf 1117015860944044076) (lf 17248559293) (lf 17248559293)) (node (lf 16712081609) (lf 134155384815654) (lf 16712081609) (lf 16712081609)) (node (lf 3326245) (lf 846770192460890150) (lf 3326245) (lf 3326245))) (node (node (lf 6509830169) (lf 105562780467216) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 105565599039546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 945863686705791044) (lf 8255332403) (lf 8255332403)) (node (lf 3227987) (lf 1062970465587003448) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 160535408967684) (lf 8265105194513416765456) (lf 160535408967684) (lf 160535408967684)) (node (lf 7583948817) (lf 131954281152576) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187077582389300) (lf 122609103208522) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887652990688889487364) (lf 900827138058944536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322978) (lf 117657945423896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 9150666047623862812768) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 97862440861704) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838659591) (lf 1135007172595253302) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311931) (lf 100059182432300) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1062926485121916940) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707745985290935238668) (lf 3162371) (lf 3162371))) (node (node (lf 121508719763613) (lf 1135043456478969976) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026930679425286276) (lf 864793387331960884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722712109) (lf 882803389875388466) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424565) (lf 990885382684344362) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 819738698689380376) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309248211) (lf 123158724870216) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 120959097602136) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 9731956875) (lf 9731956875)) (node (lf 4094074901) (lf 85765396987932) (lf 4094074901) (lf 4094074901)) (node (lf 1810525) (lf 105015306240008) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 103359999082504) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48929945329673) (lf 981890282822516800) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570745373) (lf 981886979388424236) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 1004411578487455764) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 801722101290909716) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 79168327221264) (lf 778267) (lf 778267)) (node (lf 8486466157489772093634) (lf 15033172020) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 107764957872184) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 990889780730855474) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 981868287690702872) (lf 1433647) (lf 1433647)) (node (lf 134154513055892) (lf 131955220676686) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259286072) (lf 765688905285599240) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3422724115) (lf 117658683621420) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 100066027552796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 14965997576) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 134148203937800) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 14362894422) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 14630469676) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 12818251814) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 846758099712180244) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 1008885487811067920) (lf 1564823) (lf 1564823)) (node (lf 13490512069) (lf 119858981978166) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 1004411581171810364) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 107758045659192) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885804043) (lf 900799095143686160) (lf 2885804043) (lf 2885804043)) (node (lf 1581201) (lf 105563317338136) (lf 1581201) (lf 1581201)) (node (lf 999917328870719638) (lf 138554572243056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 1062930883167813640) (lf 16846250203) (lf 16846250203))) (node (node (lf 29138736029715) (lf 123156241842228) (lf 29138736029715) (lf 29138736029715)) (node (lf 94905178124558541550665754) (lf 123155772080156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 1004400582834143244) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034785) (lf 8117333081340843999244) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 981902379597906006) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 1117024664420122824) (lf 882810541734133802) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3162411) (lf 103358120001574) (lf 3162411) (lf 3162411))) (node (node (lf 10805813401) (lf 9150449830861283524624) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 136351925076026) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 122608700555332) (lf 16443662547) (lf 16443662547)) (node (lf 3359063) (lf 8707746011679214305340) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 56628003266567) (lf 8855446040869469945872) (lf 56628003266567) (lf 56628003266567)) (node (lf 7584096273) (lf 8855365002464456196160) (lf 7584096273) (lf 7584096273)) (node (lf 16712114419) (lf 1062972121162809418) (lf 16712114419) (lf 16712114419))) (node (node (lf 702640716170477700) (lf 963859940656201752) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825639475) (lf 136349643374616) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357961242) (lf 122604942254092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 107756703383560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282175639) (lf 963877535123947578) (lf 12282175639) (lf 12282175639)) (node (lf 33539064438813) (lf 426028) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 105013292875796) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1098955282677694476) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 7084234350616960499728) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 12885426228) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623630630956) (lf 1004418177570586674) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506487) (lf 7748479281151949111338) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 963853888912719896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443482323) (lf 8265069196502723313736) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 129757338239064) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 10469343260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 105015977410568) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 891820483057057800) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210772) (lf 1135012670153392192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 12885426220) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 1004418175557320724) (lf 2007269) (lf 2007269)) (node (lf 3260685) (lf 846758097833099284) (lf 3260685) (lf 3260685))) (node (node (lf 778255) (lf 900799095143497744) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 1008919572671742004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 122609640030264) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 9002857882564526833714) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1134990677303001112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200477940) (lf 76971719622664) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10134659219) (lf 123158389325868) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 102265050841116) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 129749620613128) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 666609714423037964) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 15033983072) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 16912449580) (lf 1564847) (lf 1564847)) (node (lf 16711999689) (lf 122608700391462) (lf 16711999689) (lf 16711999689)) (node (lf 3408159) (lf 9002893894868871446548) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627507527822) (lf 8264961079325340647440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 9150512902146787754038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974509) (lf 990895278490615868) (lf 1974509) (lf 1974509)) (node (lf 3342667) (lf 108857557303352) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10403029131) (lf 1008895936393117712) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 8855301930079440338968) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348809) (lf 8855446074954330406990) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727732084845) (lf 93462246801416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931262867980292) (lf 138546787147828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399583387) (lf 8265069172313467502620) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668512) (lf 882810539720867852) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657838145) (lf 6936777489418304241676) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1004418177033715754) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 134148203675686) (lf 3391789) (lf 3391789))) (node (node (lf 10805780625) (lf 8265042144118633463824) (lf 10805780625) (lf 10805780625)) (node (lf 113813078204559) (lf 109964048269376) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 1062957277017636932) (lf 16846315731) (lf 16846315731)) (node (lf 3277145) (lf 1098981670956761148) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3195229) (lf 1062957271447437380) (lf 90117)) (node (lf 15101075617) (lf 123154966773776) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998018190) (lf 8855337980866691924032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 1004418178912763974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 878297595049787416) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578937106450) (lf 7896107267041817853976) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 66526426882073) (lf 9150593984532266614870) (lf 66526426882073) (lf 66526426882073)) (node (lf 68726792364093) (lf 93464394285064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876933) (lf 13087719478) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 945860934504169484) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 76971719983116) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186381) (lf 1135026963804553306) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459205866317692932) (lf 864791188308672564) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040943819) (lf 1062972119015325738) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 801734195918815274) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1324114369164140550) (lf 702645107706527768) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470512453668972421186) (lf 9150593972437638709312) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 1004423677276291154) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771571798148) (lf 1116982327987077144) (lf 85771571798148) (lf 85771571798148)) (node (lf 3557187605) (lf 8265105198911463276568) (lf 3557187605) (lf 3557187605)) (node (lf 138003407855819) (lf 105012755791880) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 120952453529608) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 900819985864507436) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 1004400583371014164) (lf 1990851) (lf 1990851)) (node (lf 3408135) (lf 1098959680723795988) (lf 3408135) (lf 3408135))) (node (node (lf 8117414155484147122316) (lf 8855121781696298680336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 13422362676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 1062954527366152242) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473723) (lf 8707746001783609655338) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 7315234859) (lf 1134990677302935576) (lf 7315234859) (lf 7315234859)) (node (lf 16443482309) (lf 8855446071655795523656) (lf 16443482309) (lf 16443482309)) (node (lf 16577650871) (lf 1062972122370768988) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 4496719916) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 819740897712701468) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567320846489067548) (lf 122608834625544) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 974943) (lf 108857557303304) (lf 974943) (lf 974943))) (node (node (lf 10268885140) (lf 1008916280780783688) (lf 10268885140) (lf 10268885140)) (node (lf 1135012671898730652) (lf 963880277192015916) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892455) (lf 1004423673115541524) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 81369766494228) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 1080943082922672144) (lf 1564833) (lf 1564833)) (node (lf 5973286983) (lf 7379562420672666271798) (lf 5973286983) (lf 5973286983)) (node (lf 16040943823) (lf 129749620613176) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 1098976173398622258) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 7896026202248525037592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 131956025983066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 81367618715656) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 8265006121918684200988) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 860268902083624972) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 76969572352012) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 1008926169741606956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16711983305) (lf 129749620613158) (lf 16711983305) (lf 16711983305)) (node (lf 3227941) (lf 1098959680724205588) (lf 3227941) (lf 3227941))) (node (node (lf 6509830173) (lf 8264979093723850162192) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 9150666024534118629430) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 1099000917242314812) (lf 7852679219) (lf 7852679219)) (node (lf 3342673) (lf 120952453791800) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 1098987168514900038) (lf 548871)) (node (lf 160532187676676) (lf 8265069165716397735952) (lf 160532187676676) (lf 160532187676676)) (node (lf 5302198289) (lf 117660629778496) (lf 5302198289) (lf 5302198289)) (node (lf 66528306044981) (lf 1098987168514957382) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15944059559941) (lf 837759151089598488) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 9150485864056349065240) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426767385) (lf 9150593986731289870426) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852565098911132447113276) (lf 97860293378056) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910023) (lf 1080963977066709046) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026805) (lf 819750793317302316) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 990868890211549196) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 846753701665669132) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638229) (lf 1135030262339436640) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 1080963973643681844) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 122607492333618) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 882798990016839722) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616842) (lf 8264843990133075312664) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698602707) (lf 113263120072776) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239495) (lf 89620667072540) (lf 3154239495) (lf 3154239495)) (node (lf 3825639445) (lf 9150593950447406153752) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029675162) (lf 81370235961352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 891816085010481160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48929945346069) (lf 13087801408) (lf 48929945346069) (lf 48929945346069)) (node (lf 33538661785629) (lf 864793387331960876) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852630117) (lf 882810540257738772) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 765693306419363860) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 8043483056850111528976) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 13825065012) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554573168868) (lf 1099000916571226162) (lf 138554573168868) (lf 138554573168868)) (node (lf 3350935) (lf 846774590507515954) (lf 3350935) (lf 3350935)))) (node (node (node (lf 107762072780933) (lf 3473789) (lf 107762072780933) (lf 107762072780933)) (node (lf 7315234829) (lf 900803493190074392) (lf 7315234829) (lf 7315234829)) (node (lf 134155184259268) (lf 117661569302606) (lf 134155184259268) (lf 134155184259268)) (node (lf 13872528070710259515448) (lf 1099008059235991647) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805715085) (lf 109962102112300) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 10469408796) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853149) (lf 122609640030216) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 1062960569982205960) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1135017065582231596) (lf 532543) (lf 532543)) (node (lf 1958119) (lf 1098959680724262932) (lf 1958119) (lf 1958119)) (node (lf 3490073) (lf 7231970434992514236436) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 864770297587728400) (lf 1564827) (lf 1564827)) (node (lf 4899512329) (lf 8855301946572114755638) (lf 4899512329) (lf 4899512329)) (node (lf 16040714415) (lf 134155384815672) (lf 16040714415) (lf 16040714415)) (node (lf 3227975) (lf 990895278289027128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 837759150552727568) (lf 1138699) (lf 1138699)) (node (lf 12953444497) (lf 102264782405656) (lf 12953444497) (lf 12953444497)) (node (lf 135804116164759) (lf 136354475212896) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 909808493555515400) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 102265520603188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 113260167282716) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 860280996711710732) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 6936741460621285212172) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 1008919579315667022) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559265) (lf 1135030259721961516) (lf 17248559265) (lf 17248559265)) (node (lf 2040049) (lf 860285396771553322) (lf 2040049) (lf 2040049)) (node (lf 3162407) (lf 1062942977795899430) (lf 3162407) (lf 3162407))) (node (node (lf 4362346513) (lf 7600923328666862616592) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 9298023806540972556346) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 1098999263142838328) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 1315106070263595012) (lf 8855401004873196158992) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 7584096329) (lf 136352327729216) (lf 7584096329) (lf 7584096329)) (node (lf 13724918087124272316468) (lf 990902975072010314) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887652997285959254020) (lf 10939990040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089971177395601554) (lf 119856968712216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 9298240000213807661152) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067180253) (lf 1062947375842476040) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838921751) (lf 864793393975787578) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504365) (lf 102258474123308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876131) (lf 1062972117002059788) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 945832893468000268) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 684626311150501904) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 963872580610506804) (lf 1630279) (lf 1630279)) (node (lf 62129722662957) (lf 1004410480989077554) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359031) (lf 1062942977796014122) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 129204361715851) (lf 864774695634173976) (lf 129204361715851) (lf 129204361715851)) (node (lf 14698569875) (lf 131954818023496) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 122610311200856) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 7852236853) (lf 837755296490553372) (lf 7852236853) (lf 7852236853)) (node (lf 68725987057755) (lf 122607492284424) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872510601273245884) (lf 990895278289027080) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 48932092846101) (lf 1008911880586788928) (lf 48932092846101) (lf 48932092846101)) (node (lf 95509714816837451367415836) (lf 1008908577555300396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 958565) (lf 909808494965243924) (lf 958565) (lf 958565)) (node (lf 3178765) (lf 6936777493816350752788) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 819734300642869264) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 16107044916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 122608700391480) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 1062947375842525234) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 1008889885857579032) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269451923604) (lf 136353267253326) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710125068344) (lf 76969572139016) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5570207763) (lf 117660831105068) (lf 5570207763) (lf 5570207763)) (node (lf 135252682399894) (lf 8855256896282189807644) (lf 135252682399894) (lf 135252682399894)) (node (lf 139103322218653) (lf 120952655151112) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 1098999263142838280) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 14631067738) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 15033172012) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 14965735462) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 8707709960891962720276) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 1080943082922737680) (lf 1826967) (lf 1826967)) (node (lf 13490503876) (lf 123157516910646) (lf 13490503876) (lf 13490503876)) (node (lf 16175194349) (lf 1004413780195098684) (lf 16175194349) (lf 16175194349)) (node (lf 3195211) (lf 990899676335603768) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5033287691) (lf 10939924496) (lf 5033287691) (lf 5033287691)) (node (lf 1974465) (lf 7600923333064909127704) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951382) (lf 138555109113976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 1098959680723648520) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 123158389325876) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 131951865233436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 105012756152332) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034753) (lf 8707628891700623392780) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 1008923975214694486) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 7600959373956556062766) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 882798991828877354) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 107756703383590) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 109960827043856) (lf 10805813393) (lf 10805813393)) (node (lf 5302214727) (lf 138550948364346) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 990899682979577924) (lf 16443662515) (lf 16443662515)) (node (lf 3424599) (lf 9002893916859104002108) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 56628540137479) (lf 9150593946049359642640) (lf 56628540137479) (lf 56628540137479)) (node (lf 1513271053890732104) (lf 9150512907644345892928) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16980549875) (lf 1098989367538212938) (lf 16980549875) (lf 16980549875))) (node (node (lf 702640716170477700) (lf 963877532842246168) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864371) (lf 138548666662936) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 105012756471820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 108856349229064) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429659287) (lf 1008908582051905594) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 117653515960364) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 122605478920212) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8707854071681992327180) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 7379382255796850196496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 1008911876090232884) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144620) (lf 105015306551346) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211577) (lf 846770194340085802) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 1053944578863022218) (lf 981868287690637336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787605) (lf 8855365006862502707272) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 134153237332056) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 981870486713892892) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067610) (lf 107764957872136) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056863) (lf 107758045659144) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210760) (lf 13423108168) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139101174472861) (lf 981890277923356716) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876165) (lf 105013293285396) (lf 1876165) (lf 1876165)) (node (lf 3293453) (lf 882786895388934164) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 9664036880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 1008926169741606964) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 12818513976) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 9002893911361545863218) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 7084369463003828371480) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254355) (lf 131955757547606) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 990868890009567240) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 131952334995500) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 8264979100320919928860) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 134148203733000) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 6936642381429482881036) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 16107462768) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1008919572671741996) (lf 1581121) (lf 1581121)) (node (lf 2040039) (lf 12818513958) (lf 2040039) (lf 2040039)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 8855256889685120040976) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 8265105215404137693238) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105585) (lf 1004423675799896124) (lf 2105585) (lf 2105585)) (node (lf 3178833) (lf 1062958370958917688) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11476770955) (lf 1080953530431176720) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9150449835259330035736) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 9150593980134220103758) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926889558125) (lf 846770192460890120) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836931263069331460) (lf 837769597188259894) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393259) (lf 8855401011470265925660) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 882782499154460684) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 801717705391882252) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 1135024766928781398) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 105014769680426) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 990895278289027110) (lf 3457325) (lf 3457325))) (node (node (lf 12953329817) (lf 8855337954478412857360) (lf 12953329817) (lf 12953329817)) (node (lf 131405532717199) (lf 7600959383852160712768) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 1062957271447494724) (lf 16846315699) (lf 16846315699)) (node (lf 3391835) (lf 8707854098070271393852) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 1098986069003272260) (lf 155653)) (node (lf 8265006124671490523280) (lf 131951059927056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8781650092016033906830) (lf 9150485886046581620800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415221) (lf 108858027212870) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624500363) (lf 107212584681496) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227335731) (lf 8043681219631762702360) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 66526963769417) (lf 9298167937122211463254) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792889672658419772) (lf 990885382684229640) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312389) (lf 981884785264377910) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 9150666010240467468316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 945832893937762316) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 990868890009927692) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 1080987066810892384) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940559313576148996) (lf 900819985864507444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 1098971775352168490) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 6936777505910978658346) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 7084252369413516525592) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 9298167925027583557696) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1135043461982863588) (lf 1062964973599031378) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1116999920173121560) (lf 3154255887) (lf 3154255887)) (node (lf 7852171315) (lf 9150548914451132366872) (lf 7852171315) (lf 7852171315)) (node (lf 120410684874907) (lf 76972189384712) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 129749620293640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429905047) (lf 1135009371618508858) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 12214255660) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 105013293023252) (lf 1990819) (lf 1990819)) (node (lf 3457287) (lf 6567806583544469602324) (lf 3457287) (lf 3457287))) (node (node (lf 8117414157133615890572) (lf 9150269686876188377104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 1008916274136809524) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957302051044) (lf 1062972119552196658) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506491) (lf 1062942977796276266) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 95667712540696) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832672917) (lf 9150593976835685220424) (lf 14832672917) (lf 14832672917)) (node (lf 9150697582724241866934) (lf 1098999263142862940) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 100066497314860) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 837755296490618908) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 111057050353672) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 1062958370958917640) (lf 909407) (lf 909407))) (node (node (lf 10738671766) (lf 1117002669690388552) (lf 10738671766) (lf 10738671766)) (node (lf 138551150198940) (lf 1008916274136809516) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927719) (lf 1062954525352886292) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 990873288056438804) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 1116971880478507024) (lf 1826977) (lf 1826977)) (node (lf 4899528713) (lf 105565330604086) (lf 4899528713) (lf 4899528713)) (node (lf 16040943791) (lf 129757338239032) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 9003074055346641010738) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143286557491204) (lf 89619861700624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581231) (lf 8264961083723387158552) (lf 1581231) (lf 1581231)) (node (lf 103367511432038389123694614) (lf 136354072559706) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599027) (lf 846758097832804360) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 9298023790048298139676) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 666609717040283660) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 846753699786440716) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 1135026961187029036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2040037) (lf 134153237332006) (lf 2040037) (lf 2040037)) (node (lf 3260709) (lf 9003074038853966594068) (lf 3260709) (lf 3260709))) (node (node (lf 2214797329) (lf 9150422809263519252496) (lf 2214797329) (lf 2214797329)) (node (lf 129207314768011) (lf 9298239977124063477814) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 909834889686761540) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 129749620555832) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 1062970465587003480) (lf 155659)) (node (lf 160535408967724) (lf 8855364976076177129488) (lf 160535408967724) (lf 160535408967724)) (node (lf 7584096335) (lf 119859653066816) (lf 7584096335) (lf 7584096335)) (node (lf 68727329300533) (lf 1099000917913403462) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 24740957921293) (lf 878304192119652376) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 9298059816646293913624) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691792317210438467608) (lf 9298167939321234718810) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792886373586534460) (lf 846774590507466760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 1116992774085738550) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 900815587817930796) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1004423672578670604) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 8707709956493916209164) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 1135030264486920288) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 1116992771199516724) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 860290894866645042) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 891806189405798442) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380184383498) (lf 9297861658262689251352) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16309215443) (lf 117661166649416) (lf 16309215443) (lf 16309215443)) (node (lf 8121147447) (lf 1098993765584724050) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 819744752848519196) (lf 5301723143) (lf 5301723143)) (node (lf 7852204085) (lf 9298167903037351002136) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029609626) (lf 122605478772744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 909830483788398600) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338296188949) (lf 927847087293972544) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570810925) (lf 900822184887795756) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 8707628896098669903892) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 8264843985735028801552) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 14362001460) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 105015977410616) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 882803388063350834) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 10200973336) (lf 59927477723149) (lf 59927477723149)) (node (lf 120960373522580) (lf 119860592590926) (lf 120960373522580) (lf 120960373522580)) (node (lf 113643749955258445950812216) (lf 1099008066416705644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662170764) (lf 109964249595948) (lf 87970662170764) (lf 87970662170764)) (node (lf 104465887019158) (lf 1008892084880834588) (lf 104465887019158) (lf 104465887019158)) (node (lf 139103053766813) (lf 12818513928) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1098989367538040840) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 13826023502) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 13825065004) (lf 516155) (lf 516155)) (node (lf 2023655) (lf 1099000914557960212) (lf 2023655) (lf 2023655)) (node (lf 3375389) (lf 7305757411287486660628) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 900799095143563280) (lf 1826971) (lf 1826971)) (node (lf 48933166948361) (lf 9150449851752004452406) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855513644349823500462) (lf 882810542942093372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 1062952873400696888) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885787659) (lf 864780748316999696) (lf 2885787659) (lf 2885787659)) (node (lf 16174817455) (lf 8264979098121896673304) (lf 16174817455) (lf 16174817455)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 81369766199304) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 1335348) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 117658213859356) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321753) (lf 1004396184787566604) (lf 6510321753) (lf 6510321753)) (node (lf 8658067521) (lf 7231889365801174908940) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 1080977171206242382) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 1135002771930906670) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1974473) (lf 105014769418282) (lf 1974473) (lf 1974473)) (node (lf 3211559) (lf 97860293378086) (lf 3211559) (lf 3211559))) (node (node (lf 6509830161) (lf 8265006115321614434320) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 109963645616186) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 1004418178778546244) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 1099008059235991608) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 8265123208911926280208) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510157841) (lf 138551351017536) (lf 6510157841) (lf 6510157841)) (node (lf 13724936101522781798452) (lf 1004423676739420234) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720907) (lf 13087473688) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376418857106) (lf 123155503644696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 9298276037806919712880) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 1098976173398310920) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893331) (lf 900822190994817082) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 105557411659820) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1098983321835044876) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 990868890010189836) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 684626311687372816) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 1135009369000722484) (lf 56630151028807) (lf 56630151028807)) (node (lf 68727060930605) (lf 1004413779524010034) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408183) (lf 1098971775351849002) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 837765199679471754) (lf 900803493190008856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 136352864600136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 129755190755416) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 13087506460) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299797) (lf 864776894657429532) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 12818251784) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 1062952873400696840) (lf 1056891) (lf 1056891))) (node (node (lf 48930482233353) (lf 1080971125838446656) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115557187741) (lf 1135009369000722476) (lf 106115557187741) (lf 106115557187741)) (node (lf 827461) (lf 1004413777510744084) (lf 827461) (lf 827461)) (node (lf 3195149) (lf 801722103438393364) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 837748699420786704) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 16643981364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 122608834625592) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 1098976173398360114) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 1080947480969248792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134155184144532) (lf 138552290541646) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712130805) (lf 846753699786227720) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570256915) (lf 119857706909740) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558581) (lf 7084387479601361141788) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 122610311200776) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 1099008059235991560) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 14631329882) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 16107044908) (lf 1564859) (lf 1564859)) (node (lf 16712081639) (lf 105015977410598) (lf 16712081639) (lf 16712081639)) (node (lf 3522845) (lf 9002857866071852417044) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 7084369458605781860368) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 131953610063926) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 1004418178241675324) (lf 1974511) (lf 1974511)) (node (lf 3244363) (lf 1062957271447273528) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033517067) (lf 13087408144) (lf 5033517067) (lf 5033517067)) (node (lf 1974417) (lf 7896071238244798824472) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 8265105228598277226574) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 134148203528200) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 131952334995508) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 136349911810076) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 122604942196748) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 9002776796880513089548) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 1008923977362178134) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 113261375242286) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 909820589593149482) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 5906038822) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 7600959357463881646096) (lf 12953329821) (lf 12953329821)) (node (lf 5302214671) (lf 8265069188806141919290) (lf 5302214671) (lf 5302214671)) (node (lf 16577880275) (lf 990899676537126980) (lf 16577880275) (lf 16577880275)) (node (lf 3490135) (lf 891816086218522684) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1324087980348203014) (lf 9298167898639304491024) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1513262256589701136) (lf 8265105220901695832128) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 139104933028069) (lf 1099000918181838922) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79174300680324) (lf 981891931351760920) (lf 79174300680324) (lf 79174300680324)) (node (lf 4094074931) (lf 8265069170114444247064) (lf 4094074931) (lf 4094074931)) (node (lf 121510733439179) (lf 107764958093380) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 111055640920072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 123151745187884) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 860280997248581652) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 9003074034455920082956) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 83572547584016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883271) (lf 1080969471201902644) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788191944845590572) (lf 122607492595762) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359035) (lf 8117414162626811232298) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1008889885857513496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 8265105225299742343240) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 134148203995224) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 1116982328255512604) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 1008892084880769052) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567305453124927516) (lf 107758515421192) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007735) (lf 1062957271447273480) (lf 1007735) (lf 1007735))) (node (node (lf 87971199107220) (lf 13423370312) (lf 87971199107220) (lf 87971199107220)) (node (lf 105565801365660) (lf 1008911876090232876) (lf 105565801365660) (lf 105565801365660)) (node (lf 16443613413) (lf 81370236518420) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 891794094777892884) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 927820693310373904) (lf 1319067) (lf 1319067)) (node (lf 4899528773) (lf 1080987063388209204) (lf 4899528773) (lf 4899528773)) (node (lf 16175194343) (lf 6376063032) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 9002902918560800620594) (lf 3195205) (lf 3195205)))) (node (node (node (lf 108861718642823) (lf 3539327) (lf 108861718642823) (lf 108861718642823)) (node (lf 16040452267) (lf 7379517368183718068248) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587159) (lf 136353804124246) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 1062926485121237000) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 136350381572140) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 9297996768450533867548) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 134153237331976) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 666609716570521612) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 16107724912) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 1080977167783411756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892553) (lf 120959097602086) (lf 1892553) (lf 1892553)) (node (lf 3522847) (lf 9002920916466635718676) (lf 3522847) (lf 3522847))) (node (node (lf 2214830105) (lf 9150404794865009737744) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 8855446061760190873654) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 1062972120223285308) (lf 1990771) (lf 1990771)) (node (lf 3211601) (lf 111056580591672) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13624254603) (lf 1116982327450206224) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 9298023787849274884120) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348761) (lf 9298167932724164952142) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 882798990016725000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876947) (lf 864791194952532022) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 8855419025868775440412) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 891817738975625228) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 9002812825677532119052) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736230924) (lf 1008926174237950042) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 122606955724842) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 1062952873400696870) (lf 3359023) (lf 3359023))) (node (node (lf 15100813465) (lf 113259361976336) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998051014) (lf 7896107289032050409536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 1098986074036666436) (lf 16309182643) (lf 16309182643)) (node (lf 3440987) (lf 9003002003250161090620) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 9003074065242245660740) (lf 90119)) (node (lf 1400995) (lf 136349106503696) (lf 1400995) (lf 1400995)) (node (lf 6510207049) (lf 9298059838636526469184) (lf 6510207049) (lf 6510207049)) (node (lf 68727597867109) (lf 122608834773062) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158069854226) (lf 8265042148516679974936) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332287234073) (lf 9298239994716249522262) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658288700) (lf 1062942977795899400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 702645114753925252) (lf 1008906383028650038) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 9298239962830412316700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1004418175020449804) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 1062926485121597452) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730843) (lf 1117015863829921888) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940559313576148996) (lf 12214255668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 1099000916034355242) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 9002812842170206535722) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 7379400274593406222360) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 9150666030031676768320) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 1062964968028889170) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 1134996726496591896) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 8265123213309972791320) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 81368088477704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 134148203675656) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7896026202252887867526) (lf 900825489529700416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311917) (lf 1008906378532012076) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 122605479067668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 765693304271880212) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 6862891436130552741904) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 1080973869248479284) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554573168874) (lf 1098983324385181746) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522875) (lf 8707854088174666743850) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 4094009357) (lf 819738698689445912) (lf 4094009357) (lf 4094009357)) (node (lf 16443482261) (lf 9298167929425630068808) (lf 16443482261) (lf 16443482261)) (node (lf 2039929) (lf 1099000919389798492) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 102265520603180) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 864776894657495068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 115461539381256) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 1098987168514752520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10738671764) (lf 1117002671837872200) (lf 10738671764) (lf 10738671764)) (node (lf 138551351550108) (lf 1080973869248479276) (lf 138551351550108) (lf 138551351550108)) (node (lf 7986798631) (lf 1062972117538930708) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 1062930883168108564) (lf 3375385) (lf 3375385))) (node (node (lf 1269911) (lf 95667175669776) (lf 1269911) (lf 1269911)) (node (lf 48933166964745) (lf 7600923349557583544374) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 134153237332024) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 882808885621522488) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205143287027277830) (lf 89619861766160) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433745) (lf 8855256894083166552088) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 138553095848026) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 882786895388639240) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 109961632350236) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1004384090159480844) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 76971719835660) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 963883583041880142) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559201) (lf 1080987063388209196) (lf 12953559201) (lf 12953559201)) (node (lf 1876169) (lf 134148203995174) (lf 1876169) (lf 1876169)) (node (lf 3309861) (lf 93462246801446) (lf 3309861) (lf 3309861))) (node (node (lf 4362346521) (lf 7379562399781945344016) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 7379562422871689527354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 909834883244310596) (lf 8255332435) (lf 8255332435)) (node (lf 3195219) (lf 134148203937848) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490145) (lf 1099008059235991640) (lf 9518817189505810874372)) (node (lf 160535408902148) (lf 9150512881256066826256) (lf 160535408902148) (lf 160535408902148)) (node (lf 6510206993) (lf 123158187999296) (lf 6510206993) (lf 6510206993)) (node (lf 13724936103172250681444) (lf 111063492919370) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 80999653353768227677749252) (lf 864780748853870616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 113259898847256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 9298239996915272777818) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 909824986230177800) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 1008901980485435436) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1062954524816015372) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 9002857861673805905932) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506840682637) (lf 1135039058432458864) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543813) (lf 1135007169977434164) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 93464394399786) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 102816082649227) (lf 83566373732376) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134419) (lf 119860189937736) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1099000918718709842) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 9150666008041444212760) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 12818104328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 945859281344233480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 927848738507571264) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 12482723884) (lf 68723570810909) (lf 68723570810909)) (node (lf 893029) (lf 1004410478975811604) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 9002776801278559600660) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 9297861653864642740240) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 14630469684) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 122608163455032) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 97862440910898) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 963853888912785432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134155184259220) (lf 123159127523406) (lf 134155184259220) (lf 134155184259220)) (node (lf 13872496543863466033208) (lf 666609712007053320) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1204243) (lf 1335340) (lf 1204243) (lf 1204243)) (node (lf 135252682399922) (lf 1134992876326256668) (lf 135252682399922) (lf 135252682399922)) (node (lf 16980386013) (lf 6376062984) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 129749620555784) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 14362632278) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 14362001452) (lf 516151) (lf 516151)) (node (lf 1892551) (lf 105015306240038) (lf 1892551) (lf 1892551)) (node (lf 3391773) (lf 7453331363877431509012) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 9664102416) (lf 1237135) (lf 1237135)) (node (lf 5973286921) (lf 9150485880549023481910) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 882808887433527356) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 1098981670956531768) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 878307490117713936) (lf 5033271307) (lf 5033271307)) (node (lf 16174669969) (lf 7379562404179991855128) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951430) (lf 136355548954736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 990873288056143880) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 117660831105076) (lf 15944596496403) (lf 15944596496403)) (node (lf 94902964506261946789871642) (lf 119857237147676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095537184) (lf 860285394758287372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 765688908372852748) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 1117005970372755534) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 2040009) (lf 122606955462698) (lf 2040009) (lf 2040009)) (node (lf 3326247) (lf 1098976173398310950) (lf 3326247) (lf 3326247))) (node (node (lf 6510092321) (lf 8855301925681393827856) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 123157785346106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 107758515585092) (lf 16846332147) (lf 16846332147)) (node (lf 3342675) (lf 8117450201319434911804) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 9298140877041540218896) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583899665) (lf 8265069192104676802624) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028083) (lf 1062960569982378058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 927848735823216664) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 131951596797976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 14965792776) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 103358120001544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893319) (lf 12483584058) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860085) (lf 109955995041836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 1098955282677751820) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1062926485121859596) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730837) (lf 6715299469142098378768) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687899719) (lf 900825483422728244) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788193594314408036) (lf 945860937054306354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 7231970447087142141994) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 10200907800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832787653) (lf 138551887888456) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 129749620613208) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 981874339434151964) (lf 13892722831) (lf 13892722831)) (node (lf 7852171285) (lf 900805692213264412) (lf 7852171285) (lf 7852171285)) (node (lf 68725718605853) (lf 14965735432) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 1098981670956531720) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846089) (lf 1116998271643877440) (lf 48932092846089) (lf 48932092846089)) (node (lf 139101174472891) (lf 900825483422728236) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941733) (lf 945837291984273428) (lf 1941733) (lf 1941733)) (node (lf 3244301) (lf 9002812830075578630164) (lf 3244301) (lf 3244301))) (node (node (lf 516111) (lf 864770297587662864) (lf 516111) (lf 516111)) (node (lf 8486466154191170060422) (lf 16912449588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 115461539381304) (lf 7449927727) (lf 7449927727)) (node (lf 3522881) (lf 8117414167024857743410) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79187223900077411688054791) (lf 3441023) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11142328850567594852366) (lf 1116976278525083672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 882782497342062600) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570453523) (lf 123156241842220) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 7379535384781250838556) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520860) (lf 129755190755336) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 6272559594774731063308) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 15033720928) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 16643981356) (lf 1564855) (lf 1564855)) (node (lf 1974503) (lf 107764957872166) (lf 1974503) (lf 1974503)) (node (lf 3359007) (lf 882786896731209748) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 7896026197850478526480) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 8265069186607118663734) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952557) (lf 105015977639996) (lf 17248952557) (lf 17248952557)) (node (lf 3260747) (lf 1098986069003108408) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597722763) (lf 927831143100301328) (lf 9597722763) (lf 9597722763)) (node (lf 16174817425) (lf 8265006119719660945432) (lf 16174817425) (lf 16174817425)) (node (lf 9076798001593970114710) (lf 8265123242996786741326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 801734195516096520) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 138549404860468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 138548935098396) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 1004406080392364044) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 801717703244398604) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 1117010366271782998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 119858445107246) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1004413778987139114) (lf 7315742763) (lf 7315742763)) (node (lf 3375405) (lf 129749620293670) (lf 3375405) (lf 3375405))) (node (node (lf 15100813469) (lf 8043681215233716191248) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 9298167921729048674362) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243)) (node (lf 3211609) (lf 1062952873400926268) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 1324114369164197927) (lf 9150666003643397701648) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 115461539430482) (lf 16980582645) (lf 16980582645))) (node (node (lf 85771571798154) (lf 1008895936929988632) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538661834773) (lf 8855364980474223640600) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139083) (lf 122609103093823) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653501) (lf 115454224302088) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 131948911951916) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 1004396185324437524) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 81367618863124) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 7600743184681767469072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98530627489893313900199942) (lf 1116998268757737524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 990896933328093234) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 8707709972986590625834) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 4094009387) (lf 1080947480969183256) (lf 4094009387) (lf 4094009387)) (node (lf 14161584277) (lf 9150548940839411433544) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 134155384815704) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508519) (lf 1134992876326191132) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839492374438441861148) (lf 122608700391432) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007727) (lf 1098986069003108360) (lf 1007727) (lf 1007727))) (node (node (lf 87971199107220) (lf 963880284506996808) (lf 87971199107220) (lf 87971199107220)) (node (lf 138551351550138) (lf 1135012667535654956) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906676933) (lf 122605479329812) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 909808493555810324) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 963849490866208784) (lf 1319063) (lf 1319063)) (node (lf 48933166964805) (lf 1135030259721961524) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194319) (lf 14965997624) (lf 16175194319) (lf 16175194319)) (node (lf 3227973) (lf 9002920932959310135346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 10939293740) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452239) (lf 100065759117336) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151174) (lf 138552827412566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615675) (lf 765693303332175880) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 136352529055788) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 7379562406379015110684) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 134148203995144) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8707529812508821061644) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 16644333688) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 1008923970718318636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081637) (lf 122610311200806) (lf 16712081637) (lf 16712081637)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 102264245534736) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 9150593966940080570422) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 1098983325056270396) (lf 8255348851) (lf 8255348851)) (node (lf 3244369) (lf 990907372917112888) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 32439150206995) (lf 109961363914776) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526426882121) (lf 9150666037728258162766) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366077) (lf 891806189405683720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312403) (lf 900819991971561526) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 8855446047466539712540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 909832137485139980) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 846753699786588172) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 1080983768276009050) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1004423674591936554) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 1098981670956531750) (lf 3408175) (lf 3408175))) (node (node (lf 12953329809) (lf 117657408552976) (lf 12953329809) (lf 12953329809)) (node (lf 999912930287337614) (lf 8043681241621995257920) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 1098986069003329604) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490139) (lf 9003074060844199149628) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p26584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13345e6426386b2098a202c4e9080908d610382348473081c11c4237840e08da1c8c3770721129e27284a687df0dec1f743e986f60fa21f3c37b07cd29a61048a6887ff13a41ff43fd89d20ff2201c4e908050b3e1ab82ce85a70d5c169430786aa0c1a180c35506010bfe1aa82fe8477081c11d428f84120a3a149c209052510d61be8434876f0de41db447789ce11da23ac4e708e911ce2738472859b0d5c16642d186ae0b4214bc209052d0a461048290852b082414a423d840e08f21dcc37907710ed61bc83b487630de41d843b386f20eca1f5c37b07d50fb61bd83ec88df139c237447189ce11c21b6c35306d912be27284ae8957139425544a989ca12a2256c4e5095940861bd902089e7138c27944f189c613c227bc4e309ed439610390e4a09b139c82641a58412069282cc35720b143ee29c86248e9320dc3a450f9820204fa3acc759037543be06990eea1ef145c31250f59052184a3fac8110fe91e5e41b8796a1e7184c1c387c3105943c606890ee9cdf02f405c802c870f0dbc1c344f5899e13d23aac7b90ea9203e0f7880e8b7b19ac18045bb8b7a16ec2934e5b86ae04641664835906e20d20b9d0f11cb605c40b98e4e9cb739bc0b68e5aa1e3399472a816f1d6543be1b7804101ee43241c3480f89b61be4277880f06c543b61bd858b0a4d43ae022903686070d541815067a0ce07c40e3819e8e5f19ac18145e58e020db22a3c80b0e5d096605282588587151c2f282c30a12088c3908814860b0d5418250e986aa19ac18250e782aa0682872c58b010a08ea871c6e70c121a1a870c5c90b8a149a622c06d045913e638484f8987b27cc573808d16811c4e1228712973f122c61e4b8d890611f42408c4494b7296c09b81311db1296e781812f1db9295e2bb806d217a08b43f58732949339e479381311f1d291e52d8a4714922e0c1738b8c94930b6c16f8b9e948f296c52b8a4705ba292286fcc6318e212cc63450dd823611ca86dc03d071143660de81c7027d435e1aa85ef0be60c0286ac0750459434e2f8844c871314b41c447138a5a15dc1b7806d007a1c4a3e1c80b0f8543460de81c70289433e069803f056e413c866d04701ed1d0e4058742a19714f43518624a1931f143a2c7ab0e89100627180b70801431e1a9870d04060db2862c70d09ed430e38086aea18316d41a880a504ad42fe3768360870b0dbc2968384a17b01b483850bb8a5619fc2ce50b98a5e15dc036906d045642de3f5875ea16b199c37d86e2a1670de427484e7077142ae38690aaa16304dc0988f3aa15f01d41154787907e1e1a856cb530b2a31b2855c4e3040613e2803c0b70199051e299852f200d050e0a181bf028d42a60748434858f0d3c16350a78e521ef2842c34b2109429601b8384a14701f41f450a182ae054c1f4509f89ce16ac016815103b1427620c840d13f91df6429877ca137070c0ea80cc8e9f211c3a7509983f6425e08d81448ccf199c3328526a12b2ae425a8b508147160c2e6409f813e004c051509380fa0faa848c669099a1aba847c14d09351ace27480c10d65423603e83eca11719b421884aaa113161c29350878a6e15fc2d2480f8f6a2044407508583de0d92841c04501b200b2840c11903f6051283fc663029e0bc283ec4e309a213d283dc049072106962fe80e90525068e0d181bd034941e615380d101f10e8e2a48055074541de107905d80c641563b0872990821ca238ec71d20a91dc6159824904251c763b3871d0f8614ec3b850558a763f4402185391fce14dc7f285290a26143410782110486415482e507583320282839c8190ec541c6018906f818e02421c0c36f070141b601d824b042541ae2ba859aa0d30dbc1c4506783e20502832c09902fe06240ec48199062206282ec249054a41747c750638566418633f8614a0bf07e40a2505d84763f2417a8faea0b71f0c38e90578ece083a3b8cfd100860dbc82b47198e3220ac30a4713845a1dc438987bb07114166321812505a1415e2948388a0ab090c1258f8f00f63c0a829c5d70ba61b8a828c0d301f1413e29982b704254136321812508e5412e109904981f2411e3b28741903a1d02822c0910822166a821c6550cae1b8a820c047072140fe087862b027640f6328903b8e96204441d50398cd212aa81bc07b013140d627184f8a0630dec81850338aea1672818c58b010a0faa06dc10700460364065809881b3036c06c81d88d67172c20046b18d621b24359502f80b600b2813c209204d1dbe27484008e431c843b747d1907e1f423e3c7130f8d1fae41f87708f931c543e947898e321faa38ac7150f911db63b688410f111e2e2ce87d1107e205a3b5c83f0ed51dce3c588310ee540b60f98097033916ae08f81230059169e2d5850d0b4d40ae090811d005940a608b811500592f363348157095506de0db81af0cbe0bcc344879d10a6210a1b1c34b06c529a606e829294b729a45e682e505b2296a5e6ca69179a0b5c53d4a6985c60b541708a68a04f03742f98292a04b06fc0e381a0a0472a64635847d18b940860a9815707d9407e0e081c9034140761598feaa037407480d82ad05323ee280ec2a92039406e80d901d85660a747da501b9f560a947e75019986210644f950178826102462750158232050a1c1c36f0705404e01a803f0076393a808c1ef06c1) (q (ReplayFast.packedGroup 6 0x304c4af8b57233616d40f7916322a21dec5f885910b26089c18682f321ea31943d887ad179a055c3f9877d0f3a107c12a825700a606bc0d982ef0586119420186cd0dc242440ec8193176a40a48158a4705463c9a232c393074a119462e51638472170c8b14c9189a632428d3c4d3234e32466358a1f18ff10346294a1fa34231ba507ca0f1922287c2078c7e941f283c20c841118f5283e50d840d141d46be2e580c1080546a68c4901aa34f469c8d451ad83de0bce113830d0cc6053c87a82f30f3e1eba8cdcc6f233631aa8d4d1a122d2134c8cc51a7a342134c8d491a722a246ae03d8776a353099c8cc51a78b1e468426991990ef702241388c6f17e22df460981a916ad1dde2c08238835316d41868227049e1ddc3bd877d0f66095c0d49100a34309d48d05151867245428d2c1ef21e946868d08a06a347053c3ce82f2a343467c20a856d18694676113830d049e1ddc3bd877d0f6646728cfc4d318d5467612b86b906c5466e2098c34a3334664503472f82aa1cba8cccc6b083231ba8cbc2d513b903f607e81030059463e215847282b7463c0ad828ea31f06948c78290a32b162411d519381e607740bb51918cba1a223a5c74b0f3145c68b88176a31f17ec255518d823a0b328c5c27d20fd462606e828ea30f049423a41b7844e06da8c2c42b0da612aa8c1c37d06f612a28c0c2272181057e0af84aca2ff05140a18103205145f600e8106a2f7044c3189064a2f31b243669177895a45d60e4876ea2e71d540bc51718ea61e923bfc79f0efd45be13d82d0a2db0724256516b885641328b4c1f3200d451e80f80cc83ef07dc279480d86aa451a277c80d09dd459e10084f2a2cb1d243d88364a2c7162c3b751618dfe13c28afc70909e111763d5814d0cba06ec22e8498a2bb080489f4759847208d42c58758a2b709d42d3515986c605e48abc7530f6944ae8958386904b198c41251558bee191284fc097213d44ee0a5913a82a305440a9802ca2770c7489d5153821a04ea8a8c15521d1453e0a880ff033d453636586d30d5d452e049859d0e7a206a8a4c63b0dc5451e3378303228b17dc37151438b72095a8a0c673060944fe37f84f4a23b0ca488e513d829644ee32f82f2a273160411b51378e1241f289ac6ed22670d8c344913190561eba269c6ff09a544be0808142a25b0844895c7690f8944a681582d2a24f19d42575125808a026a3acc16109591d3e3a787588eab1d5442751239dde092c7d250fd8efa1e7487e8256a05b07c48169029027d44860e081cf027d447e08c82d2a23b1bb41b1511b82ae12b288cc1c90199445e0a684b7222b197424d511383ee134427951118d461152887c52f221b092c836910ba0e616720dbc65f0d1206dc421877d04ad44260b086750959441e1d283fea20b0e9420186db08e9440e0f091018dee0d8a87fc201206943f635f82f28b5b16b412b50f989ce10ac5e644d389a642f287ac6f906c543ce03e80a0904f1edc41350c58e221eea85fc20109ed42f60fb84f6a1731d2c3da50af8f121f02852c7e521e9423e32e8498a0f3073c0a2480d9056203283bc1fd206941960dd8812a0c716fc201504f8a6243ca81fc1f121f140461d2847494af03a42fe829490bb1a1c295868881b7011406d485b808a419242cc03520ed215e241903e90ab14cc83144f589c613d2429c24514ad09661a88258908f138c8624845869642fa1c4c36f0711210612590b8907f0dbc85248378af242ba418c2452179209626e908e902300fc827480b808241e21b2c34b06c9095e1a8825685930d3c16443db86e60f6a12ac35104a91ffe1a5901086c30d2c1b0435f86960d7a1aec34b06b91ee60208382884f0dd4213439f86e20e7a1d0c3710741108e1ba8422884b0dd4212449b89ba126a392c7b90e491ede3dc87b68f4f1ee43d347858f721e120ddc81103751d4e40887528f5720443ff474b90221d2a007c7ab001d1da63d587688e7b1eac39e47318f561cc238dc80b0e35202640588088e77202c39d47ed90161fb238fc8250e3d208e41288228f0320943c0477b904a1dea3c8c8370f211fce41b87f29057211c42247fb908e1fea3cfc8470f3d1e3e423878e8ef3211c3bc475b90a61d6a391c8530e451fc642987f08f3b214c3ce479390a61e4a40ec81d1055201e40e88068ff320743fc47a9903a1ea2402c83110091f7e41887de8fab20c43ea473790621cda3fbc8410fed1f7642087dc8f3721043cd4509907e1422388c83f0e211f9641f87e48d8f2164363485190ba1b1a40ac8550d8d204e42d86c68ebb215c363475b90a21b1a284c8130a111d5e40a850883771d6c0dd47258eba06ea391c7570375015e39180568e3f1c9402b400f8e3e003a38dc71b001d1c5e38b800e8e231c4400747718a561dc2177c34d05dd0bc61a682f085e70d34179449989ba126222fc4df08bd118626f846088cb137c232446389be118a1ecc37307b10f761b983dc87af0dcc1eb442986ea10a2277c4db09dd16f61aa85bca073139481c44f989c613e22f2c3530bc9437627390dca1db081c876472f86aa1cba842c6f9210943562bc90d4a1430dec85050a386f6428a854c5fd215142361bd908ca0db14bc836507d83ee41f283fc34d20fd424e1bd909287470dc41d1507b86ee41ea820c3772081422e272908a979b) (ReplayFast.packedGroup 6 0x10c8ec8cdd056e08443b38743013e059482880fb1b6e04bc6634cdd808633746e382110ece1d0c07c8165013d44b6011809a9b8f0d541ab82ab052217cc6e34e2b808644b2692c35506ae35540218d491a4a44b25e0c7670f8641a2096c83b245e48dc5289223018a20ec021922f055608443b387650e86151c40e9235247604b45288043018a0aac10887670a8e48d43a18bc099bb033c7154bc18556010c8ec835506ae331c66e80d30be603e414b81650bbf005401180a0825b47641aa835706a6331c06985e120a203dc3098615025a114e16f82e708a60c745e044538c02476413d835506ae0d4c16f82e71782052c22984b102f21d343ce82f11922177c30a523b94a2010c06282ab04221d9c2a392351945488e41d922f0086476491b9223056e08443b387c3070e48ec1e58cc6a4770adc108875f0fca034c03985e109be109a911cc9d018a29449118cdca4730f246dd4073856e01ca91bc0c514a232a4911c04f0796484a64ec35506ae355241dd22f23b209ec64e8cf91bd234ac01f9233244648e491b807384221784069837514a20d243af87670eca1f943a1881d084e10a482880f70c261854241862b021e197425b814d03ba1b9c32888571076013c3d581bb0e2201cc24d5237818a00fc91b8a50a47309ec8fe523784221d9c2a38cbb246b013c0978060a4670adc8fe5223a46237e41ac83531ac209e46b885cf048615dc911523186b20d4c2ec8278a0c31784830522f86aa0d5c8c4522da3c620ba915c3cb19b948a60278064a3f70d541ac858123f5489e125820ea44b090c6745223841a166e839859aa3eb166c8fa881aa4430d641a98278a43f33e41208d7099ff00d41074ceb8e7641c2116c2ed045933a667591f319fd1f263e483da8eeb33a43ba873b1a31487606980f69a4b0ab415b8d24a43704dc8d852198d0640ca90bc193014148565e182df180938ae069835506ae476414b85f31c553796036806f1ae247cc6f25213806e0e1c8538062a4231f1c3dd8386a41f14542d0520d8a1614542d2520b821e164481dd03b027148262bf9092a40f01440325205807e04bc8d352038a3a1892900c6a323a144ae021912b042147fe028812f00c947f61aa83571bfa35546c751fb80f608f28fcc06d012147de3ab91f58ed2083a8f9c35506b2204e2c5808504791fd63fa881281cf408c62c80e7152147c62bc83daa047115c811847b09062a528f7c49115dd47b62448c80a3d714cc1528210a0ab415410750d585e243528f4c4e1015e06ea8f3c99705ba266238dc71b0ecd47962bf908ca06714bc1099073206544b68969068a3c71da410850458ebe1d9c3b187d10e76206482283daa3c304dc032449d893a42328efc6a323bb17642d351db8d4a0d0a308c765103a18428ecc35506ae473607485fd052d44e62bf85a0995f084438c87648ee7082c6578090845b000c002822d0ee60a226b2cc2705be2f2a6b0c35506b2473a6adc35506b244e26abc193067935562f982909a9f0d541a9833c9a3301b40494ce985da15dc6224caf8e6e1d8a528cce91ac2353c52882a51aca0a8c68c8caf006a356c3b3820f0a6a11246ab4ce99ac2353c52882a51aca0a746aa82a31a320d541a9833d067e064c3518ce89ab732bc01a8d5b0f8647346ab853523ad47366b08d4f14a20a8c68c82a52399475e1e68386a3ab066c0b691d3958e2b141888acea3a30d541a9833ea39f01ec11a5047807e03dc8238210a39b11246b24a519aa229428e5c043070547262a783b69abb17ac06b84269aa307440e1814494a335441ab8353148e47242b791cb1ab629446ab83cd195d296609980f694a3356c1ab8353148e1b6436881c30396112430f8443087a34646ae84f7095604cc5298a51096629628e5c35706a6292e5c28a4b05b62e5a8e4c35706a6354452391c78da21b7c32c51c1903a184a6b0c35506ae0d4c148828f231217cc0678d191aca0adc01f853304221d9c3b28743103a03dc8e081290c8e291c6a84ce99ac2092c67451c58bc6184a8e1c6a3067d47061aa8357052217742f986131ac9310e191884498770d3432f875a93f71edc42849f593f627d461c841113f127d620c840d13e927ee4fd8c3b081e310a8dfc04320b60e028a2c5fb228946f632f8688a37700fc10551b98c36188c87051b78d9611d28dac1c10edd46ce0e384aea36300d429982ad234f01948d0d0550421467e027803700ca429c1c1502f83b2038c817515382c219d425550f58df6187c32c50bd8e0a1962856c0b1016600b2848c4d121071c1485e4c918296197c17848478406211a641c70520690b263188113059130fe3cf881497e31da43ab4b9f896631923a8c8230ea12e3603d820721052df63ce913c96cb0b7c086862d05912aee8568c6895472aec5558a8708fe2a8a55dcb8d173e320a4afcb69168a122c51e477b8ef6257a552caa516ca12d455f4aa5896612e455d477b890e1dea50fc5950d192586092847692bf257c61f84891505257e23d847d15151dee242847915491646315864c81cf122481140e381ce038c0ec4465885611ba179c1e706461bb4170836085df0d540aa81d885870554182425580be454a0d9c6f50b2a19742598688835f134c8d09199143e07cc8d391a109a6324427480b704ce09c48b4919f012e02544b0896316fa))) (q (q (ReplayFast.packedGroup 6 0xe34008851508ae0edc76285811cfe09047618483219d08ae0178533056e478a088cea31cf238ac75240578a5615cc2f083750222015c28441118ebe02b6125881080af015c017852b1936035428a85e1071a00441ba87e50852109c22b83b7015a0444388839d1d820866125852b208a2042088c06f1d1e3ab47408ec105ea0e5c5f640ad89ba1f441a6907f0cc6053c3d287ab015a1c44037849b056e05bc8ed40ad82220e7476082b723b634840b580ad0375015e017852b193615cc2f08375048a086402b8508843309143af881080af01b43f58c4504560dd43f287110852109c08880ab04320e7483f879f00ad035638f827b002a00bc02483db0b1615fc2b985e106ea14cc363882501a603543af87651956329c7388e5f0fd6142440e824b10aa210462286150c2616dc32f86e70c5220543cf82f08e3f012436380d701a63982363c533002200540178049071a0f6c2f0857f0b1620943b2881d0c261854373857306ea1d7c28487e50a2a10a421384dd08ae19741db88370c5e39fc22c8e828c5f18bc03688410e220d442db8111015608641ce871f0d8d20de7438ec500da0e743884825a0da084c39fc2411d0d0f6e1ed85e7854a0adc73043db8a3a0a54175858b0afe0adc2998e711cbe092c5c987eb09fd042e01783db1daa092c297810b09ff1d7c107410b805e012473980d307b63b542978d9f1d6e042c766801500261fac3f284ff05463a542f383ed091e10a42ee92368bcf14742c582951d120bac5c944ff8fca1fac01780491ce6034c1ed8ed50a5e367c0858ecd19b6337c1c6801306ea476c5c0816b02ce05bc7698ed1025613fc1f6858b1d1201b45c988410e2202ac0dd87250f4a20042f38825085113fe24784c5084a120423e8ba487b7042c76680491ce6034c1c7802f002a004c20f857f07da123c1ed87eb0fca10a411e850709fe177474a8d9f1d6e412c91f8e89188a0bac14a43db809239cc069838f005e3b1c3af873f01f205bc7698d970415042e0248e73071a0e3c017801124823b5492192451da6365c768810b0ebe082a085c06f01a60dd43f287111cea042c27f8b8282170dd403780d30e221fac9228ed3248e365c66d8cdf1b3e084c75b87671c561d0c74480f901ee311441b816b02ce042c05581bb0f4a179c1ed524789fa15e46cf8e891c563ada922c06f01a605bc24880f90e7e1f443f283dd0a0e10a22f3c5e70bd60bc2921c0491ce63b1e1558ea69707109c22b845917050f6e1ba87d10fca1c441ed84271cea0fc422c83b51d8d4906017824b0a5e4114125852f041d39d62a78e7500aa3b1a82bc73b20ad41160378575208948de14a82eb05ea48da91fc24b04823b5474485811d9548e62a783b4a46f2e4c7444d9f848e367a39cc7410e71476e824906ca3870edc73450cd8fda1e32825c5811c56454c11d4ecb85ea08ea715c6a70b0216a26fec5d91be716042d24d978482365c2c08e889b3f0ac40b6904a9b2f091c2d486a71d6d35ae15b85e101a605bc828873f0e821f943b284291022123c24882411d963a1c2c583ec812301bc0484d2985ea0a52690c06f0aea0f6a68ec29505d60bd45c98e5e99370ad4830816d105a1d0c8284b938aee09146224b83876e3b1a5c0d0cd20d9258632189608f1701bc2ba878b07b52b0e01d80351cad13ee06b829d051213ec1094453a15e41a210fc35506a6065c8ed40fb80e6087c2298d1d01f62b0c14e82a31a512b0e29a8043158608443b387c3070e0f246eb4ac381f614d40218a5104221d9c3e1838715860af491c40fb8a6a010c6908d8d056208443b387430f860e1c0e883550dbe0d4c07d81711b3e10e46cb84731b36034c5c08b93090203da5c0c31d061e2e84267861f173612145da40fb81f63622561c3550386072c1ab835315862e045c1819f09aa0c445c74453843e01cc68e853500860d541a984531ac21db48e18c9a81f703ec0998d9a99df14d4021821088a733bc6718cf301a20a8c2294d49a446193268ecd1d0ed92f065e082129a3b352469082b71b4d326e64d8d450546368a64dc535008641a43e2876919363474121923c99370a8c1418d6a8edb14d471542838486416a10fc07314a2363c67c8d2b043e0af46d8421f81a20a8c01f876d1bfa087c6e68283246e082a141c0d10ebe1d9c3c38743050e03e42f581711bd210e46f9421f807e0a8c068876d1bfa294410f83571ac235c464d82110ebe1e1c14182271621326e29791df1bf11db629985e304220a1c27dc7870ebd087e64d875f042213fc27d82870eda087a64dc76b0f0e326a8acc1e122b1352615282a31a9108f606b823ca47b14d4021820ea0b714d4021905b20d108f62f5842880d729441aa8359042e08543ab87110ae601ac11e523b86aa0d4c5898b15061e2ac291bc23f1ac235c291ac53d0afe16a2911c7b710793496379864d19bb20f43db836480e31bcc1b2405382ca0cf2007c07100a6003a561c35506ae0d4c5c08b83061e2b0a64dc21f0a0a0a1a41dc04f242504b62ec85a480e709ec03985350a6647f2039d22f107604b466e8073193a3452229c2110ece1d0c07b812f194501ce41d922f025a337467191d91a06034c64d804306aa0d5c1a982b70bc2084403987670eca1d0c40e80f701f2184c30a81dd08a5337666e8d249b8f0054011809c99bb) (ReplayFast.packedGroup 6 0x55c2554c7980b60eca1dec3bd07960f1480043bd9d860ef475d4a0d838e06fc0ce4a0b941a282c205841718f1282e5068a0b0812286288cc57b0a6e149a506c4150826101c50650d580b20762864d0c91406102c62750c9882a101c4fe50b9a17210542098a04a173280c20b8c689137451414a48999132226c29350a98c8e408c62c84891521164623d859092ef25dc23e8986a09709f415c50498b86149a822c6d50edd2f060218bc09dab01ec11d4ed38d9a1b543544ecd83ea0db2765c2dd05b62aaa2c8c6f10b210a1e2f182869d93139c27284b518ad3b1e2738aec9d8311646ae4ead89ce1394749c5f108693a462f986249d1f00fc82482109d13064c8754e858a7a3a062c08e6a9cff0aac1084e778a7a432c351851d0b4539d601991fe9cd71a8c2d14e69832644921ccc03f073129660698a588b2f20642cb4e6180360282715c07b0471367e01a804f234d365e29f90409a03139427490a299db33b41f78d009b07064c1a34d6b80f6028268ec2e119b704e485c8360987f38642488e28960f30fc5834ca784ea168a64dc5e10c25324e0118106991f013c42c4c3f991e12d46494bed849609046c14b8381ba041a5c0c0d705112df61f9872496cb059433b84d690af059426b439b88420e6c388440189ce139420048558d46376a426c5810b45202e248823c9003037414a47fd8be634a2392c0550a920e8206ac197068d003e2f187450a620dbc153880b01a2185430981dd029a03541448287096e126418e810d0ffa20043cb87a70e4a2d94007913c8fd3138c27384e5090647b2001c5750fd21e243ea87c107ba000c1c4484197622b2c25a8bae87df139427480850b160fba41bc0dd104b17cc14a481183a6071409f47f1881a2a5a3f6c2f5067d1e3627384e507391d5e17a833c8e3f12d454946c789662a6a317c0af228518a627384e518ae12cc62f40f5a19203d22f4c4e713fe139c27485e9081e312a2f4c4e309ce31622f3c1d7038a03322dbc663187e462a27fc6f706bd126e89886868803037c21a43db854633c21cec37d21510e6615b8210872f1394274838f8afe0f9a10cc62b0de60b9c0b3c36502771ec441a8650822319d40b0830482171bb432e913281ab17a432f828880af06f488c402f80ae042c2f0802f0a66044406a82b71b3e04ec13d8219071e0904408875f0ece1d943f587e50e86207421490510c2a184c0b3816f0dce1974344884d10861eac3ce90d50935086615b85330bc200bc009906d0ebe1d9c3b287e5103a10a4309848f05920fb410c8ec8871f04ec0178111021614cc06a8d9f056e015c2f0838d071e004c1cc83971d0608ec17a8eb0873314cc3b3882d0c2a19dc2d488251d963ad21cbc5e10e861fb4164905101ee109c0b2848108fa30f461a8c3102d70804641413b805e0444085853301aa367c15b80570bc20e341c780490026004420f813b049609040b58399089e184c1cb8829105a1e1c3f28743051210a4213905101ee0bac247845708b20594240847d04760fb473f8c3d18620edc2a8840107650e662998d9f056e178420f844f05921d9c3c6882d0c2a19dc1cb85a905122094175823a872f3a347498e2b1ced0b263a187ed01ee120c213416b9d223a0c11d82eb05121e1c41486150cee16a4767413b805e14cc6cf82b70bc22044867875f0ece1d943b587870fca1d0c40e8429084e414430a861309ba043c0b581670cba1b9c31584831d220a24143834d05be04ec3a387930f3a1fc4391875b059244f423182530a8a0e5602a822081ab0444085853300ae17841c6838f009200bc009801101aa179c1cb839504250e5e12582411ce2397c2d2826904710356009804900ae0354088810b0a6617841c6802f0022083c1cac75f0fca109c22b8e6d08b247247344111821614cc02b8049005e004c06b80d31cc2035427f80130092015c06980d71cc2003408585330bc20e3400a801106ea107c3f587d10fca04441598e65072e39c468e85170bee0e641f68e6b0aea34841ee850907e210841da8e6908de0e5461643998bc20e340248011091e108c22b83b71cd21164736439781a60124085805702220acc732841f072e1a9c2274397871e16a2088c0130092034c06b8e611632035612382411cca3b2c72f405782161784024802f002a15cc28e805701ae034c730853301aa1d7c3b287eb103a39b408886130c92398a088c2b3052a399417582f51cbe090462240d58a6614741cc811080af042c06a851d0bc20e34024802f002a004402b8e6b0a6601bc1cb875f0222179c1ccc2b3052a399417a8e5f0482083a1cbc5150ae60dd43f285090e22109c22b839d2385044683682131ce209042c08e5e80af042c02b82a70ae6178401783750a66367c088906d23b62e043af876502d61e1c3f28509103a0a241438429084e1854309866302260b7c26e867b090604ec3178b7d0e8d0446085853300ae0a9c2f0802f02222044867875f0ece1d943c387e50e862074143842720a2185430982df02d61b9c42b4111805e042c2998d9f00ae0a9c2f0838f002609041cb8d6b1d6a3b3c91682a70c26192408843978216035401785811d0239ec9228e8504571a9c8ee4057845614cc15b805701aa14542b985e1071a00441ba87ef105e1d5c213861308ae0edc1ed8399072e30ac2e183fc87b7)) (q (ReplayFast.packedGroup 6 0x185249dc93b25ff255c209895aa5fb170c84692bca5b74b6c61a52fb84863942530c2dd14c11cfe39f8e5ca5f3013c82e51238486448a97bc04f0a5e417601a905d0421028e1fb80a29eaf3d5c0978fd09fe33e8c11f8ff0a5eb40a40a250a7907e00dc85352f3847e3fda978c24b22151dce03682410ee54bbe01f8e6697cf14bc1084b2d848639e255bc2431f1528ae55b8adf166e0c645f349479456251a56bc2e715292ade55b8325061e2cb255bcab7061a2b5a5e3c2df178d4ade5ab8489146d251e95b8946a5db3c341208f9ea5a31bcc9688364a5d70c645f452d5802e0094050526b83de079c44f4ecb9d964b541738a6498431bdc1b24bdb8c562f6a60cc535237d300e2068c2a97f730846018413081a2fea601cc03080e3062610cc2124d63002974cc0f1822104c5fc52e78912122c60052e590461742971c6f70ba14b860988f38a5bf29042438b48a2031bdc2e888272201069e12081a6a5bb06fc0e780cca5b7122453f445f8c56117a923c95f0912491a96cc37906ee0f4a515d2b703ce078451552d78cba053425b8498a5ab3b2c5ef4c7f98fe31ba933c55124cd06b680081ad05e14b4e26486a8a5a3488c32752cf89160952966c05504454a6e26786aca32f0c5418b8ae493e34a6c60a49cb9e720a8c7d549c99392272c4f849c9a32e0b8c16e89c8a32f465c5da524da19227ca8f3d24d2069277631682dd24a1275620c8c10934b26948f382e705be27524d2c9f1134a0b6c4ee500b8782402a82ad05500c94b2e31589d681bf037c22552c994ae20dc22643338d060cca963c1bf05a52e062f18b80a37b1b5436d91bc950f09f46484a81a58e2a0454352c78826102454e44ef897213ba962c48909162502961c51b0a421732960c4b518194afe2f98292a57b02dc1ff52518de6494295dc0b300b9359653382dd14f12f8e5f18d64a57300d482e820aa56f07bc0f181e914494ad689e877a984f309c5ce52b38aa20ec2958c0b324ef048402e46ab8daa1b3430d86aa954749dc54a477b8ef62a8a35bd2850d6d2b76185832106462b724a3ca7703ba2b8a4a1c94712864ac423d893e928f251c4c452b1890a250a957c2e3179d251e4bc8479128d250e4ba847f12854ab66088c0f081a30225edc62d17b5455e296921286c30784190836122ae05d2955c07900ee0762954c04701314a9e2c28238a54b02040ec52a382fe0282950c37d06ee112a730c0111cc14a7e2598baea53b161411b503ba076194294dc4b718194a662ca8bb6950310345404139821a18b409c52978232417a1b0c1e106420d8294ac5170a3a1732949c2e117694a460df847295672acc558830f16252ace190830b15654a3e312901aa4170c0490583029a930b9c17986091a9110b62168472a51b0114083528b8af6168a8b8c209059d3246648831d029645c2944c54b0ae14a1e2bd85a4a093171c8244cdb85c2336a55ac32f1569336e0f380f30642336a942c37d06f211ba2fec20906fa17f429348df91ba237c29348d991ae23642935283830a0282940c2dd24812d869408b6908f22d82940c48508fe2d7a35bc5ab08e9194e21690dc8c9f194c35b864ea4ff10b4237527d83fa13e293dc07f047149e661b840718a949de618848b18d546f625781c708ed1d5632e814d0d0e1d540bb44ef89de46f288dc2e705c628ba266c4cd2235193681d864ca4eb0bd411b45b789ba16da101c20309f149ce5b482df164d16de1a785b6937b106420689bca4e306f42554be385ce0b6c5f1526f899e1152168c1c705a149b6086900088c718ac23151a1a3420182935c409182d49a624384891809499e1d285cca4cb12045b05263824a0b4a930c4131381497e19c86ae872b15241ca524d837e11d28b9c1bf2069415e926924a8e9303943a4484583c20ca442247fb8ff61eba0d3c03b20ae47e20bec14d22e646420bdc17b034e05f292eca7f17f20b9c61a49cb93aa0b644e5499783320d1a4cad25d24be265416c8996a4bf0b7c17289c8a4bb27745da82d71349496e92d8bb517160b7c52a525ba4b60b9416c8a66a4b72f8c16b8aae984f29e41728c26a4b3165460a525798de11ec62d525582c20c1a853d0a700d140f6316903d04a9494e60c840f1841494609d83608e930bdc14a41398e921e5c41a900102720a9c32650658c5a0434832524f947a11ec51c524d8912120c5af524b94822da423e8b60a25b0114896524980f2060c0505247890a28d2922c199013d44b60c9912d020d490e0718434a48318b43284b5d881e2d7291fd0a7107d2cae595832306162cd2595cb2b062e2cfa91bc07b013948b65ac8b2f06222ce2913c0e105250a2618282c302ba028207cc5e301a20a22006c0f9001a024a905c081047113ee2f584fa8eeb09343ba52058906482a8ffc58307d9086623f8218a0c30ad483051ed8556481250fc6e9143d09560f28254a233152c88c51e98076489a73fc03f1cfd39ae29e8e6aa3c700f483451db86a247a28ebc12105a5470e19291029587010c5614c91863a324288ec1e12239436e1b790da8fff1be43ff4bcd89ca2f328d3c311065222ba8c3c34702aa0c1a879c04721e52f0629a8bc0a28f14c48eb514383e6451a89ec643230d44ce2a5854d0dc544c629d90409417132c50550018c5a0b1a505c42b1d8527d650589f49d87) (ReplayFast.packedGroup 6 0x11c03e809a891b02fc01644258afe149a1ebd15d0b4d0e0613a809e837314ec0dc42778d4e066492285a704ee0d1a0dcc537070206e4019841b09c2136c6fd83d7084a1f6c20e80c5084a20a440b848d1bce15d49228dcf049242ea246c0c50a1a12746f587e7013d109628687d10fca1fe46f3849d08490f5e0dc8cfb037237ec019841b0a1e138426d83d7083a1f8c39e8769049600ec83680ad23f21dc41528d2d1ae6373c6c880dd1a5110963dc8dea87af06e42124381837200cc6fa83d719f614dc6fd841b09c2136c2128381083910960638cbc87af06e4019841b0a6e37ec6fa867d09c2137426d83d71bce1fe43eb87d3100e1f7425f841d02ca031404f43d783720f5c65e43d98aee442a1ebc07d006606e46fa85371bf6106c27084df09b637bc21288030fba1fdc20e848d018a04c404e80451a590e2603e809c87031f844038424837300cc20d850d0a6e12ec3dd87c507021f443b481b919b21fe40218389198a332424e843b194a02b465541b989621ef43ee87bb0fa21dac29484e109b600dc68881b9083a031c06287bb0fa21fe429480371a2214348df912b04860adc1eb8d05087633921ebc3d71a66127469b43d787ae01f403d8d7487af065489241b98a1a1b1427084dd03721aec7228de1018e337c2e883d907ae207c00380750a061df412b82211ac512ee294883f19b2010c1c243818f82201c1c08cd9084a334a1c0c5290f82201c36284dd036206ac35d84db1a2e0e047208e451bc212ec25e80c70d0205d43a885d0870300dc3e088070f8a1da43dd87d10ff210941c08d411c26031406387711a16376403e8e689a2f0adc8954d11870e42bc3dc4cdf9c82344470b849d1c4d0e0627084db083a4d2c1c047e7832a066469690611b9d1ee62f084dd09be108a212c4dd09b6109220dc41b1bde0f3c65e441b87960f24667438989ba137c2f0841b0711109633e84ba883742bc211403399be37243dc8dff0fce10946a584e109ba136c0198e0b083610742e780c71a2e0aac6d487d91ace1ca43b08e7f17ce13f472583d7210e386a6b3c12f006601940278d669c171f8c3988dc9084a352c09787b91bfe1f9c73a80671c16031c1e891311a2d36a63b4873100660aac5f38e751c96382c1e88d969b0b01dc03e876e8ff3138426e857507ad1ee63f384251a96137c26d8e3d0f721f043fc848d0262337a212cd851bfe11146c28dff087e10948a9853b09c2137426f84db18c2313462b907b09e60e940df84708fcf4d5c66f44259b0a37fc02484250e2b14ec1c844259b0a37fc21f87150fce109238ac3bb1b0a37fc27084df0e2a0f4466f8e0b00a20e7a212ce2d09ba137c2128423047a033c2ee82951b51391627084db1c89361666f8d851acd39168e5934b0839378627084db2375361602793570a6a4d6406280c71a2e46fc9ab912b0a6a00dc26e84db070e1f143e08731100e0194094912d1bc20cac11f832d1b0a12fc87581951c894d6629a883b26af0f3c71e40318062018a926d24d1862103c6155355a53a204c3b7535386ae18e4371503d891640f28dad1b509e5157e0fe84f28aab157c2aa8526a6a31b34201534f802e009404e534d8c7e11d28cac2fb232917e68a282908beb17e42fa86e2a377472c9a5841a80c3018407891baa6971f7c3df53498bde17b4371534783be0cc40468178a68b19ac183534383d636fe19383629b7736fc6dd81d8a2cb1be40f783650f6220d431586508c6b14dc2b846338c6a18cc293425583d60b6c8b28254a68318ac2418650a67f133c278533d874a40440e7840288c7043c241846299bb156499e45918de20b8c66e8590a67b158c333533b8df61aa299cc3a5235d125e173908488c316e41a884dd0f621ed43d687f323b61d6c24b8460a66f00941f653359f5e0a947f34069833a022407d406780d200040334805900a1302999c70509e14cc6899857096e716cc2da8b72a01740148058ed0a65f1c1427b4e9388aa3a4c22643b380b20eca996c1eb06c52d2e4668b17166e0c8c5a548cd919a2e5c1938ba8919b0c7c1968c069197232c466802ca41f142c907532b8c8a1b8a994c3b700b21dba0bec1df066202340be42f386461bb424d82f2a64f15f42d1532589aa1ac2991d05914ae413293fc4cf108d49b60fe8c82a4c7013c38dc71b041530a637a86eb185141862959060885b18ec216524f85be49b2925c63b24fd13d60fe84f4a28f00dc8a351e98a5e47a2266c6690999194e31d8652a05f190c931472f86721cba22ec379205d0e6e26e845c86e30dc41cd42c981a60b2282bd24b20ae493a990d32118dd1dce01d8772a64331a42448a9692ef4c844bb88a2a6434c8444f848312e54c86244847b11314bb680b92ec93f7198c4fd4eed8496090c776531b969a2d4c2068b54a02f092480b4ab395662ce280bc24b04863baa2e6d31b202e101c628454b8a96173298fc1e726154c761d2913ca637405c63453198daa1b6c23b9317838e12aa402c8050f7d44ae29a912aa62b0f241e78e98a61b448c98653138402401a988c62d0c954c2e9858c20a61f3c1c1208f92a5f7092c97d530d9f4a090478b530b904e4b8a984ca81151108660f382189807300c61951f180ea47c2983cf0b04823e6a728c23f1ca14c167bb82431ecd000e001823ca607178c30a53018bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x175e37e870b191a175c60f46538066180436186bb0c95175e41e87b70a2f310c5dd4433887a110c2198472894700cc30086c303561aec251450383721c3421280330c021b0c26e81ab0d76192c41e87b706ca303223bc11b03fa157c0a0843b21b9109621281b90da21b34364803309ba136426d9043191510960dc84dd0e0a31921d6c4250ff206e423b87090e0a00cc2f886cd0d960eb41d284bd8a2e143c2b8447789b61f8c212c0330be206e43648425095606f40e384f309be136c2168c58884b06e401984db098a111c26586190a06194c2188af1152a2ec455180f31a790fe61fe83f90edd0eb63ee8402837300cc3de87d7075a17c42f684250fc20e940dc85d708e506e6019850f09b2186440b81b8884b00cc1d685f10fae13640dc83f716750eb601985390fae109425e83ad0f7a00cc26c84db08ee10ac2218b3b074a25a225ec37d06f60de43dc4477a0920f94655866d0a4e0f7c3b781d508ee1b8a212c3ad0fae1ef401984dd09b610e42218b3b074a106c62043fb8a7200ca1d6c7bd09b6137463087d7075a10ac3e943ad8fae1ef421281c907f646141d6442587be1f5c3de803309b6109425e85ef12ae0dec01985390a4d12f63eb84bd074a100c2159318897b136401987d7097a10941ef837b13ee149c2a0897293ef005c289839112e512f62f884ab038e072c25e934892e71f5c01984d9085612ac0e381cb097a4d2429c87d708060e9421283df06f61ef426d852712d3106c4a0494f8cda149c1ef84ac8faf140c3dec4f10f7a13143fc47bd89e240d40df81c10f7a44142628ca48f7b40d40fe87bd09e200cc26e86bb0872131482687e7152631944018bd08f7b13c401984dd0872110c2628b3b21fe0e9420d89f68ea307ec1b64363909e1edc1b144a386ca1286911864a88ef1b4c23383f8875b07540e784d90dc611dc1bc83ad0066136c4ab85390cd9127e85c8c3088ef11dc25183fc884b171c1d6840287530dec29e842483734d242f885ed03a211ca019c75100660ea40dc80330ea2123636584c5231e10ce0df84f288631b34365933c87cb145c28d83ad19550e9e26284f28373138426f8c4b07ca00cc3a881b909be131495084f109e645e438481bd038208041ef908b0806253c4ff8c5b0a4e105c1d38c2c87cb00cc3a886cd0753131427840338752127c1e98033093e137c26d83a518b10ea6019849f0ea206e426f84db06ee0f9424683a5075225cc2198431071a00b482483e101761dba246c37709be136c2158973086610c41c6843720921f5c20183e109190f9626f84db0066127c1e88b3b18b100ce01984e109b625ac4b484df18ea127c3a881b9071a0f4461c4033893e1d440dc803307a6153c26d84e112d225ac33684df18ea06ac8b5842b089611445058bd7096213240768af918fa0f943de8bf5192209f45dc43e589c2136c2648c7d12d225ac33684df18ea282c57c80ed096245ac5eb842b035640c425083e507d6147463b801517720a4c1838a8717e931de27084db12d625a426f8c750b5611cc31b8bb90c1231ea1f2c4db09c225a44b5866d09be31d4505801300460f942938653020d30e6215924b08ca11c4369863f038e16ac29383e5095d127e27084db093e30e463b8cbd07860f3c6604cbd9c0a0f146674c778a9e136c270849f187206e463b83b4893f1d4424f842b0a0532ae82483fd08060f7c0e7934d0a4d31de00883910835127e26f84db093e31622ebc1c7039e4114257449f8ea22cec24f86db0daa0fdc8d98472893f2cec1d683790ea206e463b81cf0ede175c24f866d002e0e4422545d7967631dc2368751039e1dbc1ef83ad06f2413408d84d903a21b8c65581b909b2136c2eb90b50e061c1c2d092e917a62a5455d82db1b85175e0dc80330356136c2b886fd0e16175c6368c0f15462f4c71b867f13ba31aa655c4db12ad31de59d875108e61b4c1fc876f167606e4239875107be0de426d895709390fe60e483f9095d1d4626d87510fc52cee238846f039e1b6c201481789ba136c2708c770b7e4a22401c2df20791d463a887f88fcf320c31b92908ea3138426e8c4d0ea21f9c23981bf206a1c24641846f03720e941d685708ea31b2c36d903503821d443b788168ea31f9c3659035037e11c41bc81fd20fa43fc31f86370c7642ac0dc84dd21da200c2bf8817074a329463287511525200e99b85268ea3122c04f8751199e04bc6de475189ba122c3a8930d16751d46173848b0ea11f9e3f387f989ba137c62b47f78dfe4cfa3f3c4e10fee1f9c3fc83a510051fe63fc84f312a710dc1e947f989c213740df81c108ea1b6c4a947f78fce1fdc3fc86cd0e0a1c240dc84e109ba15c42a78953880631323fcc7e70fee0df40dc84dd09b2137c87f90350ff2070c40b85bf0bea1dbc2018c5712a6119c1d690890dc5329626e8c2e902f1384401c4dd18991fe66178a01082e318a3fbc1c1206a1c2426e87f7185e138426e8417189a02dc50047f789ba318a3f3c4db0fc7137463047e187fa0ffc36d87dd839e11da3ebc3fd07fe1b548b647d3894e12a436a91748f7b058489347b9a37a0ff2336c66d0ce2149a3b8c5330d020acc98047518d8606ac0da86bb207514a605b84028a07137c26d8c58897f4a242b8854f080512f636d83f708ed12ee97f8940893b153431d85268137) (ReplayFast.packedGroup 6 0x38c40b78ac115a2478c10a90c4850f086c71d835906aa204c6b080030386072c1a9819d0d4a0cfa10fc35506a60d0a001ce0f043638ec10f8e310882387c2488002843714b41b7835506ae0d644188d7b1026383c2ba8d611a1200f486d806f0f761f143e087d10e8a20741ee8d210ffa34ec10d82a7056a366c6eb82910a3a49d210dc7e50aea294465083490436366c8ec8e1f0bc2034c2139301092a0dc4284861301ee18ac231867b0a8a1fd210dc7870bc60344284871104360a1a3fec76906aa0d5c83682a50ff920c61aa835704862f0440bc2b7054a34ec3fed1891b351fe613e8faa8fe3139c8a447e3a28a0a5a2d0c50f0b411f8623683b88fbb07cc0cf47d797c62aba3e9c53523c51ef654a87f1151d1ee6376814d096e45623c9c66b21851ce61d292bc8e3709147ca41ad862e06b238bc23500fe4a92385c92b125200b2382c895112600b2362c6c525262a62362c2e305ce293235fc57f07d91aee5388bc505ae2e6234cc5210a2616a2329c23f1de5188628d85130ae1175e2eb8b5906222cba2ebc327061a2fca2e4cb3922362d5a2cec5150a1a15c22a1c20704c50dd67768fa304823c42140c5d70a8616746f2803b0b9234ac1408d8f23fa0adc1ba428194a20d5c151862105022c422e4c59d007637942a185d714a20d541ab91891b1e188414085c916210a06140827d042a230c38d462186ae0d64584827d161516762eb835506a633e403980fb1ac2363c6b882ed1aae37322a1c59d0a8603ea1bac35706aa47346f4837514a201cc01d8de501a6498c65d45d78bae03ec2ce8d2b06aa2c4c15192328baf0d541ab854323122c4c6c785c9853236c22a1c35506a6150c2ce8dcd1aae33e22cec0890496487c6ad8df88a87092411f8df91ab635c228bc52f0b3647a2281cb2516720b745ab44df83ce07ac4d044db8f6220d417386f12681131e2bb859c897701b438844a38e7203da1e0c4e709d20f440d5412d878204b4271843389d24c6a1e0c3c10a5e176472143c18b9e0f046808e15025a335401a820f0ec620642ec906b1c8510962088b5a8783335468684a31c8e14cc1e08e15025a00ec10787670e760fbc6bf83971062390a0d3c0c7034d0f062518e470a6634340378373086600ec096820f07821d7c3b38df70e22151c2128d430a76031c03183bb20f5128e21984a2878304b429a83c1237d128e68684c71c2a0fbc6bf806d094637dc21e8e2306ea12ea263cd0d06e601bc2518df7097712ec21284da897700ec09687170e6e41ba251c03b025a14d41e08477907e1f1439e906e825b04b42518d0c825b33540968433809e357a096c4331bee131c72184bb225614d466a883f0f8a1cc41248ddb08ee010c096806522ae04a4062912d1b8e350c15187fd1b41131e23b91ab04a2335425d84331bee14d40218d5f009e131c41f87bb0f8a1dac398821d00ca0b5c6e0447788ee385466a84bb086637dc29a804306de35fc11f824100ea376c686883f0f761f143988d5f009e131c90980650e22031409480f1225a350a23bc12d07de35fc1218477246a390a251c12d0496090412384a31c8512ee21984bb1bed0f061dd84e709d20f040d58e08886710cc71983cf19a910ce09684331c8614bc66a8d5f009e11246a191ed1b81136e2248d42886704b42198d0d0482091c251cd7f1bb616042ec8e6a886704b42248047086607140e68ddb033e08fc050807b1afd10ce8ef812d9c8e04b46bf82430482390c6868433055a3702219cd5f1afe13948f28e150af20dcc72384330a66131c6fb8cd5006a08443af85090a86128a263d12b09770f2c66a44a389ce13a42a48e0907a20ec2096c4a30b0214dc09644a39c8e10cc2998e4319aa370401a82ad17ce38cc3b286492381127e03d8045242d123629b85d90b4511de121823f10aa390a212c0d301a21092219c5e30bc210966d0878d1c45106e29f913887f714d41e691be835b0b6413e862d0cbe1b9c30481ad1066192a0d6c7930f3a06b21fcc6850d7e17421f2c6210c32149a1d6c3590b921b8a0d5c54f076100ce01984e109ba06ac62641b9898e07da0d5c4df09c200cc0d581b90856312a0dcc3a7037a131425586c909e106ae27084db189e00ce1fd81b90d9610cc9428431084a106c1d686cd09b60f9401984bb0a4e0f7c3b780b7093d00ce01981b90d9610cc942841b07ca10c421283ad0d9a1b240d584db0e061c2c2158a0b22d6463c1fc90dd038e0f7c87685270412261c499889f258a241c18391a713b900ce0dc86cb08664a1420d83e5084a0eb436686c909b600cc37e898b0856149c1ef83f8806706e43658433250a106c1f28431084a0eb4366803309b612ec29383df22f21dbc34c80b72172311a219c4df09b63164212c41b03721c3426f84250866302c26284df0abe2a4417384a2886710940dc870509be3172212c41b091a06e220dc1b90d9600cc26e84250a06145c3fc84770866106a23bc70d0d9611dc2188a8505ce2ffa28bc4db09ba06e4212850309be320436580330a2e2a9c86e84410285145e26d84dd05ca2eea281c503084a06e426e84db0a2e323438084a3183d145e2eb84250ca620f43db850309ba06ac26d86bb0a2e307a35dc1b909ba136c3858c890b2a2d8a2ebc4250ca620e4411850303721b1426e81ab0d76136c2eb85d11911)) (q (ReplayFast.packedGroup 6 0x9ac2b7870484d700841be83770896180429185110a3e146444c848912f2227c30f87f512f623bc4b884b30dd61974179821b04d6239c0fa889706120cd434388d31232210c11391a2912f1c1c1b648918a46144428f851908f2121c44c4875927e11f4448481b9142120c4c4470588f611f445240a792d624bc44b402786521ee2010c021014e115c5534021a5b2029c010893d08fe49b44b14021903600ac0108027003224f424087049037206c2b78962903700ac01080270032120c38240a792a221bc41c80a7116a00ac010802700322b1438240a786f24a141bd837d08e2071c36984af02ca2b1c26b88390056008401380190e0a240c0ee8379250a1b6c1bd837d08e2073c20281c70da612bc1a781bf0d9621bc4b18955129a259426e814d0dce197427c90ff12ba21d440d80a720c92b1e26788390056008401380190e0a21bc562c9590912258a4a1d2d912850e6e1a5839b0f6a4472553c959150f0ddc1bc895108f20f4c49e48b589a222d2481c37906fa25844814a798c721962533cf9504823c22505c1e1029a05da4fbc65d0dda1a1a179c5230a22147c28c889912e225ec32e82f293171a9c2464453808614d4229480b84963c0a229c453101525ce31c82ce92df055417f4969806a14bc8fa48e586ee0de41de88e492cf064c04c48e5a5b224f240dc5b50b66239440d894c926b48fc032492b85ae21562a492cc84d7008400c802b004e1c2a0dbc31b036d086e42a826b1255085610d8214925f122423e896f10de259a47cc5230a220ddc1be86250895230e0fa833b0bc921561328854913f00ac1bb801906fa041c22648959ca23952437c63725092156134886f103624bc208893490730de41be8833823611c2418c1fd265d13d637f84f49037172c1bc837b0182101240bc1c7037e067a3fec7fd1ff6090c7ce47fd847e09247d347f582ae460a3d4c82514ae039481c47758a7a16923a8cfd705563d6239ecb33035a2c9a38dc57b0afa1b8a340cf63054a3cd233dc2ad05523fe230ec9c316ba2d9a309d2b716a515162869202892b12542a282db05ae2e721a4c0bb0691166630b861d0a4d151652a82d514f112565c58a6705c22f2a231c239046a162418143e383264a321eecc0f08f6302a1b8c0b701620faa1a4c3e30edd0d0e2078a9e868318dc2394333874a14a215acfed0e363c22150c137240d0a7e02791e0850f02142c5823884370a9415982b71e65085610a82a305623ee210acf55053a3cda049c639223d023e187910280d71c1c3a84053846a02ec9aa403da1a61892001c03d1c6a000c6eb80531a1235846bd82430a5e0d541a9806b032634ec01f8215067d014e1a98359043635ec036803b007a38d41258053050e1d9c39d808f018a0d540018dd7053e14bc3b1881904f2173c0498598850f00f48f48e34843700f471a824b007614bc14f80530006375c1aa835906a6204c707833f00de19dc8a5403d8006375c9008e3b050e086c718803d1631086e001821b1bad00f62588e3b050e14cc0018dd700a600f469d844f1d1e47640688d9a80a7000c6eb835506a6014a14fc35506b215dc2ba8d7b1026383a143c35506ae205a035c35306aa000c19e8dd68007000c14081c303960c241438d3b00d60a8414f8171088638c2150c443033d0a7e14f835506a62b14563830d24750a7e03582871a760a7c64e8d9a848b474c56e919715a901ae1438d3b06aa0d5c1ac8e3b056a00fc299824504221d7c3b28769103a0a8471a867f20c22e5447c8b8f16da387c8ec8d9b01a2178c176806a85430a1c69d8e3b056a00fc2998245054208443b3874300060a041aa835323f635ec11f8b210d0238c421b8e1f20a20ca418e8b90848b0a1c69d8e3b056a0c2400182810db21b4433b86ad048a10dc70f42a1850e34ec18483550386072c1a991d51a110a1e0018281088a0d541ab91891b360a1c71d82a106121b6436881c303960d4c71886ad0d022e545d082ed061e35ec5678d6103410a1e0018449050101ae0358d7a848b1784122424d84ea371a122c533007e32ba01ecd5b1af6000c1408a51048234240c98d97013e0eec06292f91999000e0018e35007a4804122403d9bae093401e8d9b1bae000c71a8245008614d41bf83591a1203ec8d58d7b05da08fc143424d807a366c14e82471781091671d803d1b360a943b6421f85da2c4a10dc6a723a100f68ec8c9d06fe0d541ab918908a1000e1aa8357043638ec0018d551b35000e01e8089000635ec296837f0086090c07d824504261d943d4821f02ca064c0ca8dd71c620bb4199421f800635ec121852d008609141098763103200f4044837f01f6086c71d84c7048619dc10f8dd705da0a1a122c03d01120dfc07d80031af6090c021852d06aa0d4c14e8dd703260d0410ac67707b2083a01ecd09007a000c6bd852d042a05946a78dd705da1c4a10ac24506aa0d4c68c87750e7a375c40d84c7012719dc19f4003800600f46b08d088007000c6eb835906aa204c707821b1c7614b410a8d611a1201bc1268575053a41b488687670e76024c18e8287888213ec70f42158006375c1ac83551026383c69d80d11ac20dbc5288d09049a01bc0b680930e661c440278ccc80070d641aa88131c1e086c71d852d06de29441ab8d611a1200f403780031a760344143821f0d4a) (ReplayFast.packedGroup 6 0x472c7948f99087e3e5a188c209040e00842de827110d61064139891e85ff0c4417f92d506bb081c18c82750a2614842d292ec8623082410380210b7a1e6410382091f0a3e2414c88aa85ff009400b8099058222cc168c209040e0c647c28eeb011a21b443b886904fa219a160c017004a02641048207004216f41878eeb116602344394253926621b4207892c8043150c1888021044e0d74103869925da3e7c129934e8043008448b42538622094c2ca827512b500861ae825306220824103852305fe0b440aa80210582241445681e1096e1ee4125810a85831464104820706021b2417f81550a46094c2f584b1217e147c25c82c08bd7082410382ff02aa17ac04485190042094c37681490602196c291835d22b21e6c13a88028f371bb489a868903de079c42788b910fe1edc936835f05ba22f22f5c79b0a330c4401082530dda082410382ff037a0c04364865b02aa148c1ae8025002e02642f590170f5e20ac34484b109ee146428fc8b7096622e228cc6890a320b0625b897c8043082410382ff02920554168852306ba094c18880210a860d440128017126223f445884dd096e220c43680990a3e02341bb8ee505823be2441c79b0412081c17f815525a91e6e1ae83110a2614841038ca725d90d76129831100420824103832706621e6c4b788b084a70c440108209040e24e4129830d064a24944b788be84a70c442a18021127208241038883044e249429182ff05a205544c18149122222fc26e81e111ee0b5412987b506b9220e01089390412081c7b48f851f120af4488886f1cb6264417388a690f712dc8c9486391f621bc49042538a860d44104820705aa3eac7b88f890582094c0dd47f984fa2402162c2c5037517ae376932d223a218a188c8c100422324470831110f622a488e87af1056082480d85eb0c0225cc3a788c511aa1fe429188c690f721ec463802111c20c444648209118217ac3fc897311891fe616a87f890f70824103896e86232324104820706220ca417f8155115117ae29282090a264a3a27dd26b126607a4447431186222322116c5eb045a13ea437c20912e50b46104820706020bfc36982d0804309c40104317918223740d688c68043150c10485130a42081c43b886f062e09cc485887b004223ec2d188c50b2a0c6c1138f9e90f721bc18b887704e622b428980250a42081c00b85a30132231419892ec862f09cc18b887b11e90c5e1398525041200a428980250a42081c00b901b0c4a1c1c0358ecd06da041c0de82ff0b46026418b92ed13960b5c440487ba18e219c20c88f090df21bc29282090a26189480d88f690ef082416782cd10eb1b2c0df836c90df08240148207002e1c1c0358ecd06da25cc45388f7117e041c0de891101e60bfc16b83171e7120e60fd85e48f331e6441c88c7065622ba41cc313062a22a23ccc8c111d60c644554317862e2304475831b11ed0c5e3cc8317065a231a3ccc8e1062624922e0c20920b2149428985210a36396c4b989768a87238c2e082670f32150c207826910f5150e2a1826912d917062e088e304d22614133879890634d1419e48278dda4d0a3ccc5c111c6150c3cc8879081a21da40dd2e3104e13fa188c311118d200e40188bb131e1ee44bf48038dee200c45f8983029a4562401c59511521ee446a430f900622a418788c690070c3419288ae8feb07ac610479b919224e418d89128b83238c133887311c6081c3cc895b0b82098c0e084f88f33238c2a187958822252a2a1c0c10b96150a3c7c2750b491d761208e7a8e9f12dc4fb468d84120a94798452382c2148a2e2c5c504c51a2e34686b50d151cfe00c8057012e0542382c6f12481141619d90c2850b31fc63542238446141414246878a6a0f2c97c45b9803233721c3c48b250103d620c89ba8083010406980f5070d126e376849b06bd0ef61de83c9079e0f0c75c45238412081c33a83068a3f07840ef886c8a3312e434445119fca090c7c744e1965a3a92253d2fb0e7d0df63cd876086f71b5435643798c720b4a1bbc0a50e9e4d1a179c3351d9909ae0fd8701066e0db210dc037126907f636986ac829f1bbc40140a783ce3082015c6ff217d008619a896e80332394015837700320df401081fd107211340768107004207f443788f903fa20e4437837906fa2584010852300560ddc149844b0e5e180405388c3148d029e135837906fa07f423881bf00424a1436584f710721b6c1bd81cf080a029c36984a70212189c437896105e622944878981176a248c0f4814f04fa0b1c3cc879523b61e3c474904b0616086a179c26b06f20df40fe8471037e008494286cb09ee20e436d837b039e101405384e10da6129c084862712c212243788889113a2214446834f0cc609f480087950f2e1e3c3ae904b0b720c2c10d888284d70de41be81fd08e206fc01092850d9613dc084883910de2584291802b0a22147c1bb8519003222844c4890905be112c226860101da409c135898d020e23cc397891d04fa40043ca878f20960c4c46c426b80420df41bb81fd10de112c29185110cee18920fec02104d62a1c0fe883112b107f6135894306fa00841bb844b0a4614440fe932f227e1892135c02104d60bcc4ba868709a6420c47c46878042227a179c021113e0084179881b09a623e2179c02121062562135c89110ea))) (q (q (ReplayFast.packedGroup 6 0x207e156860a857f21cc20b89488363150c2da86e9057e207c3be90c1044e231413e81b0857f1ba42a185b50052007c0128017082e17442ca88ca8363197c01083090a861df43ce825905e20afc0d88c3a8f1f243416a893687b30f643c784dd862e150c43980a504a600841a8825104f2237446d88c711420da42da8335066e137445488e103be0534374865d22f6234431bc6370cb11e3e18b88730a860944010827906d21e3c1798921123e15bc20b89148f1f009400b864d8132123615682530c160904129820905323bf21ecc31710e6094c2a182510042144c0128521002e218c156827907b21e3c19a8337091a02642d18f1c891b150c1288021011a09e419a88ac862f0c5c1568253062e182c17282e305b203440108543041214841ec82270c9a123419b88fb1cb6222a326c31705b20b941ec82530c16082414c82431f89182e104820705323e1a1ecc209118a396c4404317913a094c10485130a4221ec18b86090c160adc34686310b4a0f62318c021004a005c4b343d9854a3ecc77b83d923d10c5e129889d10e6150c12882091f6a0a8c7a48279041200a400b8317020e396c010830911b6231445486ef04fa077c46388a10a320cdc47043178c8e0084104833b062e238482c8e5b059a220446886310dce04240f284830c992276129802104120094103801710fa3ed453382a30132064c7a4487d84a621ec0108209004a005c12082a5056e3bdc4b3868c90f708241038f83054a3e5243cc65d096e126a436c14d10f50c5e010833b066a0c5a2dfc89d11b5055e0ab8e92883712dc20d425384a6150c1288279215621b2129c56b0c02094c01085250412007c289851b040e432c31286910d3622942df886d92ae229c43945bf8b7e15b413988af20b221e443e886d082a249a43ec02106121be48d287b1106a21f44a288ff05c64c4243ec1ef082a21f44e4848525a121e629285130a42146c1038879130e250446c893303d60b8c96883cf09c122be27483b70806073c0ea82cd2655229e20c895a914b1a94269913f108e06f44184795838240d2129c8a50f2a256c453827304a522ae1048f3705323d22453c0250052007c00b90ab0e1522963ca895b114e21cc89b88a4914f21cc103820906b600841a3833d268a06f489f88a59296103c4ab47958f2a21ca450c8c70a46235244fc273067918c629285130a42146c315863111be21bc462431791c20c5c462489d844e247a034c1cb038601a2422c05b21a905f625b817c8ff702fc016441b829a423c3fd884487ef15fc29f854f07a20e440088013076a0edc1f683f7093a19b482986e30ae21bec20d47dd8a76011c1e883908c7711bc89e863b052519c684990a30ce201f402390f3013a428426587dd087e3b0a000c001001203da3dfc2430a5e1efc40c84c70cee151244ccecf0796400a448c0792545166626284f7037e463a00cc0190b310f9600c83e4911b00644a7466d803219b2444c0191871127600c849c910b006484f415180320542319c0190c65220e00c91288aab00642aa487780324bd2435c019209121a600c911890cf00648dc4865803242b207ec01901f9218600c8b8c909f0064870481b803240b2401c01922fd16ee00c85ba8ff3006485a46678032199a3f0c01920551ee600c90288b5700642d5402d803200b2293c0190a4d1e6e00c90430b120f923ccc5250a26148428d897681a3082406888fc8f1f008447d890b066e165448847558c8e491a277c1e309dd1d3e194874e8cd319a496946eba192493234cc5530fc1196e08b905e89bf07bc26f45eb8df230a22dec07b23290d262e183488a3f006412885431cdd003e26e800e89df1bac2774519896e1d5209cc2d902710c3e2c7912285a34bf429440a98dda3522047c2df259d0086047802104ea21ca047c5430152233c113820705a203149a78eeb018e39ea010c8cf011e008426982d1040e150c054822704123e147b48519061e031428985210b4a3e7c2978e7b009e4bfc3fc905c8a33023c01084d50a42144c2d2802104124534167435d8b6a206a168c209040e00842de88cf05a20c3448b42d1925209c41684311816e1dba168c2d106220c2c18688c086230c4449442d18412081c01085bd06220b44489431184e60c3e04780211186035a168c8eb063e231a047c08f11650b06014801709ea041a047c08f10e6233c01092d50582082410385bd0a2614841ae8913061e1e3c97642c186b609c40478209040e00842de8543004a005c432886b01320b02047c08f218e082410380210b7a245c16888cf018a009400b809903be150c0528207011a405c8ce42d1818a0b4217fc93710de23f2168c209040e00842de89130a86009400b809911920b0611382d081a3396c447408f919e023c2a182270153082410380210b7a245a047c08f015209c413980ab90ca235c20c88da811f02a446b80d10152082410380210b7a150c16080c504ea232445488db061e16d40478f850f5a1df412b80ab1f12104c73d829925710b061048207004216f42a188c911522194187814b014a469487e87ac81af150c128827881a302a41048207004216f446340a98412081c01085bd0a860bfc430891b0622244c18782c1234a3e1406287ad0efa09d448f85b504ae02ac05484131cf600d403187270e621c443e280d101ae) (ReplayFast.packedGroup 6 0x31b454a85b3064e079c88043978cee10cc0b884b109ca13a428785bf07b2110430f8df11c42010c29a90690f82201c26084911c220e5c1f783e71c721efc6be43d9896205c4219850f0b7e03fc33b86d70d9e139427486a90d5a0e3c15f819306720f6420082950c0a0a947178e0108a63872302ccf11b3236546c987d3092220122dfc0ff0dae1b3c22486a90d5a38fc15f833907b20a54292c2a51b39143e0b884b108b613b407684e316a631a460781011762138c54a81e709ce316408786f709d2313c2d986d70d9e0c7c68e80e70c3e1aa42c7910088b7138c2878c6909d2313c2d984e518c22d4c2738c5902e2230c2d38abb18da1ba432e8bb1065a377419a8bef08b60ab46e2445b89b239343428441108638a471c845b1875143e27284e90a1e103462684b311863152287c4e309ca230c86f45058d8e2a4a219c4e309ca0b041628af082e312c40e281cd09ca05c40ce82c1058a10cc25881cd038a05c40ce84e315e2137407988111529124e27184e5091b12346368c61096e2bc2246c49315ee12cc5774433896207340e28171033a0b0427282c502e2339c2718b53058e14dc2d285810482347a163c24b1a8d05c625886d703a61b3c27184e7038a05c416384330d52123462c8d3f027e187c811448d858e1b5c0b886cf096210cc3548d4709ca13a48518d350a1e14145aa8c630486124468f848d1a71143e27286048a0b1b5c36784b10d5e1aa46a384e9067214142068b4c8a0b139427490a31a6a12c41218d1f00f608d42468d390922313420882671401123603d82071d5a34fc30f85bf1b8d10ce0b882c7091a351a163c1710962138c219878d058e141455d8bb105463692282c4e309ca12c40b88433058e437c27284e90a0a12cc287450589d20f8a249c4b50972319a0d8c4e309ca06c45db42c78f1a1b5c36784e90d521abc75683090c3e008c01485df1b8e141419c84930b7e149416345bf89c6139c0e6881b01cd14961518d9c8927138c27384d909ca13a462c8c4f18c231a46358bb1181e2fbc37785b30c560d2c17189fb06bd10ce0b884e509d2428c25886d70d9e138c27384d90866149464f8e19091a1aa4357861f061216fc62c8b53189e31846348c6b1762090c24986ef0b6618ac1518d77102a36543cf82f520fe2fba302c2c5058116fe29284e509d2428c2768e108a4b05c421984e309ca13a42488c6318c2143e2068c4c886712c436b86cf09c613a4714848d0d52186c357850f0a360ce418b84e30546366414a80231b8e10cc1218d7904ce08d228dc4e309ca0cf426e82a31b320bd46bc82430a2742545a9450f8dae1b3c25886af0d5214142ef84dd066e20941518d9889bb138c2728840891b138c27284e91576437c178859507c7103462a42f196a212cc5ac417189ca139c0b883d905fe0e7417842ff85fe35341528d2287b3138c2748317858e2ec217fc2b7054636aa178c4b102e2113a163cbb3081a2eaa162c40d15e612d463142bf8a3a143c2d241718b4e139425884e7038a073429e86a30b4a067c28a851d0bbe398421a90b3096207140e6819f09ca13a485182bf058a34c46e88e0302e247ba162c4b1038a07340cf83f30583138c27284e9189a313c25a8aea857f073425881c5033e138c2748d351ba605c415dcaf115d6103457942b58a7e1692157cec91d8d094e78e82411f5108a60c69036842f03741f141b58c76047c23841b1a53e2ec206bc5b52201026604c88ec81a3082472d40998132082406b8273036215ac0da80d105c6228c72d890c836b0aec16c878e83630b9416b82e105fd035e44e88ce81573c241528ef6813302ac12980210a8602640d880d710f6236c15f8227066e247a0d8c0990156094c2a1825104f200842a1836905e616fc43d4099836202ac12980210412035c1b4809905e60cec0da8fb505820a8c31888aa836b02ac0da8631056e1a320dac5130a42168c12980ab10f606c42a1820910fa2314463885f11c209f411486050c1a3bdc7b68fb3042e2fc48f440998042150c2da81b1015621cc1298025002e026415a82bf066e0b040da887d118d06d643d85430412089c11482af118a217c45481ed04fa052c77b8f6d036a00ec29982170cc247da160c209040e3ed453388c504fa231a15fc025002e026412980ab10f6008428985210b460d1417582bf1fda3c245c990b723d10afe010834505d606c4055887d09ba231215ac025002e02640d880ab04a6144c29082070dea1ba415782bf0b46238443e82b4857f009400b809904a600841038337118e21f453342af90f600842a1820905d6089c1a288c511ae09f41608fb505370adc79841b58a860294010830906a20bc43d087a50f461e9c3cb878104b20a6c0da86c3058d0a6e162885083630aec055831704a6150c29282090a26148428d820710de237c43d82cf059a089c36981c7060e218a055c3170a4a082428985210a3602ac4b988df269e1232055c3170042009400b80ab05ae0b8447e88c50362218c19a864c836302ac16b88c50252094c01085430412081c113848d0c1644b414d82af1e4902ae18b82530a860f6415f881f015606c446d481f8a8606c444042bf8a86149428985210a36237c0d8c227103d02ae2a182510ade09e41ec88730042009400b81b1057e0cec04c848d00420cec05582c10285)) (q (ReplayFast.packedGroup 6 0x8446f88767088a1d0c0d88d3f000246c2176c2ed015204b41638443008244ac6f882ed815204b421c8171006a01041e7845b088644ac0208ded05da34bc396874114b10bb614f8d58858f0eec16382ed1c0d0fbe65f80430925003e30081d7078232fc02183830f8220743dd87870f8a325c6568451083e11842f183ef0926003c3f443c18a6602a40968445086e32b4665803f0bc2034c219842708b20f046614433808202a409684e309ca1fbc3f28745105241445b2930083af0eec16383c3198507365fe847d14dd05c60eb81d3038a073465b8171077636ec1e382c71b6905c60e281d3086632dc0eb81cd098205c46dd44c1806a01042608db3098e1cb43a084d9243a36e226cc0a9086e04b2263c22b1aa5130602080a9025a14d48778db908721e346e583ef1b1510ce69381d3038a0514054812d0082111c22284331b660eec89543ef8a620fba219c1d703a61b3c27184e7038a073436e8659086506c609b81b08927010465f904f19c1118627384e519660e746654453849630621b0c447195908ae01a9228808308ac0208dcb06c20acc6d7436184560d846c580411b960adc69380dd015204b40e986dd05a60a4c28e845313163712229c22b0082372c15b8d27015204b436e83611b16074c169918905d607142228db308a635bc389846119e9114e11580411b960adc69383611b16074c36e82f505a64622020c22b03ae074c27184e7038a073422d81411b76039c11584e509ce0d846c5839d1b72116c69381cd03ae074c0e28dbb015204b436e844321ea36cc29a80a9025a138c2728cb702e20f3442b804086c30a8c11583611a4d0efe008917c86c30a94054812d088e372c115c36104560ab46b443618456116c1558d1a845702a409681d30dba0b4c115845308720aac14c8d3f1a72348c2f982930886007469783610a6a010c69883bf24220b02229c2ab055a3532115c45b08a61b740e982d308b60a6415682a91b56378c8c482f51b0e08ac054812d088a380460c83bb077e0b1c706422b815204b4121822b1c9911860a2821688b702a4223812c88a70ab471f44338ef636ea200c7450fb10fbe15390f087b700ec10843a38486131a1b0c4e709d20bfe2a783b885e30b5c5e441b183ae074c0e281cd03610bb61e183c519a108b6176822c858f139c27481aa858b157429342c188b20e8a157c533054a4c0a137c2b3049208343b28763103a206430a8507217509364d789ab096626b20d8cdbb19a204bc69f4171826204cc65b40a989c602a40b88bb082eb0b6c5e9417189ca139c0ba839d0362138c0548c6116a605c427482af214630fc121824904de12446e9824d1aed09be27284e7073a37546bc824d85ea01ec134823482eb06c436786d7096209343548175092509360b884b1038a073413782c108823ab4126819c858306c427184e5015231845a982c1055f0abc16283ef17d90b161258c3e858309bc0d884e309ca02a46308b5309d2428c61f8249058212446ea8d9903260a8c69c42c19ba636540c982a31a690abe6898d0704861244676426f89c602a4249861f18d61b5c0d886cf09621abc0b881cd055e09bc1f78307113d0abe05484e315e206c45a984411d5a177c157816f058d0abe1ed8ce684df05c413984e309ca02a463081b1187e2d4c1258af1029a1b5c36784b109261abc60782e30de60d84151851b092236520bac4e3015205c413782ff02ea040454a426f8a4a38fa0d8c5d902e105d609484e709c6316407384810ad230c2054c4e5015205c416082af02ea06c426e826f04e60b12137c1e9021e11f427286f905c2336c55c8aef063e103c20387ff13522b9c2b48af504de18ac2308ac0858b4b0457041b18e3e28a2054c17502e2139405482f10a0a06c427282e104e60b12178c0a902ea230c17883e78d8a304c53882e517310bc625881710dae1b3c30f85d90d5102a627483e7080212cc93c83e702e21394054856905e110060b883e709ca02a417884e9189a101c2b48c2e87cf05c42b581af015305c413984e702ea138c85486f102e213942748433080218a428282c5036218ac08781e9063e02a43ff8c6718aa118413483e6886713a45a6840f04ea26ea200c4e709c642a4272840118ae2a4c6068baf0c5607a418f9250880309a425886d70d9e0714200843314e246b453591510672439c8d586ae886713a413a85e90866302420789e88867136c842440189d22dd42078275138d0f9e5bf84b316ed05d60ba81d3207d0f6613a86ea85e32e7c63942c5981a12cc60a417582ea05c416082c515ea0bc41398ae105c61372178c17502e22ae4178839784e62b82178c2f1063e1372178c1ef1d8e0b041628af50c5611ec92842c58ad2101c573417582e2059425a82c109ca103c13a8a0082e313940b882f102ca0b0424984dd058a138c63486dd01da2d4c19585b302ea43d463586ef09ce31643158165072e0f641f1c271013d0f6627184e518c2074c26c86dd19ee326419b8bef0cc616dc4288bd30f4e45bc83f439789c6022404685e7140505d627184e518c205346348b5303ae071460791c303c21ed43a98175011202340668a0285e305c407684e309ca10cc22d839721be04041ec82f10bd614140d88629021e11f427284e907c607a4259832d1a3a30321ecc4e309d22d4c6278c0f1576) (ReplayFast.packedGroup 6 0x58247ac6e70c12192a479ca7709023072478c48118b123be2d5847290b749a442d8a6e91db07a453848eb95922e5c1948ba89143228423c8487152122864508a7e91d32d2459b82dd164518fe31f817091bf237c55a8b3e89df0c7427748e5812a025c01648e191c228ca23ed13d08f9237609187d888fb11f446e88e51479239e0f0836491cb23742408b5e91c71b5435748e194860ca451148df86460c8455f48dd88fa11e42438a3891b71bcc1af43c387860f3c1e28ff488fb28d45a2847d1685236684b815c906320c41a347558eaa4b7c4af449b8cba126a46bc1830c19235610080cc8e7f3f241238f02833f008439f819e861b0c341928ad891a736b411f8d6c91a33bfc1208f8891974c1c123823f1ddd232626a81a2918b015c3d2481f985a231461a411f823e207a463cf8b04823c02462c47b186123061aa8160917f187c99d48bd806a468245dc24304923da245ac8b51d0d038e7c482431f99036606c80e308a122e612182491cf5194e97682470ca514c62988f0a902b205443b48b7879622c245ac23f1d6922961e588a4916722cc1e583cf1f4122ce73e83c91d050f0e75583c31d6122c629a883a915f4bcc7d248ad808e0282455c5ab0fc2175a3e4c3ab00591a66065860d00021a622bcc57900ea0fcc3e48b7c91533e4c11f8fcc914f3dac11f8f7c914b013c8ab48a188fa30b23f8c7f120120f3c76247f187861fc244ec589046d14962928ff69137092c77148999ca6092c7524891848e3c1a445c24904963bfa442cbb5149a22062448bb090fb092c7ea487b846a11ac22e4873a61e092c1218ee89017202c7f2431982361912122c3190489175e2a686448637175c5f4831b18290c66192833106322faa437c8651516297416e8a6e86570c7c195832d15c9219690a82db05ce2f3a431c1ad14c9218653b92e71845217e5468a6f144e009c542485b890a29ea42bc1330e8b04dc72f47438e8a1d0a422c2f50522147476a484385ae2f7a420c2df05ca2e22412c1c303a204f240fc42f08e1206e29b85a4902b01140a147818dde1942337c5390d220fba183c3070cde1e02408c53906e21892406c07d08091a5617a81a507d61632319c581109a3a04319869f0cb118d629b8635241e1a7c34a83ee900f0114448480580260e4236bc6cf0dad12ce58384b909662bf23ffc6db0d9a1962363c6c71d491fe62a7934c8fe30f1476747e991320f3c1e48ebc8fc72e048668d5c8faf1b4c3eb42f985f211722d1c4610b451f6604a888485f7162417d47d78b1a18f23e9c0e10b6d19d633a92548f8314f42a285a28e270f04050446b80361c4a096c46b02591efe008809c85f70bec11b47a780020eda3d2c1f303391e8e38690768f431bec1b045df8bbe4a320dac1a503691e7e075802c85e32e6c1788a768c7f1fc431f85268f37294c16f8b88807300e461146e397921b8c611478f9802017c53b478d83d226623c0c6730a4d1b3e3678e7102663b3a3a2ca5b1c9e04cc72c474394b6394a3a0c33d068e1a7c2db93448c7b190431e85268e3f161c0b8471b8c8a05c238bc5810a4d1c4e011812685f30be40b041cd839a300237cc6950d3e05c2378cbc305b23012371c2df14ed1b761988a7c8d8f0f2c7ea46c58d8e199609b86c48b5316a433285268daf3d1c75281311fc91b3e09b812f1ec11b1e73281331d611b160978f508d873a5c9708fc88d1b3a0c0978f2a80f301e49414681886e3aba331c1c90cc307040cf4185831e06140b0464d9f9e0adc79c463b8d2e0dc2318c047013918a61e0809c8c2b0374016460d819603240b0403985b22f22006c0390e861cec006460b81c2049a302cbe31aca1f5a2fccc1b05b62f621ccc533073117d62fa8f41086e3d122fac445087e3f7a2f5d0a5084d17a629785331ec9179e2d584708bc7160493a4091807602422bac24b0aea145a2dfc3e5015116de17682928b1719b425644a38072128c0484531849214961238f168a371a0415b82a31f85143e15182ab1f5d05765b08b49168611ec5a2415982ba0564016450589e613c40df91b689d321940664301a30e0c02273c2f514ad139628f826289c7072485090210b86100a26ec40d134111de01b847685fb0bf40b044db9bbe0a946c644d98e1a43fa040c08102c1066e0fa8155066a066a1f5c3eb07d2161c2554001800221121fbc00107ed131e0009052898300043cd4493800217e2230c0010e351176000871688b700043f143ad80020eb2219c00111350fbe00093308783000495543b5800217d21b8c00126910d86000935285df000489942ed80024512163c00105dd0766000886081c7000407141d7800220320e9c00110b5071600087f88363000482140d98002036206dc00101b505c600086e282c300040ec412d800217d492140a98c661962042c001108a0ed2020c00121ca0a1c2c58085040e011c84690f3246e40c41b8915302c207cc22e91ae801f0b9c8b24001815204b4000800f03a632fa007c00119a205c4054812d06fe01046708649038a10ec0074041808600040b88cd103620104054812d0872332c1c187c50e8a29641b041d38886000466883c119c107160008ce10362332c2f083ee836300040eb8cd080031b7436782ed0cb2074c0e2814509c6139c07382ed02e200d402080a9025a38fc16385332256))))) (q (q (q (ReplayFast.packedGroup 6 0x7c601c8bb517360b745c4403980720b541718bde82bb18f488f413d8762176c83b83b10bb209cc2b6815d027a1d8c46c8380827b05742b683b103e2040409e46f18de2207a412cc1311fe2e620f8c76302ba15b413985db0bb217541d8827501320514868896b0ac2155c13481190fa624fc45a81f0810301fc040413d8baa09d409e476384ea027c1d8810104ea0ec42ea815d0ada04f609e90d9224220943b1481f927a2ed23b1c11b0f4e100c37543819aa205148689097132204643d383bd11d107c6183833c82bb0e041d881f10ada09cc2ec8275013e05743b1899087030ec40f8827307020cf413485570ac2070c0e081bd0ada176c2ec85d504ea02640a1809f116a0c1c1ba930d103e037481785b6927b2e1416e8b9683af075c4af4381927a0ec40f8856d04e617641c0865302ba26243b1cb1916ae0b8c59c415d82ba40bc28193151681165e2cb8762927b09a40e0856d116b175413a893c8dbb1b7445a8a248dbb0c9436e43b18bb20ec205fc1ab076e006c05f86bf0edd0ec62b583b0933307ac4ee498b9d4e0f347eb43b184e615b44c583b1226e1c2413a87f709e213141f38991262a30f45738bf9186e009c617498b876209d489b809e8187007406188c0848b091491648f9949623e453782d71785245614e8d8891d71dbc47880bf076d22d61938a2c901b22e445a43b18ad60ec203bc077101921be5188a4105b228ba42dc2b31fad0c8e19188ea8f7f1b346c243b1931615b442d82750132173c2ec87bf04d209cc2b0855710de40bc92e83bd0fd20ec41db8011003602fc48a91630ae64c3428b89691cb121be13a886e86eb0dd41e584a68f7f17544c5856d04ea09cc2ab886f0f7e0ef492e47bfa05e0ec41db8d850f7d21be4d286e3082a21ba4c5c85b0bb2262c4c8cea11fa2202c4c7c3cb11f526365a989bb082a2d024c5c5d904d2262c13a885b1d423f441e58c19225614448e7912d05ea143a4c5c5d910b626267e48ea11fa23f941e582491831261e4db89c505ce264a4c2c66b0679260e6078ad718d5182e5a98b4d081e26ea17ec60b05f90c6e18d922c929303fc0bf8001005922a655b8fd481c722a412480e291e71a9c88844799d2e3f1c8cf8f7082eb05d40e6c1cd11e6121c23c8a7482eb23e40ba8949090e11e416a8a6290cb304c607848914e1216e13982750ad615b43bd885b205e260c37189a5082a219452e82dd1515260e98a856b0ada25724c0c61b0c46149a47ec7f90a4e127447e459b8a5e166c109497f9d4e0adc731497d855a0a6474a497b9f5a0a947eb4341839e0d024bcd32903550e761ce82cc86fb1a842d342e985d20df41084977952e26742088a8e92eb1bfc2d340b5816a23524b9c8c10525250e60c8fc68cf719ec4a1497183f621da4b6d00d04963c52260c2070981074e103804500f635843dc81d285f70da417d817092d7070483c4967875601723d3c54f0f4d08ce119826292cb0bbc29349638326027a1d8d02f076231e42a982d292c337cc94382628183172c06048af915e09241218f9a81830304131495fa282149a4aed2db1861147e118851e90eb11bc43a8470912f18f416748918b0a16240d84633840e18ca445c88b1122225a4adca890b2a2a324acd259182111a6234860c92af19ac144417d8b2a1ba40be49558326177a06dc0c901b5143e2878f4292a30a641568fc2929f0974953494d90d60c424a5c4b71429252623c8487149d2516751867d1d49250e7e482b31fcd2506460829491431c1c76648979dfe092c7e6486183fe225a42dc85b10c114c629888a0927f194c49ec6eb050e1dba478c86b07f91296252844e86470c8c603832f15bd14c61dd88f086470c8c1908ae88a4b14941258530927327a42088c088a3f147c2e2493784ba0bb2329d0170ca50cae6298c4b09062a3a0c8c32b17322b2c1948bb6830f06440c381608687137420c8342831b06340c18160924b0d5c460918c8faf1b6c3eb450b8a1643da47bc295252a10ca460c0e111ed11fe492847f24ca290223fc47f091628e2072c0e501c223041484935952e316c2418c6e92634a541b8471f8b061c7a48ec9311239101e9848a81153e101c554493390d614a2498d09d140a103c62849198b9a2462497c2e7252522864508c3089bb268c26e899e925b267454b892988322a52493cbb3139e10645d84925968628d42418b48924711c423a84370d9642fa48fc91f050d24861ce845091e322844788a94923f46bc818491d9406313c2088c68921b2434579491b96ae28dc2418b4e9233300c61849158c7a220a489cc7318260ca457a45a18a3a1682488c99d140e120c4ff490f88aa11442628434921b31c4608841b18c5242e5aa89bb08322d4a484cab116420c7458944b389d612ca23bc3cb08ed01068f9804085430f1c15048dfa5322c62195c32b11bd1f4e0e887d2874714bc1d1437783be0dda1cdc4b707350e1e37b83868a2f092c28b400f8906003a2c8c1ef0b21241615882b31e91240e088839c87bb0f7460949019202240c19183291599240e5cd832f15c524065818c2506422efa441d1711105162e25784370b151bc637882d5255d23fe17182d9178923f61da847290c7294c5558a6d10c62ab247dcc191fa11b8e76586e285e305d417848f994960b541708a5c82eb05d454a48f781ca) (q (ReplayFast.packedGroup 6 0x1d2c927475d912a091c3ae4777871a012a06dc03901b51cb601c85de8e2f012438a45898b1208e2378c3dd16811aae513832914dd196e2d2857f129918be579841315e1183e0f981408aa301ec8b145038072039a192c32525590c8e1d5832289ff10dc23940a38aa2028a23cc3a520ad0f765a9841316a90ee6627862f16f10ede639859518dd0c8e2d592ba86430ab43b641f98d7a192a0f8c52f25e247a20a3c04f1d2d04561908ba2820714d40a34039a25e4a5c50181f909fe008440a807d0286040c0768145022a35444b5865b03b2434484b8089007204a413a827106460eec1e9856f0ace15741dc89eb1b0a0afc36686d50d5643fc182824508f2140c0f888af09da0f72191c2711406050c08184ff03f235444b5865b03b2425c01c85f7076e28ac4ab8322876f07e484b8a0309fe008440a807d0cb625ac1db80390bee09c4094827508f21c6c37845f7a3920ef227fc27102860cf41aa834709ea07e484b80ed0612280c01c81290bee196c4b590d103b220c40d29027089612c42b783bb011209d41eec3dd03e220948d2880f0f6a26243a988ff02f62bd21eec60f07ba268c27f87b50ea605ec38b8af48c1f3dd47e8919f1d4117de0a1833d06aa0d1c50181f904ea032432d90d103b220c430789730bee43d238dc16b1231183e25e8a688bbb3134604841b18a90e2e13180c1256505068038275123100e6897803881fb1ee407e81408573254499a4039940643cc0fc81450232046c08b81d1039e071c4de812904ea288c1dd838b028615bc222843f03b2157c254827107a24af401c82b9057e0d7e3bb831685731ac4246871b062d00e695e8445038e03b40e8810904ea0c241a384df106219dc769827b14d21f4c2ee86e5062e4af413a80c526364ab415c803905c631fa15cc4e106be019c3d887270e5a1cac3c887970ed6207440c82b9260a14cc307900110aa3e341d18fda944744c4501c1f925ba05124ffc53310b123662d3920d11b11be629f8df289bf1be426f49bd8892050a2d0caa51379137e945920f0b4107b626f81ec91df137c47781e513d926ae31692ca933f090c77a498993562ed2477c4df03da29da314c2431f2d10be011842f11dd06d689e81b4831f027c0c786288df3483415f92870c8a1be239ec73d16d11e361d288f0886b10d49298419131107b60f6878c903f0c9c89a45b7933e16da320c09f008a207a1d6c641075924565308a728f3f280c23d89fe862b407c18a415182a21e7a075c02d087203aa482c2ff07a5216e7db82991f951c6e51182a912090dee1bd84708e2f2bc423d8aec8013151c00480648cff15744c0461d8552216a2fcc61d0bf109be33f826e845b08fc1164695a35219322c2c2a912290c4e1898b2a84671bb46df40b9817208ca10ac5850429185610486148cdb081c38b42f785ee1a521bbc35106ed162e336858a833f07cc0cf466f8d3619ba137c52b04dd08b614e822c873707841cd46998dbe1a622d7c3cb22ad16862d093270e1e1c6a284c5af0b6214224eac2ad1f8d26f65b58b63096e2af2474c64d1706406a3bbca250c991dce06387728c3b0b9c5e344258c3a26f421289c086f7071c0e788e8865f0dec945432d8026324a189c31f06260cb45f5431582a603fe08280ff00590c3618a832f166909861868ab283fb27544f441d78b4e1fdc49385a703fa20e40eb41fd84c207f415f85a70eee075a512ca6920351dde13285e5203606f44008b8321d2004c3bb41d784c20afc2d3901b1002037453485371be6075c87486cb038e0b4a4e6c419135109861308a2483af37cc943920d057e026414a81d703922582130c53f241a169c04c89cd04c128b60468b18944b169c93782618c9a249a10ac26124f507f60fe82150b4e28940c4913f124d28960fe8215008a0afc2d3923722a2200480d42158b4e134c5128215124d28960fe8dc7057e169c14a9151119314dc6f941fd8b4e134c46482bf0b4e289481281fd05a629a480d8926944b13542d3496192c209e2464c8c90b4d286e60c8fd6920b0ab47fe464d943624143264a23a03a3f2a50dc2ab05520ab47aa4a15a4ce11ba4fdcc710822315249cc939182127c64f88ae082a7054c04349ab976211ec5d643b78ede0ffc2e383b6927b26ac49e8ba693df24744f5c7fb10d61dba4eec7490339274e4e884370a09274623784710d9645ca4e6c6ff0cce4a6a4e5c8f1123927263b68fee935f2ed45d68483149926b63fd8402935726ac4e98415177926ae20b841313a1267e1aa828e890b2a8c2428487153118462a99154886b267c4f7420d8c22083206fc44b01be10d24a4c1891291267e4cf89ec8cc31a3c34b83ee81bf037c22a44e38806138c33049a3a4ae31a24d0c76f123906b650d89d1143a27640d689e2933f103420c89ea9323409c0d2844c9313104460b44dd89ba2a742088aa88967106425947fb81761fea49fd0b9127d257e20180bb0d7d0dee366837a88b7230422d432197f20c8457341fd8d9607f249fd019186524f64e68419174923a604385aa91b3199c35648b5a31229a42fd82c290df31346318411140118fe36586d30db618fa072c0e50525207e0c486288ec721bc16b82e5165112be58c8b5705ca28da1d8c66d095d04f62b5813c87032fe461a82e317450c3618692eb15c10b76501808d15e1) (ReplayFast.packedGroup 6 0x1d841158f650bd22f9c153864d0532090c02a8f2f09ce3c8c1608f5e845708ac13fce7304fe0f3c7b1439da116223213fce7304fe013c791427f9ce644c477080c70a760e4400a9013073a018c39387290fd61d848f48f6508d213f428083bf257212b479784bb188a09fc1758055057e0a52256c53b073a37ca1dfc39d04820efa234d1e91eca0e743e982410df23cba1dfcdf31e5d0e7609e83bf1dc20e7479785d91eca173c13482870aea3d721dfc39d1e5e09d41d9c047246d0e762ec8f650aee39cc2e7824312d10e2e6e389ee859b0a6402a422b9ec639cc7a483bb0bb204dc791822b0e4e1cc43e387c5059a472c7ac42cd87760ad41e88f5d16fa3d6a157c0c7079e216214ecba305c229fa0cec1c903820672140c0c107660e2a11ec14d166108b625c894a824304841664175932a496c0ba841910c621044214175976a10643cd407380e60efc36890ff244101ce044846900e60e74044846900e60a040ba822d00aa377c14e922b225508b6044846900e60a041168d8d056644ac1e58cb0845b0a9423482810a6a010c116819523d61d7c3b287e5103a0abc8e2867709ae000c21d848f0c9208f46db422d877e4884234808900e608b41ce81750db21b44356915a845b0314044846900e60a040ba8a510db21b441a986a91b0608b4256868719ad12b6234828106a6360c0628355095a092491644ad94a2229465c446982ea471c29d844503a2070c0a286d1206a000c1df81750db21b840ea81cb0dbe10fc23984ab0ef61e642ae83d10806428c91785ff0a4e1b643708d61244216341e2c06922b50efe0e886d103861b7c2b6856b027a000c81a8145087e11cc3bd431387920e12116c35506a60c4c26d421f827a48820bac449050214d40e186d1088e13dc0e886df088211cc0018d6106ae409c1a9839d0042087c2b7855b07ca15cc1168d5102e9087e0e881c3028a35841aa835706a60e745238d891b5a35b44698585043d0e766b081cb06a6064c418422d9ada36b46c4822d1b6d0dee29e859f0cc10d7e01c809910ed08be1178278842b0ff410a83fe8513323c7b941ff8e0207fa0a3c1471ee104b675382a51d1501a6034869f00421bfc36886c90d9614dc17e8275057e421c6f983bf025a0a241e884550896201c256846901bd0a2603486cb0d921bec34f86ff04ea0afc29b8df300420efc09683d3071a0a241bd913d06bd0dee13a85030cf60c5a096c05725ba43a4169835e80d314dc17e827521fe0afc40d90871be614842be88d900d215bc84d846100ae4b7413884ad025a0f441c6839d06f6113c26f83c505990e7696e805704ea4a1c6f9843f118a162c1ce84de8b1740bc08f8740825b0f4c225846701bd01a62b78275025a14dc40d852105fa236487f81d10dbe00e46a7819300d20f4423a80e7000504b629b8275250e206c23082fd0a42236415f83bf210e483435f812d07a623cc4038698825b032c064838d2492162c096860c8d7f09d440d82fd007214dc29088d912aa113a32dc03904ea118e3de92ad05ce0a121dfc2750cb50d7e13a8695062d0bf626784c909aa1a9c17e8445004200e413a832d077e1afc15f8537129a2414817835e85fb133c3538537004209d415f9087129a09d4326831683ff07fc1b64159804221ec392815905fa118a39ac03b048247e215ac57f05691cce0f38d24801f2ed458e800f163506de2da8595036d02e6293884f01711c9623580808c7f1c1c53c45a9890630b21c7c0bf12be0e3a237c63f08dd0fde2be85a8878b0374104803909d2062c5c143738046004c11784e480df0f34895405580aa01bc7de40db818e22da02ac05501b63eec7e18e95078a00d47b78fb5053e1c9c3e382c1087e3f0206dce95078a3dbc02780551b4e14d4458821b2396306406381290f763bf43e380db0e4a2df47dc83f11f7e09249048fc480df3dbc74a804f00aa369c0378fbb0a6a0f2c909912b0436031c0948efd01b6406a037c0550a760f4483d40559e6e3dbc02a83731f7e3a54027806f1f7614ec1e890411dfa031c030824b04823f146fe8f8686e701547b78da71d2a013c0378fbb0a760f4482083911dfa005c06383f71f8a14bc1258859079e3f0a037cf6f009e3cdc29a83cb23da3ed2030c373007e01bc04887330e6a1cec38887290ece018202acfbd1e6e26e42ec8fc50a5e3dbc02a8fb51d2a26f61e291ec93733ef479b8f6f1f6a3a5409782ab078a08ac6cf87270a5e1f1c7e28b7d210e3efa3e4c039013d036e0c980db22591ade35b842f0f91138e271909293131bcc32549739b8e0a524b2c66b24bd255e4ee81a292a327a420b8c1091bb213c13c45d380422374812400f945e174c58f84191362003c1388b148ba728bc00782731629167e37e85390d1e167c2e9863b12c9056e0d2915302b510c64a884308f2b10fc1e94431874a10c43ca840292a30e9436686db23cd1dd62bf877491ff00e487f905690fb21f478048ed91162c62471c28509121ef244aced704863b7a0f7c1ef181e079c54a41ef83de23b2106c53304192156010830901ae150a412d2731479206682d8fd2902b0b6c1708b868d131bb4344480fa2563f42369c6cd11c51666262842b0b3213dc36992708fa700ec10742a7806a415207cc2a701f11ee661989f3082230aa3c8cb47137210645a2474b811e))) (q (q (ReplayFast.packedGroup 6 0x14e41b88526857b166436582bc85f739ac29080190b390af6364842a84470af414c8222823308dc17d845d0a2a147408c83188db3237c5d946d1858e18d235fcc191d311ad608090668d5f000491c44a18de612840c746998d4600841bd46898a5e442c10746718ce21ac2343c24b11291a167b0824b1db90a6e14d805584560a8c02a429b854a0a6a338c9850d5119be53382b71e4e090476c45e993522bac2088af28007000c2f44079800601e22e3c0030b8d056600181588ccb000c392437b80060dea237c00308dd174e00185d286a7000c1a9445b8006116a31dc00311f9061600181848c6b000c4a0460d80061e9a260c003098117f6001889081b3000c06c45e3800623020c3c003030d135e00184d6831b000c0c645a380061c7a2cdc00312610be600182f88b17000c46b4549800619ba27fc003102113de0018712898f000c31a44a3800618ea24cc0030c19021600180848003000c00044938006131a242c00309251186001846088bb000c22e4433800610ca1f7c00307dd0f0600183c0876b000c1da437180060dc2177c00305dd0bb600182ec838b000c0e241b1800606c20b8c00302e1058600181608857463c215931688132d241728a3487b30ab411540c3800623dc01180c287430f6448c439d83d207745784389933a2a5c93f892886b3105c5734357846217f21aac1df03c229c401c89e885ab293416a8a5e8593205435d42af8aca16fa14bc417081227f210ac48512b907e60fc8443087a11248af856d0ad609cc0a1877b12ba2a8c82683cf09da291c75141f9888611242b585d903f209cc0a183e7101507e68af82750ada26320e8c003126e178a00cc0030a6e195c32a855b08c200642d141c3947a28fc20c8992835746bc143821482fb05f47a581f9008e070c1c48f2102fa3d2c732804f006a06ac7a9852f1e9e0a5c1dd83d11e9a2df43e787210e621da403281d104210a5e0be8f4b226207e676d8e6503563d4c8f487670e7606ac7a9824b20e2001c29782af1ea10756023838883a33ce44958f20838703140e18e65077607540e88f4a83ab07e40e18e65006a0eec06283d11ea23d340288f210a92018c39387c707422df40ea41f983563d4c29781c31cca0eec0628edb0496323c79041d587e219c47a741c3838639947a883cf007209d406281ab1ea63c8402782711e721994297905d12b6193430f925c838739947a883cf038507464588f2083971e4493089c283873ce40a18665146906ae0d58f4b02fb39941e5817d1e4106ae0d583d11cca176429f80211e72050c15f85a70fee0ad433288f10f7906ae2ec8e651e42013c6cb8edb035600d406380630e561cdc39a86f91e5106ae73283cf1ea105f629a8e65009e086c3328f3882f30b8459b413f827e091c1258ffe827f3c741248f0e8103000c04040d3896e19740a681e10f6a1ebc3a987ab1056282c0bc911509321a2487180d30b2a128a07dca93152e28a44ce817d153501ce0fc8684805f09d438d857080071a1c84d8002801314cc15b800880071a1c0018ca3027e03ec29d80730722110c21b802f198d000e09f86870d32404c07d81c30a5e072c67181ab07aa10dc6748d030486110c001820f059234520d5c1cb027e1a1c07d807303a21b840ea86df0ede0a5c67e84ff03550a5e0e586870d32338c0e1852f14a2013c4de8cf28397070c2978a51009e092c1578002838748c409f869901f6351422184370006392471285330b1504fe34c80990d0e03ec29d807306aa1b840ea86d10386072c1ab835909ee0e4449f86eb002600542e785d908061dbc2a783d510260e741f685730a3a0a5c09f859b1b46343c6c08d4505461dca2cdc9690a2e489209fc07301f614ec1c8801303aa1b840e186d109ee1bac3b780990396100c2a7839d07da15cc34c835906aa204c49f85d90b9e1a1c80984a719ae04fc2cd469981f614ec039907a8d0f03ec03991308bf317e448a8aa0827f32a41558cb480e703ec0e1869900e6074409f868700061b7c1e884750ade039a356c52f1b3d1a6607d83d103aa1b84201856d21362474343c6d1038640d2339c41311f1199e02780c50b5d087e12585350086083c3b387c321b503ee07d909b043d03ee044807301f5198637b88e68c83065c22545ff8bfe3fc2314c7fb07fd063e0f0807080f301e4306818e8c170f2c41f45ff849218a217dd29d05f517a604a817f0fc218320fcc6b503f1051e74b814713fe3f3a2e3c5270cce1184357459f8a560b2405643c7a63609d43054005800a084a1d0c051078e0e822c5c2c90731161603d9074801300fc1cc904700121d9a164c765103a1d9c01f82b70bc20b2464d40b9804a02e217ec6a105f915d60398640885f005421741d38072074a0ecc07303b1140e2c487588a030cdc3c941ed91de13ac0f644fda46e137e13a88c885ef19cc17b40bf8a9e02fa26dc86b11d50d4e022894885f70d4c17d44d783e61f6225dc54f12f112b636e88e088d330647804081810208e2162c56705890efe37786e9189106de37481b68583171c2a783fc854f0a9c37b86ed18e10a9e60886e918290a861218f9484ff42ac13c422b84fe3d8c1158f591ce63c8c7a48137233d09fe7b1822b1eb20f34739427784ee1152115ce7304fe0f447ad80511ec60eec7a48137006a0a8439387290f8e) (ReplayFast.packedGroup 6 0xfc406285e9081e49f4578422d986e30bc20d8ae6800b0acc29985e10ee21244414882f0fca1da4002842884471b3436d84611035037e22583b501bd05e658b8179146907e672e82491ca906260c485610ada09320c4c25b0ad606242b682150e1241f411785d9027a09cc0fc87f7068e19341f388ec8313096c2b0856d0bb215ac13a813d04e606247368f4320823b7434282ca8313176c2ea8273027a09a412d85610aae15b42ec856b04ea173c0c49131086e110c148857305a60a4c116930d050e2014111422d845a0b2e063898685273f9440589688523026429382ed0a36225c5238ea11e06202c06389b0844709d42e782d304463c5c7f280c7025e266c4d282cb0fe1088e297851712d23b9c781830f0a4a013c73f82350ebe0bac17a876b0f0e088c77d41898bb617542b085570bb209d404c85cf045e062422783b50a4e15cc169829105263f8a148c12f05560a447c08f17201e013c063853311790a462e785171e320a4478a42d39cb2145c76742cba05e12ea149cfe71fca0a4629783990cfa165a12dc13d0ac215b412d428b888a1124354425ba0f6050a126d07b027908be2b0856d208204f2116cf191e261d0c8678edc842f1d94283871883d300d497741af849a08b450b84b51439047e15583d881d3102458b40e186ee10cc011817f0bc5030e45d88a6817303a435280b913224b2417a833701c2030c22e8643023d030e07086a501724b2419b86230be60824061411f8db604f413c8263018202f605e890481c302e4352899125920a2c19b82f50672187c31185f30e921a6c35182090cee00e481780e1207211040d7863d059615cc24c901307ce047a0d7c6a501724b24351869b0c46187c19c82f5066e264414585f3205e0384884826704ea082422e85a310d6152a070c0391d26085c85f8039040a07a205cc43d035e41342f987490d4a40e435180b904e2112430f80e90d3608242ae8981045e0a5419e80e10b161e92117c271217e00e419c82f503d2081445683490cb6039c288420581ce4c320f4d0bf0072172428988ff1fc506be2f987490d4a10f481c86a3017209c434d90bf0072187c9138d55148e1264175833905ea21cc2898ea31e0a3fa44298f9081d31a943518691117e03a20b8c499261903a631186a301d205c405c40e98d361a44074417184ea152208fc87320b61a247ea40e9827a0fba061c8670b7502e607485f301720a54011829114ae20dc2a081710d36054c104904d035e213c43580c30d361a94278861f202a047c10241af8be602e414882950d221a6c0748023106e05c40a9836102861fdc52b904d067a047e132823501ce4c3448540e98172054c44f40b982e207e40d7845d0be61d2435280b901d240e41458023002a1504104861f0fee0e440f4811f093a0e9417b41e98c22191428a83ed07fa24720d7c5f3066e150410488dc817317cc14980b9066e0bd42a081710be61d24352869b0d2208240fc8279075a030437085270b1a10f41f540b98be61504348869b01720cdc0b881ae81730eb405c4171813e054e2f9815306720a546e38153067205c487285f3052a008c41b86a50f520cec4ab81c123fe098c0d7c279031307e409e41718be6054c19c8291052a04741698153067217cc14a8023052204740b8818d02fe082431187d682ff096c11a417182a60ce441b85f30d4a255c0e0829504120a4408e802309a6188c16986db0fae08d413489a082a7054c37e84d512ca355426a81530dfa259441b8817229a0b4a0a9c4d5229a05c40a981a3204e20dc082915123ae08bc30a41718be607d4280914f0529054e8a685f302a6454491b8015008a205c169829282a717cc4b940778d2e1a3c29e807702e2124c94341418072230c13c40778a7a176435186a102a601dc80f846680ef054c35186a103e6068c01c84df0882409403b85d90c3e134c3ba831502fe11c41d5814082ff03b4351860111962d5c5aa8b4f16a628dc37781e9095e48120a9c5d90bda1a8c01086a10c3e06bc0c4817f008a054c06484990006174c906864482a706bc022815323ca17642f686a3004214f4269838a835f0ebc13883af02a6479436d83110072176403b86270c3e18042698405035e1ef495682e30e6510168f28311062d0ebe2ec853d0d461a8433186971d9a25820a9c5ed0db61a8c01086a1099a2f341d4857f0aa6110427181a280ef17642f686a3004214f4350861f09a637cc03b85530752054c202831501ce0ebc1d583a0862b068c010831488cf230c4b0444d8192135a202c6db0d4600842f6855307521a8430f815309a6176410a84050892198c3b780e70756135c48e44058042134c073846708da0eac22680ff012a15d20a9c6a30d421ad203bc5d90eea176429e861f241a37cc36d86a30d42134c0a98077008a025c3318405123901de36d85d90a7a37cc30f84d30d421a8c90681530dd609c404e807712391bae2ec853d0bda187c90686a30d42008437581f3012a03248a7802d11560172375c279017202720a9c5ed0042068c80f81530882041407f85e724ee19122ddc5bb04f11b861288543109d0dde12e929c806700cc1bb46df806630ea0ddc03303751b7601987228b3b00cc428459980661d6a22ec69b0d2205c20e5c1cb0f22105420b8b66885717642ce881a86e33fac1528fb08633)) (q (ReplayFast.packedGroup 6 0x3f82056c45721561fdc153825704b6180c173818f0f5e20ac3da87ab0ea64b5c5058027232203bc21387ef0ed202b2136cc63070e2f4212dc165182631cc489911d0f6a1ebc3a987ab1056319443684b714164b5c3a7865d01de178442e85ea84af131415e42558a2a1434067424d85de033a115c687112a0904796407d895612a436a807d0a520faa114cc71083231b2104c03f04920ac490c4203855a0b320f5c5c504f1079e0f384f103ce43fc2ec81b883cf17644ba41b98b4e04e61be86a703ad033e0c48570813704c43de4079926a0cac208891080a3062413c40378f0a1672018c0371e7600c476c80791e7e1f748988f3d07763d0c7318051019e3d1427681e7013604e410382090a8602642e089070a463c9c79880c5122e089c13e92b8827300dc79d80311db201e479f9131019e079c04d81b90fba050c7a1853b008e222407383df0ab204e41f284a483cf06e40188ed900f23cfc03e80371e761f7402382d10139033e0dc83f100623b6401b8f3b00f23cfc3ee8f3d2262398c0288f430776011c25884430bea08ac22c85e1073e1f343c48ec10846109c798848f019e08248468583135906e60188ed9006e3cec03c8f3f00fa0fa40dc84cb21e506e601b8f3b00623b6403c8f3f00fa0fa48188f2724123d1c12183c70137459c0dc809a80f300dc79d80311db244c403c8f45006e3cec7a184ed00623b6402383bb07a23cf41f981eb0f961f7c3ea841d23e2079a0f5c0371e760f4479e83bb16fa3c7a03cc3d5006e3cec0188ed9008e44c4221843707760f441158f431e82398c79e85e100a20fcc22c839f0f9a1f2c3c487d51d82109c8f88f31019e3c9c104862900f6312c2d580788063398c0188f470496080c00340318406031c01b8f3b0bb214ec78f804f00621cac39b873503d5080e1e78f4283d737cc793403783d60dfc1018f47049200da101c37f04063c9c09e88c884070dfc0f5823f006f3ce401b8e6283d7398c1e58c1880db01b429a824108ed079e06292371e4d00de11480371e4e079c0f58f4683cf3cec01b8203183244ac13b866e806f06241018f3b006e08a40f388c91e8d08be17a829a84530f2c79d41e79e760e1422987c51db21da40f342038312080c742822e84073c9c79d8f4304063b6412083fa84073c9c79d8037045215bc17d8f470486080a114ce77045108be78f8f3b0452036c76c42299e8e08a47a38f3b0086080c1218f2700f6253c1e5853903123c7c45880c5045e117434d854d0bda43b43fb891d013e1acc4b28052845f16f40d88539007908a679d80430a5a066430583cb0f8a1da410181e704861a94793834700f616f41b4894f036213fa0f3cf3b247a44ac12181e71e4d080e91e87670f860f2c1c241eb85063cea0f3c64d0536047617a8ed500f6211428e817f052a1d2431a8015023a126411441e58caa168c18c4167823e25fa0a7d0ab1239001e063852f0fa621643b3800719d505260c4814f0ade05220a7c1490c3e1bec46184d30cb218e417886730929052646183e682771bec30f85b900d21aa209cd08b0ac61564446410d8cee173c2d38a370b2a023c198810d133a027c08dc08d068e3c32086c6770b9e169c51b8595011e29c488e87af10560cc4086868b149a0d1c1568fcc821b12c425c91671529029e262915e811f043457080a7049a023c576862b02362bc423d86f30276421208dc0a7021a2b8412686f3023628a401c89a903d60d943d7882b09ea2bdc56581910c12157c25884c513ee2bba08dc24d0de6029c0478aed0c56079c2418166821b029c126808f15da096c5148483157204341398af324fe2bdc2d385951fc9043657882910219029e12680a714520b9456540a7814e09341718aca811f023c8178ad0821b09cc57940a784b62b82047c11b011e28a401c822f1351023e573824d05be023c579848b0c5a1e0441e87b7014e2b840a782711351023e126810d069e09d44d4808f03ca1d2c3a3827b0efa04e435c86f30dce2b8457b826d15822ae405282570dba08941138149268a2b6209cc24d04ea26a42458255072d046e12681391352080c57882cb15c2046c51482e70912125c20c87b1081e2bcc41a8aeb05a61c1456842d3874a418c0e782d2859709cc16542d38c864042165caf304062bc409c89cc84071fdc101413984ea04e4366833305764574101caf704062ae209cc24d04ea2bcc3778039145243fc578839d057612241388ae1092e1ec45658139263a2b42148c2711399093657a8291049a13ac317856f15cd0a46126827513520a4420a8ae6852315a457a424d83122bc43fb8af515e242ac57b8191049a49b451490ab15c2079c1489332849b2bcc1268af684b7096c3d18af084b709cc12d8af28527165440f420385262bcc13a820322be26a457084b1098a209c1938aef0f5e1974415856915ea438c565429388622bac1658ae102360a4c51442cb88622bac26c841113510a4e2ca81e7064e10444d49167052312c4262810b15dd01ce3748291106a01cc325884b0d824b92148c6e9104221241fc422f95ce0a4420a8af0823708bc01c89a905222bc408d841915e5046e419879524fa2bc489080391352046c207910515d508be01c89a9074a08bc5754291a4fa2bcc01c89a9052210c41ac4291807217a212dc039139909362ca8ab8845f) (ReplayFast.packedGroup 6 0x104c53f8a710c0229342c88a911126186c311827d0eea1e343de427d80a629c452683e7146e0c7c0c48a9704fa3f34071888b0b2601ec04f80f9115a03148538fc684fb014c1f3808f14e218045268a990b222a4405c905914be09ee31684a084ef0ccc99c83a50db63b4c2e189531429014e0c482710711002602980090cd60ce416184df2649014e0298a4d0c02134c54a81890ade2a6444985911522186c31187bd048f0e9449940098012014e1388a708013134c5358189149a0c2c3de81f314d605241dd9007146e099c5228053044e3e2473c8f9512aa0024018422b864e28da0f2c131006107462ca8a36838f16a461a41b1925a466417381fd130504be2538873025e08aa063c56f018d05c612383a0818f1c5400880c7266605ac6418437088607043f387ff2392100c0c481c6818f1c5400b801122621c5c29d812b018e1b3438183a1127e05c496e8529085a47220b8c143074224fc02b92dd129a14a42a790ed0de2129c439822b02e204cc1e78a7e818f1c5400b853b03a210f430c83a1036221ac063858703ca15542a782478a5224fa063c86b0582031a0e8c2470e2e050c32c86370c720742123c271031224fa0e8c25b0a6200d2095c5d9025505a63cf8a06825714fc0959287056a07440b482bf0a7e04ac0f382b501320f444e541d1825606e20b4c1c7236a24fa095c53f0b4a15f415a92870622456c133827100721be48ae81ef00c6091c95687bd078e0d2c0e880350062292409581311d3a3a8c2768c4f18d22de41fa8c21044e1ed45f781bb22a205a404741d183a20b6c17087a1170d091e224853f00d241ea079c60103de4ab43de828501e6220469241f983f2092c1238eb484e7008c03d84e484db309c4978a5505c62aba12dc6bb05920b52041cf1b04823e9a016c7fb005a020c3b7423f90b62722116c671068d0876101837082c3085401a40f99d4a09242708e97043a03e41d9816081f33a9427082491d2e08741168e63007e2f9c3b387c30ebe1e1c0a1807b129e081c01a80c90196099c71582f9239e0c4c28a82eb05ea3a6474580470b0a03e42d591671d4e1304073422d89c23a94124849f1d2d087608e8e8b0546127c01841618eda3a62041c08302c1086e26086588363186443581b083a300e413a87bd050a0b9c13892ac838f1ee414b8c51081628120d3c6e30bf2103430241a38dda0d8c4fb4173897a43ea09cc1c126a103c6326893c81b7153c06740c78ede0d0426d40bf817e031c2f281c10e0202642ae81d701b615ec4c040db8ede15fc18c40c78e02026403180c700320dea063c5370132236200fc011003e007473084e8817f431c48e4091834605cc047407580460dcc14a40638bb2018c17e813880c71a7434982ef0a6e033c35084cf09921ffc31b80bf071e0ff41d04061814211ac27b40359d4200d40309131006a01847e885350796018c7ba807501223f9203ac1891fa20f2c0309087107620fc06287bb0fa2031c3dc4063931e3f4201ac06100ea3f9429783bb1eea00d47ee80630fba0754062891f0a22323a031c075077608b401a8fdd050e099c03a8fe50776018447d880f0492018a01acf7500ea3f941dd8061006a3f4447d80919162203c2888249018a018e7e48e89023a143a01acf75009e018403a8fe50a5e0eec01a83d11fb22df42bc87cf1f1e1c84398876900f60e540318cff04a2031412491cf00a24aa419a8fc880eb0eec03085d91eea421c7ee807507a2011c27e8fd90af23e3a03acf750ade079c1dd809100c23f4429a836f0bb2421c7ee8f75009e00d489588fb116220fc10d87bb02521dac3e880c7141e036c8d58f8f047e01d47e4871112aa03c401840db84a2099410e8435063e2662063cfdd07e21acc8f881c681233f441dd80c5116101867ba818903a23c0c06380db1fa2018415a8fe50a5e069c7c7828704ce26ea030cf0301b63f44063804f03a23f7404880610e7600c43b38cff0a6611247f341d19e061c7440582410e7e17647c78633109a3a141038581098e1a7c7f38f75058a0eec0e88533009e031c99a905c845b144447d41c7a3563e3a0c7c34309b9062e47d803102621afa0c0c18103160582056cc83031e02643fb9113215640d427986cb0d9210e4239842f209a071c11680ad048a4afc181422d861202b62798439206a1b2c86e904d0dca42ac889818f0c0213e43fb82570862115c0478a47024a096c49c80ad18e231542088a08831f13cc26c8039088e444c0c740fb81f628da0c7c18f0ade0f9a0c7c4b10fee0644047860104ae049411680f3031d08b65cc8bb709362eba0c7c34702f904965388a9b10f22a4a077ca711536106c54940ad85ce063c3d7882b0c8e0ca407784b7015a1d3a077c25701de30bc218886f04ae318c19482e7031e1ebc41591670962049450f8b50824b095c3048bae81df0b9c0c787b1106a191c245864f04ae115c85587f7054e096c63182e7031e1ec441a87970f5a07740b280ef083e09b4092864304e61774808822d0916105c500865122ce1af4258829316a109ce12b845721561fdc12d82e703ba09cc2ca8b5084e716cc985426d98c60b9c1a5826d17a230bc3168431189a16cc2cc8679261503be12b8c630c120b9c1a590ab0fee0a9c22b904d04da2f44617924f0c5a10c40f38c4d0b66166436f86790fc6)))) (q (q (q (ReplayFast.packedGroup 6 0xbc06182710b91003e5aa81c301ea2da4172800e83cb09942e441cb90e6071648d8034805f06240e2816b0ade24ec30c855b0ade195432b8539055e168c4a6802e838b071432b81cb088e13c20e5c1cb0ade07944fa41cb838a05a42b78019018642ac0f581cb0462088a0e2c1eb02d200642b7813d0d9e07140b5823f04861bc211fc8570d1907160b480190ade04f436781c52156072c49e824305561d1479541c5813205a42ad856f0caa14e402881c5018227d48488347032201a2118c2311142177c329423192aa08ae4398137094d088e45789552619086e253930d026e21ca0f5c55b0cae081c2fe82ae83cb09e42ad86550cae03042e5821a82d3030c004413d8426079401a4117879e00d207bc1010f91030e06180390286112409e893f088e157a061c1430892030c0a181eb0ade426422081fb028a045c840896b21a2157413280190312040401c80990a7243ac14383b1088e211c482808f0ede21ac30d848d02d2206407b8b1882d325b44d181690832023455d8f1a8187050c0f5856f21a2157400c853904464204813803901320c1c08083bb0252111c4238625068a422c11585a1018617fc8cf880c84570d143fe823f15720c3448442238c36050c2b781eb03f617943809081213225ac868803901320b14401822312c6021a0f5c039013214e4115855d12d600640c481430462111c27a861b13021b4c0f590ed134108c6868803902860404115869b0d220bbc118856f0a7202e441842318132014419e825d04620c6214bc62d00e108ae0a18101068e14e40a1856f1d224344080829709621894845848d0ade14e4748822b052f15bc0a182970536111c42d429b828615bc14b8019077604a42238eb31ef61ab47fd4297a1a2040429c8625048a17bc18141c58c2e1b840e240719312488c0384293915e38ac2924291915e473c2924283813e149213ec76d1f8d098644b8a4684270064109803504fa112406382610286184c23f80db0886141213ed05b1d31098600c82130ade0eec01a86bf01b611240a1891b13a6184a109c0f9113107fe22983c9006907a67528c8f1eed079e8398212829b0e940a640db8a760f4406d40bf85423fb200cc0bf03d2062405f801902e6195c32a84610042156c29c85be8033062434c86a30042006205fc1890ade00ac73b87c1017e09e404c8867031215bc0158e770f8202fc13c855d0a72128c33681e7018224720a9c1a514ae40bc481413b934a181420885f881e7149476a88ae80ef092c4cf40698d8a1b0a015d15b00d2456c34b868f05de054c0ff803905fa00ac03b827504c2421c01085370276186c2e3894d0c4e177c07983c7064a0aea079c17d07ce03cc0474261a2b60f1434b868f05de054c0ff82fd0056450c26f805721d2098401085370c36187c1d4894d078e196c468415382a6456a13bc275007209b692e826d0826260a139c03904e2291a042d0ff0d96015c98992dd010a11d2077c0ef011d08ce1b3827880ab015414d414d829a0ff202ac2ad00a908be3cd8bb4829b026415f886880670534019422b8962157a041c0830486092c77842238a3a175c2d141ef96aa26ec20b8b4083d3176417d415d8246259a068c0d102b905fe009827280ff01fc0bf40b981723a420e8c04303d106ce014842e83530b5c004415b8b36149a0a9c6a300d10496008832282231b6c50a410d840625ea085c3bb0bed03ee117864c8157080c05540f7964a0b645ab40ef945a273a069c9c505b226ca066c3b716ad025605b83a5220e44141e990f325b900260c48a9700122a6c077810d01a62a540c48a97081a002454d8189152e07440698189151e24b40698a95012a08940778a7103e6088c05b91a50f5e1de40668089049e28da04ac0f703e602540698a9503122a5c2069007151d02560c48a9700122a6c0e880d303121ef404480d301de07bc5388a9500122a6c0c48a97112603ec5228419133a07cc04b8095016e28dc19381a9046629ac3d782c710561f840d98a93022219d40cc815a81f7099c07bc18901a624b2077c0d3031209c449640d3a226023c06980090312169c4ce80ef152e2a6c51b80fb013e165404684c51e35034e0b580d3153103be0048a9b222612c44238189021a2a5a045ca992226023c0a98a7f00122a6c8558a71223a1ec43da87f30f56034c1158a8f08622a4404584f109e61b2436681bd03821dbc20183d50726445c54984ab083e117c0048a9b14e2447454c8a910c561ec441a88f5135d022e0a98a7f2226023c85580d304562a3c2188a91133a002454d8a71223a1ed43d5875306520d5425884c5152603bc0928027029a44540858a0b084218240458d21080203da069d113011e002454d90ab14e20ca488e8189152e03148b380d3098a2a4a115c3f1031225da111c00904562a6a0a9c189152e105c4ce827114e2054c889808e82a7062454b8417133a05ac54c820100122a6c88e832901a60e9c549400983122a5c0048a7f02a6105c8ae899c82a7002453f805383122a5c2098a9480131fdc0c4892d0ade00240c4805301ce054c3de40538ade014c1f3803482a709dc111833280131fdc30f8a9500a62a640c48a97082629fc5388601149a16445488a37063e46943d6879d04fa002403b8153205e1cbc52f8a6b21f2462c549427d952a014c54c8189152e) (ReplayFast.packedGroup 6 0x64000915d04ce009401781890186180487c84d500fa081c290802109f60fb439c92c308ba189c03881310062064c11588ce80e3223c03888a280fb049407f844d118901a602e80350002012c8ae802f0186039a025c0c30096017401a8213001204c4051405d818604f2025c001005e06240619161009606c402cc02f04aa00048b08189018614e401a805907a6026c0734059806a00bc00091610312030c06d80e7087a2cec48e404b8002458404c804b006a00bc061867f0429012e0009161005e062406181b0807b21fc44788a304f6221a000c04b007a0d1c000404b8096006401e8001005e00940c480c3215609c41b4805900ba00d40a78069129e13fa034c09f10e50176132802f0a72030c0c4827101320174025855d0032021c02c405d805e09948558019007a009406181eb0a8a08e41f1820480b309c404c90ab0096009401780c307a610f402c80eb047e00bc2a24059871a179a025c189005e05ca01ec02f031205cc0178539000202e4012803d0096036c21e838d08861124506819d118a017404c8150809700f4221802f087a036c8898001004a06240c1863100fa09c413382d10e1e025a01ec001005e14e4034808b01320f4c000802f0a7202e40128059022e012c01e41178302016c07f403d805e14e401e8099222600040128189005e030c0c385ab0fc203ac523819b02e903ae073803480b307240e7805901fe012c075819c8117444c017818904e2099c387808b22d2025e2cd90fa81170004017853900d306640c9803c8003009401780c30042022c08b813522260064034827104ce0324065809702b60eec1e98001003a24942f184d702b225bc523831b01c6250a000c35311ca049402d8001030a055a0adc0c9031200bc29c84bf074101a608b81350032022c0128189005e05a40348173222600841e983531216092436b4069826a045c0458021004a0624017806906a6088a09ac08b07c604d4010802f018614e4748854504c104d609a8117046104d604583e30269053e23c8424826b00bc29c854f019e084c1dd81170116030c09a814f1f8e3dc48cf85df00d1053e01a84ad122604c424480311202111c8b390ea826b00bc2a78539019e00641dd811701c6250c12290d721f5045e012808b115a1124012808b0c62110c40b802f01b64aec0cf408b822e40bc00c808b005e030c3008009029e00d44458213164a2ce45ab8135052d053e061808b027b00bc1f34117805e030c00c8117038614940fc8137826e002208bc88b038902b644586128137153c06783a51239022e1328019031209c4855802f0186022c04d85f121f5026e1388021031200bc061853910ea153c043c0cf074a1514043408b81ce00d4292800e805b062401780c30a720954944863b0ef500960568271031200941a4814e804b02b4138809b005a0f4c21e808b004a14e42378278815b026c0458025005e030c29c80ad058a17cc13040ad815a030c0458189005e0d2423140ad805a030c04d83d30886022c01790ab03ca291a04dc189005e026c3fb8172813706240178173005a008c01280130a7200bc0c49289135a12f412a808b013609343358295112e09cc48e409b8186022c0c4802f0e0209b2045c08b0186084c01680250046004c0c480ad01360f4a056c08b22261fdc01680350186084c1e790ab031200bc29c8601019e1534056813d144e29bc545811703c201c4232862b150502b622080ac822f289c5448a8514de2a340f08117077e1aac28c411790be2a145378a8d02da05bc0d140ad805a022c4e880c3042600d4012802300260624017811701360f4c0e38008813700d4221844909e2459c01886cd026226b44bb408b811600b40c4802f0a72026c1e9928902e1026e0c48213006a030c224809b0061022e01a802d004a008c009802f018614e44d6834910d617c423780e6805b00bc06185390a9e033c05683a5005a00d4073802f005a084c06180350046004c0459113020f04c40838030805b00bc29c854f015a030c01283490a4e17cc44b802d148d02ee05d90ff0f7e2352056c02d005e06242a78539019e006c061860105fe40bc0ad80ad034e063c01a40ad840202b20c7c8e3004a008c00992ad031e13a40ed8bd3052e0a120c7c0250046006c472808f050a09ec5e9415b805e062400d82ff205e00b40618601027600d410981cb141e063c21a81ed091201c4316815a839700d40e58031026225da0e5c0230026111c0fb810682b72f745eb841113b100b60c48271005a053a051c4470061021e855852702b617bc2f98369241608dc04380e30849021e2128291101a04dc0c7402d805e06242a7827104ca42ac00c8539019e00940618349074a149c2f9889708d600b433283c101ce072c11981c2805b00bc0c4854f04ca0d2429c80cf074a030c01285270be6225c235802d014617bc05d8271037a0d9c0fa920b06ee027c043402d804a008c00d801306320dac01642798032070c0c4802f018614e4855826501ce08ce14980b90466225c332846b07824c3211fc2310032070c01780c30a7208fc29385f3112e09e48558265047218c41024279805e030c523423f805e142a118c189005e088e1e9817283d7062401780c304e2003a0f2c4f109e61b2c96341c3805e030c0f281eb0312070c13f41eb818600bc0c4800f0387)) (q (ReplayFast.packedGroup 6 0x4c01c80e7000225540da805511090096015802100ae4b74003800304e2004c01c800101b600d4073847508e21b2c21f84370f4a08b2010c0c70005001e00180c7000604ac0038019802600e40b040078006004c01c803501ce02b40008021002600e413a80470192057426b88e9012a0c5a001c271000600640038029004a00e44aa8454800700640178029000e137c0108fc7004e44ac326901b008a1cb400188b480330064003402f800e0c2401382750056004c61980250b1e00e400c8537210e0cbc133831117f6101c5b9931e8053001c01480270612015c0158115169607cc03181a08053001c0158013005e183c014402f84ce137c01788c7079601f2017c58f002609d45aa8413167a0d7458740298072004c4a38267000e00ac2c78275186600a459b80d7161900a600384df018a231c03e88b11dc6001c26f807d118e01b47b34007800e03140148027005e3f5474c88a904ce000412491cf1ee63f1c17a897b25ed00be0038029004e032406280cb000200bc040803d01f216bc333804d1ef2076468b8030807b138433393048053009c35f8c19018a00bc14440078002040c0578029004e001a014c87d1132199c44d4027a62a00d200fc2b71fad001e35f800708d1004e0b5801304e2012a009c01304e245748898190802700a40098001205e09c48ae916721fe444c26286cb059e007c02380451241007e87f86cb0402007c000803d205e03144418d6b01760d1c17f80e30786051a009c02902d6080401c8013008e036c88989d300c1004e1388001007a040c014808902d64574100803904ea004c12b803522ce444c13380c9003e02c40508085004e0334245818b1b06250a058d1cf03b20d1c07d827c8143265c0714013800200a4064915d040200e48b3826721fe444c06c84c50d92007c03081270026011424c890f1242058c28e8e2b0601021606286c703d100a68b3803911aa4c4c050800909a2023c0ee84c5016202cc96e80b522ba080413a803521fe42ac365802903661fe42398085083e10ec3bb86b7121a02e442a870a805324140858028817300d401887430262087c74c40a191aa02c496e931302d600e406d803522ce111449184c500620fa405040af8d8e02ba050c32b001204c4038406b869a01aa03dc189186500ee74b80b900760c84754403b818600ec0008eb70b1e01ec38b844507a23acc3588eb1087e3aac33e84ed1d5e1164636850518bd01ee72a80011d6e05f40488eb10b3e1a0201dc04702563ad406788b9246e04ac75a80cf00023adc45c807b008e09d4898803b01420f440be911303560adc18b40cf80023adc01d817d056e2c6201dc03b1d2d030e0958eb4807714bc2c78eb1088a3acc27680c3089210fc75b8eaf0c9219f464d85e1105a0834404803b03f2130c0b285de81870ab405cc0011d6d00ee06187670f863ac40a1810112d602e43e48e55007604ac75483c90705030e74b8143020225ac01c80c301721f243ae858102563aa46778299055a3a3475b90270a7a034205cc0b903f1030e91e8ea901860ab42248eb68187082c01d809f1ca902e60e9880c816f3fb41528fb280ef01dc1294027957228ec5198027148502be7ea8081818a3a9441d8f7680bb0eec05c825508560174100827104ce02dc05792dd01020dd205bc03900122d5c59c902f04322d3a057c3bb017209d402e82010c4212f4064902f124a02dc95888e5015d02de8e4812100b61b4400f405d84ea0eec05c842b07ba173405b826701861544138805c818722cc12187e8817318e48eb902f0215000e01c80030bbd02be730810a81474424281889d02bd026e01a887320ad025e0fd811881170bd40704087806a21cc23f407180e23a6a03ece53048239e2038c3f31d39008e2b787150092050a00ec0390132008c00e80fc80d7052c0dd40698d5e0ef202ec27525ba01743788899079621f202ec27525d200e400482db05ce466c1bc82f108262f5202cc97b079a04b2025c03907cd00f613a83d6805f0004081402d8c72000485e402996e230ac5fc8c2d186e30bc057839a804b018c8ad401789e204e4279400f8ade2184863800f00020624078400f8002431c138800f031215bc49e400fa0361c1c1b681bf001e0de48c4400f8e0e0db40df81bd00d62284196837901ba29a42db85fb129e0c12000c01704e2026400780010cfe030c01781890002005c0078271004a00a401686a500b100b685585e5037e0704882891c805300d485580e6804b005c01781890186009485580e7215640bc4ca925b083208bc0d48bd2804b005c855802f0312030c01281c316aa40bc07a8824804b000400b801911860a0c00b8265003200044618025066e08d404f930c801f000400b8701215600940c4802f018614e43108255019e1a642a4824d04e209942f2866b0b1206fc014802d0ff203cc00740178002009429c802f0312030c025826722ba005c12a80cf0d3215242a782390052291c81792b50526070a014c03501c61d5200bc539005e0624034902f0096017410980350002186c00c915d018618040388017048e1ef4000804b22ba030c109803504ce06240178601026200c4220808f2642219430985df0cc21bdc96e822b0f621eb42398225106a1df4313864b18fe0ee200bc0170052041c01e407180d2012c02e8213006a) (ReplayFast.packedGroup 6 0xbd403a823a8007099409180030016008c61b400b803601ec0078647070201043fa87b310460944031811500e616c43018607008a1d7c3b58509001608847bb4045801e181c304804100f6191c1c087f50f5e1de400d8411008a08940608c2a808b0f6c12740418036003c323838100f601f4059804100da1fdc61b832711b61ecc411811500e616cc30186070a121f6c20e404189d6032a00dc01b00471fdc065400f808a010401187f70236003a022c0b9022d008e03f80450046037c08b806306e901fe00080410e0e18dc3ff8045022e099414380f4808b1c5c011c00f06ce010438380230002038c17a807f06ee18fc22d4023808a010408b80010e0e038c011810b0ffe18fc2424023804642ac031812f00a5011600080410e0e1594022851d0151011600783670082031c02a80450c7e0392022c1cf06f20694228400f824a0104000800f01b21ffc028804502fe0272092c11700c607e41e785248097042c0cd40418082045c20b804a822f032c85580cb024a00043fb801b00c6031c1a380f7022e02da092c00101961fdc00d806302463f3401d8f7d1ffe013c90d8ff68247032c3fb88cc823742441a34117818e018c0c987ed10e60ab403b40b7840602da088c20310e503de08f80071fd9038e02a80c681bf03dc2ef89551142431c06f810b04ca473c08888af01c604dc406411192aa04449919057095e00d2088c0c700021a52085c10b066a027a085c09f02aa0bcc3648305018703bc02280c281df000406cc64d018f031c085806301de0d6c06c40efa226031a06cc0c70fee06441a380d901de027c786410f83be01aa085d0ab173101be7838f1d1e2e3c4472e82ad00dd041e2698127225e15bc0a4809a81ff0304028401b986e165403d40118022006c1af40f3831203ca07dc189021503e60c4810681c306245aa4079831201e206dc189028103660c486d881af062425e40cf83120362066c1890221032e0c480cc818f062406540c58312031205cc189017102ee0c48aba816b062405a40a783122bfa02bc18900ad01360c4804c8073062401c402f831200ba048c18915a5023e0c48afa810b0624582407183122dea020c18918dd00fe0c48c86806706245f240278312325200cc513011e032425a808d0031005e0918116800f0adc0184005804e3a64095803304263a9c4a28007000a3a9400b8e530232048417a90e50426005c729803f004e3a64095889900663a9c4a28ea50a5614ec74e807120f500fe0138e99025600cc75389451d4a059c08c4017804e3a64095803304263a9c4a28ea5000e001424f80410062059c74e803f01f240ca003c0171ca6001400380ff0061001e109803f01da009c74c812b1d4a14bc73c80331d4e059c4a28006802f009c74c812b1d4a39e42bb803304263a9c4a281f0800b021475380271d3204ac75280171d3a00cc751803b041209240188005087e3a7a042c0271d3204ac75280171d3a00cc751803b010a08240184085804e112474c4017810a00c40198ea3004e3a640958ea500761a0c0c480c708921ac4010812513f6036c00b4085806603b40138e9901f60242019c0271d32110c0138e99088a00ca038c78b07a201c2019cea70066009c74c812b1d4a02ec137803a8067394c0188ea7004e3a640958ea5086e3a7c2cf8034804f009c0318ea4804f00cc013803b0492416a013c0270b1e127c270905a806707fc72940278426059c3b6400380061fdc042400381ae033c042826916de000c605927d00122ce408780a7011e30540138c0d13e200ca06bc085226e033e06b80cf011d035e8ee8165182a009c59c809f12b20cc408d40cfa2260212001c00303123042001c0850b9e033c001843117f10216607818901ad00ae042828d01c100763c7802a802b005400e412789a60342092c229004104864be812c823314bc8368217221d02c60f181df016103ce25980f2822b1bbc2e840f589760ef202cc20300b20ae2078d0d1020220c206fd0ab01a1018e8ee80d10dfe018c27840d1a3ba14dc2ec920d025600042d2928701e215fc06680c501a203d408a91770d3e037a051c2870145045e0c68e608007000c4a8411580060532009c01312e1042e001813a820f000c0f740d38006034a07fc00312c503f600181ac8153004c05440fb8006075203cc00300f103be00180ee80a3000c02840f5800606e2079c003035d03c600983f681d7000c4d540e18026225a06cc0031215035e00181fc81a3000c0eb40cf800624e2066c003127d032e00189268193000c16e40c580062472061c003246d02ee00192448173000c85c40b58006466204ec0030139027e001809e8167000c43840b180062702057c003136d02b600189c48143000c4f240998006278a04ac0031369022600189e0810b004c29340818006271a03ec00313cd01b600189f880c3000c508405d8006275a02bc003142501360018a188097000c5034047800626fa01ec003134d00e600189da805f000c510402b800627b2014c00313bd009e00189e8804b000c50e40218006282200cc0031401004e0018098800f090c0f383a28007000c2b780070025000e01c800304e20f9a009c271000600e412d4007800609c40038013003200e413a829d25d10066063805c800f004c13b40038042006400180c7004a000c003803507a2))) (q (q (ReplayFast.packedGroup 5 0x23c01280908017008407081430002037c840909900c203441dd80230016009c017803f0066023423d80351e2e3c647738e5905b214ac6cf400b81a202d407081430002037c076896b03f6004484090990016015c01c802588f600d416c80c6801712e4198805f014a02340bd80130e9a2414005877d044a0a1c2d6876e8047008407081430002037c03080d1009a023400980bb00dd00860308023004231b4012810b16a600042ca80d10026032403740258202012a010d09900c200840128029083202b423d804680531064840803501a6031a012d09901a20eec2ca90810002009401a8f811d9e403c02791b0804b00042ca80d10832031c05a847b0c12017416c8fec8047017c0308023004a008620c8020804b017c0308023004a00a420c80948053009484c912f006e1064050808908f600a2012c0d100be00942ca81b7044e44bc25884ed01e6028c7d24025804a44bc55c4025a1021bd42da909903c612e418e814b028603b40bb874d08322d5c07586de8047420484c80d1004a008c04c8b330b2a050c89780df00022b6c046801300dd008e01280fd00d22c9c5ef8bdb004501a6034873d018d01a61138023225e01a43168b00804b00946428be117ee2dac052811323021e0c897810f160501a6860877f2275018638690770011017e028805f21562de202fc081083201c2024c67b018d004e03080c500be01b40a1804912d601a4030806307a206ac07f840307fe037c00986cd0daa0f841458445019e1234041406d80d2027c004805f00c20f44031806c80d3017c897856f00c20f44000806901c606d406380e700b501a6034805f00c20f4406f912f00c60024036c0cf018a06ac10d406980be0f4402891af018a0186889805f07a242ac02891af0ade00043fb8061088a0d1c06c4061a15614142af81e500f203ec01a405f819642ac01e80f880b7047c01a405388fe172401a401d8c8e15bc0078001205e00b40638053003a121c01a82e1082a02ba00ec05b05c2073400e82ad1da1016e01a80050902017c03040458c8e15bc0078001018e05e4323800f0c7e2c8c16b8a34808315bc817837900b6472201ec00300a100a62ca84ef005100de20c803c804716d41a886e90cbe00dc8c0401b80c6092c75e40178fee0312001c017001e018c0008003001701dc43986492619000e00d800f0c8e035c12a800b0002000c0638121079e0ae200bc01b001e191c12a8001002e127c76a82f501c5005e89880c10006005c13181c9038201a200bc0c10036000c12f83bd2472005c140401b801e018c000801b0a4a222c324813e8037000c0618063115e0f3c406400b84ba) (ReplayFast.packedGroup 4 0x86c60c90ab00c6026c82b82ad20090036063806301ae021c3a482ad0c1a01dc23f900b01d100260008005001e00240d2844b032e01440608017068d00260028001001e00240068050801f1d5c2738640801b159c2ae902f000a0374060800d0326041c082833f0a3e00aa006d02f067a00ac05e85c4801340bc003800501ae200417a8051002a25ac88f86db04c5001e00280dd00021ffc00385b70df60da40d2800101aa112a003c6470ade003c000863f008200b4049801d008a11f401a4005800200240028063018e047408f80070062306415b80be8013031c0b38007079a016a003c11f000e1d42002c005023e018c01880f7056e004400f400580c61db40a18005001242c47ab400583a2040c1088767000a395c75e8e671d7e3aec00d81330c92046400682e90cee05941ad8346802b00f40294011843e3c22005c06101a2002400580db04d6031c84081fb0e0200540a1828f01be00442228449043a19a400c80aa802300240fd81450212050c06f800b107215bc135809721020054147806101a2036c0088ab90162031c38083bb00be2b0c00080e10b6a0d44334810d0242040c41f87c50e62019c03280a5009e09643c1806b047a06ea008c0c72102050c06f800123120442005c0090ade0084840912f2132018400580a7010a)) (q (ReplayFast.packedGroup 3 0x480d4009818e001c03180130012001600080048013000c4aa849f01e1001e001800100a9001600180ab016e0164229810c8007004c00480070006031c0318001000a15742b3800b01b2027c0ca844b02a60d5c52b4009800200140044007800e001400080c700c6002402880df001704fc156888a8013031c004804300c6040c024820f0ece002c15482b31316286a005c7c30a8e00ec8a383cd1efe0a7c7e740098c3a27547f9400781de00160008007000a031c03180dd00120d9c1b482650116037c0068a69034a16dc28e80d7019a002c094821b0ec642ac04d400d800a037c0638063205e420400683bb0016) (ReplayFast.packedGroup 0 0x63800700c6000406f80130009000606380030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26584 : (runProg 6 (evenMask 217) (s26584,get4 s26584 0) p26584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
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
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R Z7736 u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),(R (R Z4871 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),Z5713,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R Z4058 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,Z5013,Z1247,Z1247⟩,⟨Z2251,Z5853,Z2251,Z2251⟩,⟨Z3196,(R Z6785 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4434 u38 38) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1495,Z5188,Z1495,Z1495⟩,⟨(R u49 Z2512 49),Z6072,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3294 127),(R Z6972 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5509 u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R (R Z7390 u83 83) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z4902,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2096,Z5747,Z2096,Z2096⟩,⟨(R u106 Z3005 106),(R Z6656 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4108,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1295,Z5034,Z1295,Z1295⟩,⟨Z2330,(R Z5935 u108 108),Z2330,Z2330⟩,⟨Z3220,(R (R (R Z6824 u68 68) u92 92) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),Z4506,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1512,(R (R Z5339 u86 86) u90 90),Z1512,Z1512⟩,⟨(R u113 Z2536 113),Z6118,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R Z7057 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z721,Z4747,Z721,Z721⟩,⟨Z1788,(R Z5541 u90 90),Z1788,Z1788⟩,⟨(R Z2800 u102 102),Z6436,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3593,(R Z7448 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1082 18),(R Z4950 u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u106 Z2172 106),Z5779,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3062 127),Z6695,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4258 u86 86) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,(R (R Z5093 u38 38) u102 102),Z1355,Z1355⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5995 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R Z6848 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4574,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1549 u90 90),(R (R (R Z5373 u38 38) u86 86) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2575 113),Z6155,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z7112 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),(R Z4795 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨(R u127 Z2841 127),(R Z6480 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,Z7622,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3927,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1171,Z4983,Z1171,Z1171⟩,⟨Z2212,(R (R Z5807 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u63 Z3137 63),(R Z6735 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z5139 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6900,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4615 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z5406 u86 86),Z1629,Z1629⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6286 u83 83),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3489,(R Z7165 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),Z4843,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,Z5649,Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z6531,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3692,(R Z7676 u92 92),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R Z7789 u108 108),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4875 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2036 40),(R (R Z5717 u38 38) u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨Z247,Z4072,Z247,Z247⟩,⟨(R Z1260 u17 17),Z5018,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2261,Z5863,Z2261,Z2261⟩,⟨Z3201,(R Z6792 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4456,Z512,Z512⟩,⟨Z1500,(R (R Z5313 u86 86) u90 90),Z1500,Z1500⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6082 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3298 127),(R Z6981 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z708,Z4716,Z708,Z708⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5517 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2744 113),(R Z6402 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R Z7423 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z4912 u38 38) u102 102),Z1038,Z1038⟩,⟨(R Z2108 u42 42),Z5751,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3023 63),Z6668,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4126 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u18 Z1299 18),Z5051,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2343,(R Z5958 u68 68),Z2343,Z2343⟩,⟨Z3224,(R Z6829 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z565,(R (R Z4518 u38 38) u102 102),Z565,Z565⟩,⟨Z1516,(R Z5350 u86 86),Z1516,Z1516⟩,⟨Z2541,Z6126,Z2541,Z2541⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4759 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,(R Z5550 u90 90),Z1798,Z1798⟩,⟨(R (R Z2804 u86 86) u102 102),Z6447,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3602,Z7488,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1094 18),(R Z4968 u90 90),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u106 Z2182 106),Z5788,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3087,Z6710,Z3087,Z3087⟩⟩,⟨⟨(R u88 Z382 88),(R Z4270 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R Z5105 u90 90),Z1366,Z1366⟩,⟨(R u106 Z2380 106),(R Z6007 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨Z1553,(R Z5380 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6166,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R Z7117 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4813 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1829 40),Z5604,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2850 127),(R Z6491 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,(R (R Z7638 u92 92) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3998,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4989,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,(R (R Z5811 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z6739 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1420 u20 20),Z5156,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6038 u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6934 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,Z4634,Z678,Z678⟩,⟨(R u88 Z1647 88),(R Z5413 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 Z2690 116),(R Z6292 u83 83),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3496,(R Z7296 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4850 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R (R Z5654 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),Z6546,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3701,(R Z7683 u92 92),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4890,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u40 Z2040 40),(R (R Z5722 u38 38) u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2987,(R Z6612 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z270 u38 38),Z4084,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z5023 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z5869,Z2300,Z2300⟩,⟨Z3210,(R (R Z6813 u68 68) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z530 15),Z4466,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1504,(R (R Z5327 u86 86) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6095,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6999,Z3317,Z3317⟩⟩,⟨⟨Z713,Z4730,Z713,Z713⟩,⟨(R Z1761 u102 102),(R Z5521 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2757,Z6411,Z2757,Z2757⟩,⟨Z3566,(R Z7430 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R Z4939 u86 86),Z1064,Z1064⟩,⟨(R u106 Z2115 106),(R (R Z5757 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),(R Z6674 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1305 18),(R (R Z5074 u86 86) u90 90),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2348,(R Z5978 u68 68),Z2348,Z2348⟩,⟨Z3228,(R (R Z6834 u68 68) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z580,Z4534,Z580,Z580⟩,⟨Z1520,(R Z5358 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2549 49),Z6136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z7095 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4785 u86 86) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1812,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1812,Z1812⟩,⟨(R u63 Z2811 63),(R Z6454 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,(R Z7574 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R Z4974 u90 90),Z1129,Z1129⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z5793 u38 38) u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3096 u52 52),(R Z6716 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1390 u92 92),(R (R Z5118 u38 38) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2387 106),(R (R Z6012 u68 68) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3252 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4600 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z7123 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),(R Z4822 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 Z1847 116),(R (R Z5620 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6500,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3661,(R (R Z7647 u92 92) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5003 u38 38) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2237 u108 108),(R (R Z5815 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6746 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z462,(R Z4406 u90 90),Z462,Z462⟩,⟨Z1470,(R (R Z5161 u38 38) u102 102),Z1470,Z1470⟩,⟨(R (R Z2501 u104 104) u108 108),Z6052,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),Z6942,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,Z4676,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5464 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2694 116),Z6310,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3517,(R (R Z7332 u83 83) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z785 79),Z4857,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,(R (R Z5678 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6552 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3716,Z7695,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4898,Z936,Z936⟩,⟨(R u40 Z2050 40),Z5729,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z2994 106),Z6624,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4098,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),(R (R Z5027 u38 38) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2318,Z5878,Z2318,Z2318⟩,⟨Z3215,(R (R Z6819 u68 68) u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z544 79),Z4492,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1508,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2532 113),(R Z6106 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z7030 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z717,Z4740,Z717,Z717⟩,⟨Z1782,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1782,Z1782⟩,⟨Z2775,Z6428,Z2775,Z2775⟩,⟨Z3578,Z7438,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R Z4946 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2168 106),Z5764,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),(R Z6684 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4174,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1311,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1311,Z1311⟩,⟨Z2364,(R Z5986 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z6839 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z588,Z4550,Z588,Z588⟩,⟨Z1536,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6148,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3376,(R Z7107 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z739 15),(R Z4789 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,(R Z5562 u90 90),Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R Z6472 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z4978 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z5803 u38 38) u102 102),Z2191,Z2191⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6726 u68 68) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4300 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z5129 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2401,(R Z6023 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z6889 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4608 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2681 116),(R Z6256 u83 83),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3462,Z7136,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z757 79),Z4834,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),Z5630,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6519,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3670,(R (R Z7655 u92 92) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5009,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2247,Z5832,Z2247,Z2247⟩,⟨Z3182,(R (R Z6781 u68 68) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R Z484 u42 42),(R Z4419 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1481,Z5168,Z1481,Z1481⟩,⟨(R (R Z2505 u104 104) u108 108),Z6062,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),Z6960,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,Z4688,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5477 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6328,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R (R Z7342 u83 83) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z789 79),Z4864,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2016,(R (R Z5708 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6562,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3729,(R Z7726 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3743,(R Z7761 u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),(R (R Z4872 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),Z5714,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,Z6580,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),Z4064,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u17 17),Z5015,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2252,Z5858,Z2252,Z2252⟩,⟨Z3197,(R (R Z6788 u68 68) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4436 u38 38) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6078,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R (R Z6977 u92 92) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z705,Z4706,Z705,Z705⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5510 u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),Z6344,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7411 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4905 u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2104 u42 42),Z5748,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),Z6660,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4114,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u18 Z1296 18),Z5043,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2338,(R Z5954 u68 68),Z2338,Z2338⟩,⟨Z3221,(R (R Z6825 u68 68) u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),Z4508,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,(R Z5342 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2537 113),Z6120,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3342,(R Z7067 u83 83),Z3342,Z3342⟩⟩,⟨⟨Z722,Z4748,Z722,Z722⟩,⟨Z1789,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1789,Z1789⟩,⟨(R Z2801 u86 86),Z6442,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3594,Z7451,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3873,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1083 18),(R Z4951 u86 86),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u106 Z2179 106),Z5783,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3063 127),Z6696,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,(R (R Z4259 u86 86) u90 90),Z349,Z349⟩,⟨Z1356,(R Z5102 u90 90),Z1356,Z1356⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5996 u68 68),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3242 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4576,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R Z1550 u86 86),(R Z5376 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2594,Z6156,Z2594,Z2594⟩,⟨Z3418,(R (R Z7113 u92 92) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),(R Z4796 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1823 40),Z5598,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2846 127),(R Z6487 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R Z7626 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3978,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1181 u83 83),Z4985,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2214,(R (R Z5808 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4334 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6030,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R (R Z4616 u38 38) u102 102),Z669,Z669⟩,⟨(R Z1630 u24 24),(R Z5408 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 Z2687 116),(R Z6287 u83 83),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3491,(R Z7166 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z762 15),Z4845,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,Z5650,Z1913,Z1913⟩,⟨(R u49 Z2921 49),Z6532,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3696,(R (R Z7678 u92 92) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R Z7790 u108 108),(R u1 Z11 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4879,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u40 Z2037 40),(R (R Z5719 u38 38) u102 102),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2980,Z6599,Z2980,Z2980⟩⟩,⟨⟨Z258,Z4074,Z258,Z258⟩,⟨Z1273,Z5019,Z1273,Z1273⟩,⟨Z2262,Z5864,Z2262,Z2262⟩,⟨Z3202,(R (R Z6806 u68 68) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z517 15),Z4458,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1501,(R Z5314 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2525 113),Z6087,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R Z6987 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z709,Z4718,Z709,Z709⟩,⟨(R u106 Z1752 106),(R Z5518 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),(R Z6404 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,(R Z7424 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u17 17),Z4917,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2110 106),(R (R Z5753 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4134 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1302 18),Z5052,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2344,(R Z5959 u68 68),Z2344,Z2344⟩,⟨Z3225,(R Z6830 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z569,(R (R Z4520 u38 38) u102 102),Z569,Z569⟩,⟨Z1517,(R Z5352 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2546 49),Z6130,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R Z7077 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),Z4763,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1800,Z1800⟩,⟨(R (R Z2805 u86 86) u102 102),Z6448,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3613,(R Z7567 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3877,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u18 Z1095 18),(R Z4969 u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5790 u38 38) u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3093 u52 52),Z6711,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4274 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1383,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1383,Z1383⟩,⟨(R u106 Z2381 106),(R Z6008 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),(R Z6861 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4590 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5381 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6167,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3437,Z7118,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R Z4815 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1831 40),Z5605,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2852 127),(R Z6492 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3645,(R Z7639 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z4002,Z194,Z194⟩,⟨(R u88 Z1216 88),(R (R Z4993 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2231,(R (R Z5812 u38 38) u102 102),Z2231,Z2231⟩,⟨(R u127 Z3154 127),(R Z6740 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R Z4374 u90 90),Z455,Z455⟩,⟨Z1447,(R (R Z5157 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6935,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,Z4636,Z682,Z682⟩,⟨(R u88 Z1652 88),(R Z5414 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6298,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3498,(R Z7305 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z766 15),Z4851,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),Z5662,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,(R Z7684 u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4891,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u40 Z2047 40),(R (R Z5723 u38 38) u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2989 u42 42),Z6615,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4086 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z5024 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,Z5870,Z2301,Z2301⟩,⟨Z3211,(R Z6816 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),Z4470,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1505,(R (R Z5328 u86 86) u90 90),Z1505,Z1505⟩,⟨(R u113 Z2529 113),Z6096,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7022 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z714,(R Z4735 u86 86),Z714,Z714⟩,⟨Z1765,(R Z5526 u90 90),Z1765,Z1765⟩,⟨Z2766,Z6412,Z2766,Z2766⟩,⟨Z3572,(R Z7432 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R Z4941 u86 86),Z1065,Z1065⟩,⟨(R u106 Z2116 106),(R (R Z5758 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),(R Z6676 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4154 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1306 18),(R Z5076 u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2351,(R Z5980 u68 68),Z2351,Z2351⟩,⟨Z3229,(R Z6835 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z581,Z4538,Z581,Z581⟩,⟨Z1525,(R Z5359 u86 86),Z1525,Z1525⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6139,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4786 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1813,Z1813⟩,⟨(R u63 Z2814 63),(R Z6456 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,(R Z7576 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,(R Z4975 u90 90),Z1141,Z1141⟩,⟨(R u106 Z2187 106),(R (R Z5794 u38 38) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3097 u52 52),(R (R Z6719 u68 68) u92 92),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4292 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5124,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2390,(R Z6015 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R Z6880 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4602 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7126,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R Z4823 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z5621 u38 38) u102 102),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u116 Z2886 116),Z6504,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3663,(R Z7648 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4014 u38 38) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5004,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2238 u108 108),(R (R Z5816 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6747 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,(R Z4408 u90 90),Z471,Z471⟩,⟨Z1471,(R (R Z5162 u38 38) u102 102),Z1471,Z1471⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6054 u92 92),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),Z6944,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,Z4678,Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5465,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6311,Z2700,Z2700⟩,⟨Z3521,(R (R Z7333 u83 83) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4859 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1978 40),(R (R Z5679 u38 38) u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),Z6554,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3719,Z7696,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z937,Z4899,Z937,Z937⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5730,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u106 Z2997 106),Z6627,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z295 u102 102),Z4100,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1292,(R (R Z5028 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2319,Z5879,Z2319,Z2319⟩,⟨Z3216,(R (R Z6820 u68 68) u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z545 79),Z4498,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1509,(R (R Z5334 u86 86) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2533 113),(R Z6108 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7032,Z3325,Z3325⟩⟩,⟨⟨Z718,Z4741,Z718,Z718⟩,⟨Z1783,(R Z5538 u90 90),Z1783,Z1783⟩,⟨(R Z2776 u38 38),(R Z6430 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3582,(R Z7439 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3863,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1074 u86 86),(R Z4947 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2169 106),Z5765,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R Z6686 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5083 u86 86),Z1341,Z1341⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5990 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z590,(R (R Z4554 u38 38) u102 102),Z590,Z590⟩,⟨Z1542,(R Z5368 u86 86),Z1542,Z1542⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6150 u108 108),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3378,(R Z7108 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1818,(R Z5577 u90 90),Z1818,Z1818⟩,⟨(R u127 Z2834 127),(R (R Z6474 u92 92) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,Z7596,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),Z4980,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2192,(R (R Z5804 u38 38) u102 102),Z2192,Z2192⟩,⟨Z3124,(R Z6727 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z5134,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6025 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z6890,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4610 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R Z5393 u86 86),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z6274 u83 83) u108 108),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩,⟨⟨Z758,Z4835,Z758,Z758⟩,⟨(R Z1894 u38 38),Z5639,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6520,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3689,(R Z7658 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4038,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5010,Z1235,Z1235⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨Z3188,(R Z6782 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R Z485 u42 42),Z4422,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1482,Z5180,Z1482,Z1482⟩,⟨(R u49 Z2509 49),Z6063,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6966 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,Z4692,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5478 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6330 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,(R Z7349 u83 83),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z790 79),Z4865,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2019,Z5709,Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z6563,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3735,Z7728,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7762 u108 108),(R u1 Z5 1)⟩,⟨Z810,(R (R Z4873 u38 38) u102 102),Z810,Z810⟩,⟨Z2029,Z5715,Z2029,Z2029⟩,⟨Z2972,(R Z6583 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z239 65),(R Z4068 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1257 u17 17),Z5016,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2259,Z5859,Z2259,Z2259⟩,⟨Z3199,(R Z6789 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z503 106),Z4450,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1497,Z5190,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6079,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z6978 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z706,Z4710,Z706,Z706⟩,⟨(R Z1735 u38 38),(R Z5511 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2739 113),Z6347,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,Z7412,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z4910,Z1023,Z1023⟩,⟨(R Z2105 u42 42),Z5749,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3013 u90 90),Z6666,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4116,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),Z5045,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2339,(R Z5955 u68 68),Z2339,Z2339⟩,⟨Z3222,(R (R Z6827 u68 68) u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z557 79),Z4510,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2538 113),(R Z6122 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3345,Z7069,Z3345,Z3345⟩⟩,⟨⟨Z723,Z4749,Z723,Z723⟩,⟨Z1796,(R Z5547 u90 90),Z1796,Z1796⟩,⟨(R (R Z2802 u86 86) u102 102),Z6444,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3595,(R Z7481 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,(R (R Z4957 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u106 Z2180 106),Z5784,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3068,Z6699,Z3068,Z3068⟩⟩,⟨⟨Z353,(R Z4262 u86 86),Z353,Z353⟩,⟨Z1361,(R Z5103 u90 90),Z1361,Z1361⟩,⟨(R u106 Z2375 106),(R Z5999 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3244 63),(R Z6854 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4582,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5378 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2607 49),Z6162,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3420,(R Z7114 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),(R Z4797 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1825 40),(R (R Z5599 u38 38) u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2847 127),(R Z6488 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,Z7632,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3986 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4987,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2215,(R (R Z5809 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u127 Z3151 127),(R Z6737 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4336 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z5147,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6921 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z671,(R (R Z4620 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1631 u24 24),(R Z5411 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6290 u83 83),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3493,Z7172,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z763 15),Z4847,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1917,Z5651,Z1917,Z1917⟩,⟨(R u49 Z2927 49),Z6538,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,(R (R Z7680 u92 92) u108 108),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7844 u108 108),(R u1 Z12 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z4880,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u40 Z2038 40),(R (R Z5720 u38 38) u102 102),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2983,Z6600,Z2983,Z2983⟩⟩,⟨⟨Z261,Z4076,Z261,Z261⟩,⟨Z1274,Z5020,Z1274,Z1274⟩,⟨(R Z2264 u42 42),Z5865,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3203,(R Z6807 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),Z4462,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1502,(R Z5317 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z6088,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z6990,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,Z4720,Z711,Z711⟩,⟨(R u106 Z1753 106),(R Z5519 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2750,Z6406,Z2750,Z2750⟩,⟨Z3560,(R Z7425 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u17 17),Z4920,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2112 106),(R (R Z5755 u38 38) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3025 63),Z6671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4138,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1303 18),Z5053,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2345,(R Z5960 u68 68),Z2345,Z2345⟩,⟨Z3226,(R Z6831 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z577,Z4522,Z577,Z577⟩,⟨Z1518,(R Z5353 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,Z7080,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),Z4764,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1808,Z1808⟩,⟨Z2806,(R Z6450 u92 92),Z2806,Z2806⟩,⟨Z3614,(R Z7568 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1096,(R (R (R Z4970 u38 38) u90 90) u102 102),Z1096,Z1096⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5791 u38 38) u102 102),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3094,Z6712,Z3094,Z3094⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4276 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5111 u90 90),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2384,(R (R Z6010 u68 68) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z6862 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4592 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6168,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3451,Z7119,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R Z4816 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2855,Z6494,Z2855,Z2855⟩,⟨Z3647,(R Z7641 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4006,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),Z4998,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2235,(R (R Z5813 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R (R Z6743 u68 68) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R (R (R Z4386 u38 38) u90 90) u102 102),Z459,Z459⟩,⟨Z1452,(R (R Z5159 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u40 Z2465 40),Z6044,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3268 63),Z6936,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,Z4638,Z688,Z688⟩,⟨(R Z1655 u92 92),(R Z5430 u90 90),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6302 u92 92),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3500,(R (R Z7320 u83 83) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z767 15),Z4855,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R (R Z5663 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),Z6548,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3704,(R Z7687 u92 92),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4894,Z934,Z934⟩,⟨(R u40 Z2048 40),(R (R Z5724 u38 38) u102 102),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2990 u42 42),Z6616,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z275,(R (R Z4088 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1286 u90 90),(R (R Z5025 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,Z5872,Z2312,Z2312⟩,⟨Z3212,(R Z6817 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z539 79),Z4474,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1506,(R (R Z5329 u86 86) u90 90),Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6098,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7027 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z715,(R Z4737 u90 90),Z715,Z715⟩,⟨Z1771,(R Z5531 u90 90),Z1771,Z1771⟩,⟨Z2768,Z6420,Z2768,Z2768⟩,⟨Z3574,(R Z7433 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3860,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1070 u86 86),(R Z4942 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R (R Z5759 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z6682 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4156 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1307,(R Z5077 u86 86),Z1307,Z1307⟩,⟨Z2352,(R (R Z5982 u68 68) u92 92),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6837 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z583,Z4544,Z583,Z583⟩,⟨Z1529,(R Z5362 u86 86),Z1529,Z1529⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6140,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3373,(R Z7102 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),(R Z4787 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1814,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R Z6460 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,(R Z7577 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),(R Z4976 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5795 u38 38) u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u116 Z3099 116),(R Z6720 u68 68),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4294 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1395,Z5127,Z1395,Z1395⟩,⟨(R u106 Z2393 106),(R Z6016 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R Z6883 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4604 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2678 116),(R Z6250 u83 83),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3458,Z7127,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),Z4827,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R Z5622 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6512,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3665,(R Z7650 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4016 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5006,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2240 u108 108),Z5824,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6778 u68 68) u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4410 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1478,(R (R Z5163 u38 38) u102 102),Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z6056 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),Z6945,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,Z4680,Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5473 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6319,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R (R (R Z7338 u83 83) u92 92) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),Z4860,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1981 40),Z5683,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2952 113),Z6555,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3722,(R Z7700 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z4900,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5739,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3002,Z6628,Z3002,Z3002⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4104,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u18 Z1293 18),Z5032,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2326,Z5915,Z2326,Z2326⟩,⟨Z3217,(R (R Z6821 u68 68) u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5336 u86 86) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6110,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7036,Z3326,Z3326⟩⟩,⟨⟨Z719,(R (R Z4742 u38 38) u102 102),Z719,Z719⟩,⟨Z1785,(R Z5539 u90 90),Z1785,Z1785⟩,⟨(R Z2778 u38 38),(R Z6432 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3589,Z7440,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z4948 u86 86),Z1075,Z1075⟩,⟨(R u106 Z2170 106),Z5775,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),(R Z6687 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4182,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R Z5084 u86 86),Z1343,Z1343⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5991 u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R Z6846 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4556 u38 38) u102 102),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5369 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z6151 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z7109 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4791 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1819 40),(R Z5581 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2837 127),(R (R Z6475 u92 92) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,Z7604,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3886,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1159 88),Z4981,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2193,(R (R Z5805 u38 38) u102 102),Z2193,Z2193⟩,⟨(R u63 Z3127 63),(R Z6729 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6896 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4612 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R Z5394 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6278 u83 83),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3467,Z7151,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z759 15),Z4836,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),Z5647,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6528,Z2912,Z2912⟩,⟨Z3690,(R (R Z7662 u92 92) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,Z5011,Z1236,Z1236⟩,⟨Z2249,Z5834,Z2249,Z2249⟩,⟨Z3194,(R Z6783 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z489 106),Z4426,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1490,Z5184,Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6970,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z697,Z4694,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5479 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6332 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7351 u83 83),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4868 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2024 u104 104),Z5711,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6566,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3737,Z7729,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,Z7768,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4874 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2035 40),Z5716,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2976,(R Z6584 u108 108),Z2976,Z2976⟩⟩,⟨⟨Z244,Z4070,Z244,Z244⟩,⟨(R Z1259 u17 17),Z5017,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2260,Z5861,Z2260,Z2260⟩,⟨Z3200,(R Z6791 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R Z506 u90 90),Z4454,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1499,Z5191,Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6080,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),(R Z6980 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z707,Z4714,Z707,Z707⟩,⟨(R Z1736 u42 42),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),Z6348,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7422,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z4911,Z1025,Z1025⟩,⟨(R Z2107 u42 42),Z5750,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z6667,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),Z4118,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,Z5047,Z1298,Z1298⟩,⟨Z2342,(R Z5957 u68 68),Z2342,Z2342⟩,⟨Z3223,(R (R Z6828 u68 68) u92 92),Z3223,Z3223⟩⟩,⟨⟨Z562,Z4514,Z562,Z562⟩,⟨Z1515,(R Z5348 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2540 113),(R Z6124 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7070 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),Z4756,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,(R Z5548 u90 90),Z1797,Z1797⟩,⟨(R (R Z2803 u86 86) u102 102),Z6446,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3596,Z7484,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1093 18),(R Z4966 u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u106 Z2181 106),Z5785,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3071,Z6700,Z3071,Z3071⟩⟩,⟨⟨(R u40 Z366 40),(R Z4266 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1364,(R Z5104 u90 90),Z1364,Z1364⟩,⟨Z2378,(R Z6006 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z6855 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4584,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5379 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),Z6164,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3432,(R Z7116 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4804 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1827,Z5600,Z1827,Z1827⟩,⟨(R u127 Z2849 127),(R Z6490 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,(R Z7633 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3994 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4988,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R (R Z5810 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z6738 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5148 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z6927 u83 83) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨(R u88 Z1646 88),(R Z5412 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6291 u83 83),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3495,(R (R Z7295 u83 83) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z764 15),Z4849,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),Z5653,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),Z6539,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3699,(R (R Z7681 u92 92) u108 108),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3762,(R Z7848 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4881,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u40 Z2039 40),(R (R Z5721 u38 38) u102 102),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2986 u42 42),(R Z6610 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z268,Z4078,Z268,Z268⟩,⟨(R Z1282 u90 90),(R (R Z5021 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨Z3208,(R Z6810 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R Z5323 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6094,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,Z6991,Z3316,Z3316⟩⟩,⟨⟨Z712,Z4726,Z712,Z712⟩,⟨(R u106 Z1758 106),(R Z5520 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2753,Z6410,Z2753,Z2753⟩,⟨Z3564,(R (R Z7429 u92 92) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨Z1063,(R (R Z4938 u86 86) u90 90),Z1063,Z1063⟩,⟨(R u106 Z2113 106),(R (R Z5756 u38 38) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3035 63),Z6672,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,Z5054,Z1304,Z1304⟩,⟨Z2347,(R (R Z5966 u68 68) u83 83),Z2347,Z2347⟩,⟨Z3227,(R Z6833 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z579,Z4524,Z579,Z579⟩,⟨Z1519,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6132,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3357,Z7081,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4767,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1809,Z1809⟩,⟨(R u63 Z2808 63),(R Z6452 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,(R (R Z7573 u92 92) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1100 u24 24),(R Z4973 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5792 u38 38) u102 102),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3095 u52 52),(R Z6713 u68 68),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z406,(R (R (R Z4278 u38 38) u86 86) u102 102),Z406,Z406⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5114 u90 90),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u106 Z2386 106),(R (R Z6011 u68 68) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3251 127),(R (R Z6876 u68 68) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4598 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6242 u83 83),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1836 40),Z5615,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2859,Z6495,Z2859,Z2859⟩,⟨Z3651,(R Z7642 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),Z5002,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2236 u108 108),(R (R Z5814 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6744 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,(R Z4400 u90 90),Z460,Z460⟩,⟨Z1468,(R (R Z5160 u38 38) u102 102),Z1468,Z1468⟩,⟨Z2477,Z6050,Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R Z6941 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5455 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6304 u92 92),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3506,(R Z7331 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z768 15),Z4856,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R Z5676 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R Z6551 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3706,Z7693,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4897,Z935,Z935⟩,⟨(R u40 Z2049 40),Z5728,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2992,Z6623,Z2992,Z2992⟩⟩,⟨⟨Z284,Z4092,Z284,Z284⟩,⟨Z1287,(R (R Z5026 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2314,(R Z5874 u68 68),Z2314,Z2314⟩,⟨Z3214,(R (R Z6818 u68 68) u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4478 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1507,(R (R Z5330 u86 86) u90 90),Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z6099,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R Z7029 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z716,Z4738,Z716,Z716⟩,⟨Z1773,(R Z5532 u90 90),Z1773,Z1773⟩,⟨(R Z2774 u38 38),Z6426,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3575,Z7434,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2167 106),(R (R Z5760 u38 38) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3050 127),(R Z6683 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4170,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1308 18),(R Z5078 u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2358,(R (R Z5984 u68 68) u92 92),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6838 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z585,Z4546,Z585,Z585⟩,⟨Z1530,(R Z5363 u86 86),Z1530,Z1530⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6147,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3375,Z7106,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z738 15),(R Z4788 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1815,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1815,Z1815⟩,⟨(R u63 Z2824 63),(R Z6470 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3619,Z7584,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z113,Z3883,Z113,Z113⟩,⟨(R Z1153 u24 24),(R Z4977 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R (R Z5802 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u116 Z3108 116),(R Z6721 u68 68),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4298 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,Z5128,Z1397,Z1397⟩,⟨(R Z2398 u102 102),(R Z6022 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),Z6886,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4606 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6254 u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3460,(R Z7132 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),Z4832,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),Z5628,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 Z2896 116),(R Z6514 u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3666,(R Z7651 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),Z5008,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2241,Z5828,Z2241,Z2241⟩,⟨Z3177,(R Z6780 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u42 42),(R Z4418 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1479,(R (R Z5164 u38 38) u102 102),Z1479,Z1479⟩,⟨(R Z2504 u104 104),Z6060,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6959 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,Z4686,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5476 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6320,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3527,(R (R Z7341 u83 83) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z788 79),Z4863,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z5704,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3726,(R Z7725 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z4901,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R u106 Z3003 106),(R Z6654 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4106,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1294,Z5033,Z1294,Z1294⟩,⟨Z2329,Z5922,Z2329,Z2329⟩,⟨Z3218,(R (R Z6823 u68 68) u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1511,(R (R Z5337 u86 86) u90 90),Z1511,Z1511⟩,⟨(R u113 Z2535 113),Z6112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R (R Z7056 u83 83) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z720,Z4743,Z720,Z720⟩,⟨Z1787,(R Z5540 u90 90),Z1787,Z1787⟩,⟨Z2781,Z6434,Z2781,Z2781⟩,⟨Z3591,Z7442,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3866,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1081 18),(R Z4949 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u106 Z2171 106),Z5777,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3061 127),(R Z6688 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1350,(R Z5087 u86 86),Z1350,Z1350⟩,⟨(R Z2372 u38 38),(R Z5992 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3238 63),(R Z6847 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4568,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5372 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),(R Z6152 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z7110 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R Z4793 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1820,(R Z5583 u90 90),Z1820,Z1820⟩,⟨(R u127 Z2840 127),(R (R Z6476 u92 92) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3635,Z7611,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,(R Z3911 u86 86),Z159,Z159⟩,⟨(R u88 Z1165 88),(R (R Z4982 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2210,(R (R Z5806 u38 38) u102 102),Z2210,Z2210⟩,⟨(R u63 Z3128 63),(R Z6733 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6899,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4614 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z5404 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2684 116),(R Z6280 u83 83),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4840 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,Z5648,Z1911,Z1911⟩,⟨(R u49 Z2917 49),Z6530,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3691,(R Z7674 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1241,(R (R Z5012 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨Z3195,(R Z6784 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z492 106),Z4430,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1494,Z5187,Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z6070,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z6971 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,Z4698,Z702,Z702⟩,⟨Z1712,(R (R Z5480 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6336,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z7352 u83 83),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4870 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2025 u104 104),Z5712,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6567,Z2961,Z2961⟩,⟨Z3739,Z7732,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26584 ok26584)
